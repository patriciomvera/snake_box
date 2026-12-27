import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s27125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 109961632677916) (lf 15100813465) (lf 15100813465)) (node (lf 12953575611) (lf 140746616209416) (lf 12953575611) (lf 12953575611)) (lf 15503777959)) (node (node (lf 1206980094170578948) (lf 3391869) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716168319113) (lf 8264952087519248678956) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063621130) (lf 9445777877827245113356) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 111830139851395718072385586)) (node (node (lf 10671562903) (lf 1008913530995081268) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766697) (lf 1035951073020133472) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967193) (lf 8117306070738196004896) (lf 8120967193) (lf 8120967193)) (lf 16846119099)) (node (node (lf 103914386186381) (lf 1144052856904466556) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665754) (lf 1466544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329693) (lf 1044957171152650334) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002361))) (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 9298275991627431346204) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806492703664571351072) (lf 792718206208000012) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 128108608659657)) (node (node (lf 11745222791) (lf 1008913529116033048) (lf 11745222791) (lf 11745222791)) (node (lf 11678351522) (lf 8412553066105004310580) (lf 11678351522) (lf 11678351522)) (node (lf 6375989263) (lf 999895883829723150) (lf 6375989263) (lf 6375989263)) (lf 8121131109)) (node (node (lf 88520954929289) (lf 1008913531800387648) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916265447589) (lf 1144052857240010876) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 8191291205416773091360) (lf 1810525) (lf 1810525)) (lf 139105067180253)) (node (node (lf 34636831121423) (lf 954873082366558232) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860085) (lf 16577708126) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838113) (lf 120960238452816) (lf 8657838113) (lf 8657838113)) (lf 3162371))) (node (node (node (lf 1543626759) (lf 3244381) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 8264916056523206393896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595480224) (lf 8117306059743079727116) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 68727060930661)) (node (node (lf 11879587981) (lf 1144021518205829148) (lf 11879587981) (lf 11879587981)) (node (lf 12684992653) (lf 109963645943866) (lf 12684992653) (lf 12684992653)) (node (lf 14698569875) (lf 87971265249306) (lf 14698569875) (lf 14698569875)) (lf 16443547829)) (node (node (lf 120409073885339) (lf 1008922877850550356) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564851) (lf 1117018059967430756) (lf 1564851) (lf 1564851)) (node (lf 123709890928797) (lf 114360215797796) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513899808129212)) (node (node (lf 122608365592719) (lf 7084261378811794538524) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187741) (lf 7305541231908302716936) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214430625952) (lf 8560280150977884684358) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3326221))) (node (node (node (lf 1188972292462395396) (lf 3285391) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727112241161) (lf 9150539916047970631720) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 127552744914956) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1135037413527748780)) (node (node (lf 14161207443) (lf 1135014319756378152) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 1135012667536048192) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631447) (lf 120956614574106) (lf 122609976631447) (lf 122609976631447)) (lf 141303956185273)) (node (node (lf 51129237069837) (lf 1117015865977405536) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 990890333842407438) (lf 8120639529) (lf 8120639529)) (node (lf 123710025195735) (lf 13288996934) (lf 123710025195735) (lf 123710025195735)) (lf 70927023808609)) (node (node (lf 53330676293657) (lf 6862999529118679597084) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971869) (lf 87970057289736) (lf 139100905971869) (lf 139100905971869)) (lf 130307766132901) (lf 3490079)))) (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 10699552943005363372067) (lf 8265096193911231774748) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819325103) (lf 8707863076682223829000) (lf 12819325103) (lf 12819325103)) (lf 66527500755045)) (node (node (lf 10537246853) (lf 3473791) (lf 10537246853) (lf 10537246853)) (node (lf 128104984289417) (lf 8265006130714777223212) (lf 128104984289417) (lf 128104984289417)) (node (lf 14631403714) (lf 7305604285601620901902) (lf 14631403714) (lf 14631403714)) (lf 2007251)) (node (node (lf 14429642899) (lf 1116999922052169780) (lf 14429642899) (lf 14429642899)) (node (lf 864788446912544936) (lf 1144037464077221984) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6241869851) (lf 990888685782925344) (lf 6241869851) (lf 6241869851)) (lf 70926889492573)) (node (node (lf 121506840682637) (lf 7822122132363240767512) (lf 121506840682637) (lf 121506840682637)) (node (lf 16845873339) (lf 120958090969139) (lf 16845873339) (lf 16845873339)) (node (lf 6510338081) (lf 120958896275516) (lf 6510338081) (lf 6510338081)) (lf 141304358969537))) (node (node (node (lf 73733) (lf 3227975) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 8265006123018195828766) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557171361) (lf 8117261023746805940236) (lf 106115557171361) (lf 106115557171361)) (lf 136904835899593)) (node (node (lf 10805698701) (lf 1116999920173121560) (lf 10805698701) (lf 10805698701)) (node (lf 1417261) (lf 8412580087702768582708) (lf 1417261) (lf 1417261)) (node (lf 184725470322766) (lf 108861181181966) (lf 184725470322766) (lf 184725470322766)) (lf 8389566517)) (node (node (lf 101165808427158) (lf 1116999922857476160) (lf 101165808427158) (lf 101165808427158)) (node (lf 9002857885867424759972) (lf 9150593983432754987092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718556701) (lf 8560289137286418513952) (lf 68725718556701) (lf 68725718556701)) (lf 141304224719069)) (node (node (lf 88521357615255) (lf 1117002668952191000) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977645) (lf 16577822828) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212065) (lf 140751448047696) (lf 123710025212065) (lf 123710025212065)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 3277151) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855876) (lf 9150449844055423057960) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630403) (lf 891809492638416908) (lf 1630403) (lf 1630403)) (lf 13429734148749317144620)) (node (node (lf 14027071625) (lf 107212987826206) (lf 14027071625) (lf 14027071625)) (node (lf 97318390243469) (lf 954873085050912832) (lf 97318390243469) (lf 97318390243469)) (node (lf 761941) (lf 8117306067439661121562) (lf 761941) (lf 761941)) (lf 1040503)) (node (node (lf 981886983952629915) (lf 1117009268907638868) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564823) (lf 1144050653250650224) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344076) (lf 129753378816036) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17249067259)) (node (node (lf 8191210140627843104910) (lf 8264852999531353325596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021045) (lf 8559919828922833928200) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 9445732879214366670928) (lf 15504023779) (lf 15504023779)) (lf 3260687))) (node (node (node (lf 92919001325703) (lf 3359091) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999369) (lf 9150593959243499175976) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 8191246158425383026700) (lf 128106595147913) (lf 128106595147913)) (lf 1884334)) (node (node (lf 5704491033) (lf 878307491996762156) (lf 5704491033) (lf 5704491033)) (node (lf 12819243183) (lf 9372081002112122585152) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 8117459189826991996954) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1121531563521933496)) (node (node (lf 6241394717) (lf 125357412712548) (lf 6241394717) (lf 6241394717)) (node (lf 12416622761) (lf 891811142845382682) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 15570698344) (lf 140202833862815) (lf 140202833862815)) (lf 70927023611969)) (node (node (lf 10625756967207516225560) (lf 7084387479601361141788) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808194401697948) (lf 11812274184) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1062977070778040484) (lf 3326241)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 9150593952646429409308) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 6051171644292049518604) (lf 17114325167) (lf 17114325167)) (lf 66527500754985)) (node (node (lf 918828892453707908) (lf 878294296514854936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8560081976655523119240) (lf 9298167914032467279916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906611405) (lf 90169483231246) (lf 15906611405) (lf 15906611405)) (lf 2056403)) (node (node (lf 7895918115861830975622) (lf 954870335869190202) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 1144039663100477540) (lf 417811) (lf 417811)) (node (lf 16846135515) (lf 108862389141536) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658419804)) (node (node (lf 990879889489084556) (lf 900812294651707416) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9224227824150620029082) (lf 13288128563) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321745) (lf 140750105870396) (lf 6510321745) (lf 6510321745)) (lf 141304224555201))) (node (node (node (lf 303109) (lf 3178833) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 1008916278297755678) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728417) (lf 87970325725196) (lf 141300197728417) (lf 141300197728417)) (lf 1117020816129425608)) (node (node (lf 11879440521) (lf 878307490923020316) (lf 11879440521) (lf 11879440521)) (node (lf 59927477723149) (lf 109963243290676) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027432137) (lf 127552879132686) (lf 14027432137) (lf 14027432137)) (lf 16980582645)) (node (node (lf 1269787) (lf 117661167542358) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 1117015860944175200) (lf 516153) (lf 516153)) (node (lf 12839492374438441811996) (lf 11812503588) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224522429)) (node (node (lf 88521357582479) (lf 8412670144302153367576) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311917) (lf 1153057307581481030) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345474257) (lf 140752253354076) (lf 141302345474257) (lf 141302345474257)) (lf 3260681))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (node (lf 6912598055) (lf 1008916278968844328) (lf 6912598055) (lf 6912598055)) (node (lf 12027736550504854511682) (lf 1062946278478807052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 139104127590605)) (node (node (lf 936836692953890952) (lf 878307491728326696) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 130304007577741) (lf 1117002671636545600) (lf 130304007577741) (lf 130304007577741)) (node (lf 16376307922) (lf 999895884635029530) (lf 16376307922) (lf 16376307922)) (lf 2089207)) (node (node (lf 2214830107) (lf 1026938375871692886) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361316282518) (lf 9395658764) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298154428528259072156) (lf 8191345250811324891172) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 17114816735)) (node (node (lf 18144022470681) (lf 8486258964412544385052) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138605) (lf 8190993954647226564616) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 8707908158857985982556) (lf 1876069) (lf 1876069)) (lf 3277077))) (node (node (node (lf 13490135177) (lf 3408249) (lf 13490135177) (lf 13490135177)) (node (lf 10920940896786378424328) (lf 9150611973642008690728) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1044949476249747592) (lf 8560226075896518934540) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 70926084186217)) (node (node (lf 10182981046451145162756) (lf 1035935128222482476) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12819226767) (lf 1117009269243183188) (lf 12819226767) (lf 12819226767)) (node (lf 8120885333) (lf 8191345245313766752282) (lf 8120885333) (lf 8120885333)) (lf 8389615723)) (node (node (lf 4093878285) (lf 1117019164512288870) (lf 4093878285) (lf 4093878285)) (node (lf 12953526425) (lf 10738393120) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621479638) (lf 990900781484572742) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926889525345)) (node (node (lf 12953329823) (lf 7822284264148849655836) (lf 12953329823) (lf 12953329823)) (node (lf 1564735) (lf 103363220307976) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 1035913683719208988) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664705601592) (lf 8190993956846249820172) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 66528037642281)) (node (node (lf 9961593105863866925062) (lf 878307490654584856) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11745468579) (lf 1008916279371497518) (lf 11745468579) (lf 11745468579)) (node (lf 6376005711) (lf 846773496498847758) (lf 6376005711) (lf 6376005711)) (lf 1728691)) (node (node (lf 270361) (lf 1144021520219095098) (lf 270361) (lf 270361)) (node (lf 1466515) (lf 136352864600176) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 127554087092256) (lf 14967070875) (lf 14967070875)) (lf 114852675792886373586534460)) (node (node (lf 1302559) (lf 900818891721572376) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 13959299123) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555735073) (lf 122059079008326) (lf 53332555735073) (lf 53332555735073)) (lf 9482770506747171569856))) (node (node (node (lf 90169349832837) (lf 3293521) (lf 90169349832837) (lf 90169349832837)) (node (lf 125906229502117) (lf 1144024267119116318) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197630113) (lf 9445453618654073847820) (lf 141300197630113) (lf 141300197630113)) (lf 7315742819)) (node (node (lf 14027202703) (lf 1026927927893983260) (lf 14027202703) (lf 14027202703)) (node (lf 15906250925) (lf 9298185932829023305780) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 8191246159524894654478) (lf 5839167571) (lf 5839167571)) (lf 16980549861)) (node (node (lf 85232590831888008332066826) (lf 136352865214584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564857) (lf 9372063005305799114848) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 999895885306118180) (lf 139103053766869) (lf 139103053766869)) (lf 139104127525053)) (node (node (lf 87421577519247) (lf 9371900836136794882072) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810909) (lf 5682227753418909384712) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564942032) (lf 129757942218856) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195149))) (node (node (node (lf 7305658333200028598407) (lf 3539303) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503581351) (lf 1117002670025932840) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 108861046964236) (lf 127008023060679) (lf 127008023060679)) (lf 138554371768492)) (node (node (lf 936845490254872712) (lf 1026927928699289640) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 130304812884109) (lf 9150593972437638709312) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376054855) (lf 8117414153830718210074) (lf 6376054855) (lf 6376054855)) (lf 8121032761)) (node (node (lf 1946378253) (lf 1135024766928781398) (lf 1946378253) (lf 1946378253)) (node (lf 4362543145) (lf 806229005224329230) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 9445795905419894161444) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841401)) (node (node (lf 53328528793625) (lf 6862963500321660567580) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472877) (lf 84671522357256) (lf 139101174472877) (lf 139101174472877)) (lf 130307766132963) (lf 3277083))) (node (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 128104984289447) (lf 9298275998224501112872) (lf 128104984289447) (lf 128104984289447)) (node (lf 745551) (lf 9445723834631716569100) (lf 745551) (lf 745551)) (lf 1657395039200706664)) (node (node (lf 2080579607) (lf 878304193998700596) (lf 2080579607) (lf 2080579607)) (node (lf 11879702701) (lf 1026938376207237206) (lf 11879702701) (lf 11879702701)) (node (lf 8120885273) (lf 8707908122574102265882) (lf 8120885273) (lf 8120885273)) (lf 16980599003)) (node (node (lf 85837127663781805736280076) (lf 138551552344176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16711622809) (lf 12013830180) (lf 16711622809) (lf 16711622809)) (node (lf 1144036915530088606) (lf 1044949474571255888) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926621089857)) (node (node (lf 12953329821) (lf 9150449837458353291292) (lf 12953329821) (lf 12953329821)) (node (lf 8523358271) (lf 120955406614536) (lf 8523358271) (lf 8523358271)) (lf 15638257863) (lf 3359023))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 15101075617) (lf 1117002669220626460) (lf 15101075617) (lf 15101075617)) (node (lf 12953575599) (lf 8560181037701221892104) (lf 12953575599) (lf 12953575599)) (lf 9076843046387410583718)) (node (node (lf 1206988890263601156) (lf 3416479) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128105521160357) (lf 9297969755648862617644) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679555) (lf 792718206342217742) (lf 1679555) (lf 1679555)) (lf 2023669)) (node (node (lf 10268893319) (lf 1026927929504596020) (lf 10268893319) (lf 10268893319)) (node (lf 11879686313) (lf 123158725001312) (lf 11879686313) (lf 11879686313)) (node (lf 1549291054145634328) (lf 8191093047033168429088) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1144052860663316666)) (node (node (lf 121506572230797) (lf 5829873772398985314328) (lf 121506572230797) (lf 121506572230797)) (node (lf 105016045559963) (lf 1441911) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051105) (lf 1062971569662165086) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002337))) (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 810734801861902366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691421857) (lf 6936669403027247153164) (lf 106115691421857) (lf 106115691421857)) (lf 128108608659625)) (node (node (lf 11745353871) (lf 1026927927625547800) (lf 11745353871) (lf 11745353871)) (node (lf 12483674284) (lf 9297996781644673400884) (lf 12483674284) (lf 12483674284)) (node (lf 1712209) (lf 1044931880103510030) (lf 1712209) (lf 1712209)) (lf 8121131061)) (node (node (lf 101715631349897) (lf 1026927930309902400) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702591025317) (lf 8265105231896812109908) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057749) (lf 8191345248612301635616) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180221)) (node (node (lf 52229017165839) (lf 963880281621315608) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064438813) (lf 15570722920) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010214945) (lf 122059750096976) (lf 70925010214945) (lf 70925010214945)) (lf 3195139))) (node (node (node (lf 2617368583) (lf 3277149) (lf 2617368583) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 8264952085320225423400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933327044768) (lf 8191093036038052151308) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 62129722662957)) (node (node (lf 14027071629) (lf 878300893987373086) (lf 14027071629) (lf 14027071629)) (node (lf 15906349229) (lf 1135017069743407162) (lf 15906349229) (lf 15906349229)) (node (lf 8043744303020015894674) (lf 8117288053041151606810) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443416757)) (node (node (lf 120409073901723) (lf 1026937276360065108) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466535) (lf 1135032458745348196) (lf 1466535) (lf 1466535)) (node (lf 139103322218701) (lf 120957285662756) (lf 139103322218701) (lf 139103322218701)) (lf 9445872510601273245884)) (node (node (lf 7010483411371519295630) (lf 900806797361922076) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472891) (lf 7674476113383164837896) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 9445732873716808532038) (lf 6913040483) (lf 6913040483)) (lf 3162383))) (node (node (node (lf 1188972293469052932) (lf 3441009) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 31338833158153) (lf 8265105207707556298792) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 129751768203276) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17114652847)) (node (node (lf 14161240211) (lf 1144021519011135528) (lf 14161240211) (lf 14161240211)) (node (lf 11879702671) (lf 1144019866925006912) (lf 11879702671) (lf 11879702671)) (node (lf 118211661586583) (lf 122056126218266) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410315284712)) (node (node (lf 51131384569883) (lf 1135030264486920288) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639513) (lf 999897533097164814) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862875) (lf 13960085584) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808577)) (node (node (lf 10625612834976808796184) (lf 7084360458003596869660) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905906333) (lf 90169080578056) (lf 139100905906333) (lf 139100905906333)) (lf 134705812644005) (lf 3178785)))) (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 8265105201110486532124) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 9445732839631948070920) (lf 12819325087) (lf 12819325087)) (lf 57731273498665)) (node (node (lf 11610988677) (lf 3539327) (lf 11610988677) (lf 11610988677)) (node (lf 128105521160329) (lf 9298023798844391161900) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832771277) (lf 8559982882616152113166) (lf 14832771277) (lf 14832771277)) (lf 2007219)) (node (node (lf 10671546503) (lf 1135014320561684532) (lf 10671546503) (lf 10671546503)) (node (lf 434227) (lf 1035953272043389028) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 999895885037682720) (lf 6376087579) (lf 6376087579)) (lf 70926889492541)) (node (node (lf 121508719763613) (lf 8264843990133075312664) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393243) (lf 120958091190364) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329681) (lf 122058407919676) (lf 70925010329681) (lf 70925010329681)) (lf 141304358772929))) (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 9298023791147809767454) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197728441) (lf 8191048000041778364428) (lf 141300197728441) (lf 141300197728441)) (lf 136904835899561)) (node (node (lf 11879440525) (lf 1135014318682636312) (lf 11879440525) (lf 11879440525)) (node (lf 33538124849165) (lf 9298023803242437673012) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271053890756686) (lf 114358739402766) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7852564565)) (node (node (lf 101165338640520) (lf 1135014321366990912) (lf 101165338640520) (lf 101165338640520)) (node (lf 1098981675520925874) (lf 9298167936022699835476) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492374438441861204) (lf 9445732852826087604256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224719037)) (node (node (lf 88521357615247) (lf 1144024266716463128) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977629) (lf 17181335680) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490641) (lf 122060555403356) (lf 141302345490641) (lf 141302345490641)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 3154452519) (lf 9371810772940340330536) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 936845488912203788) (lf 1728707) (lf 1728707)) (lf 13429788193594314407980)) (node (node (lf 14027202697) (lf 878296496611885096) (lf 14027202697) (lf 14027202697)) (node (lf 130304007577765) (lf 1008916280579457088) (lf 130304007577765) (lf 130304007577765)) (node (lf 134155184283858) (lf 11812421658) (lf 134155184283858) (lf 134155184283858)) (lf 974951)) (node (node (lf 981886983818403986) (lf 1135023667417153620) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023615) (lf 1144052852273938544) (lf 2023615) (lf 2023615)) (node (lf 8265136760400524181660) (lf 140748495257636) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358985951)) (node (node (lf 8191210140627843072142) (lf 9150296715071022415900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399599773) (lf 9445363544462503018504) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 8707908152260916215888) (lf 15369789603) (lf 15369789603)) (lf 3326223))) (node (node (node (lf 11342520453) (lf 3539315) (lf 11342520453) (lf 11342520453)) (node (lf 10920940896786378440740) (lf 9298167911833444024360) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107132035209) (lf 8560181039900245147660) (lf 128107132035209) (lf 128107132035209)) (lf 2080942)) (node (node (lf 5704687641) (lf 954870334929666092) (lf 5704687641) (lf 5704687641)) (node (lf 11879702671) (lf 1008922878186094676) (lf 11879702671) (lf 11879702671)) (node (lf 1108003719927611542) (lf 8191246166121964421146) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315186360)) (node (node (lf 33537319477261) (lf 1117018065000661092) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622745) (lf 999897533902471194) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 15839133804) (lf 140202699612375) (lf 140202699612375)) (lf 70926889590897)) (node (node (lf 10625756967207516209176) (lf 900822190524940316) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401632412) (lf 891809492369981448) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1099005867797004452) (lf 3522851)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 1859747) (lf 9298167905236374257692) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 792711609138135052) (lf 17114325151) (lf 17114325151)) (lf 66528037642341)) (node (node (lf 1171471) (lf 878296495538143256) (lf 1171471) (lf 1171471)) (node (lf 8560118005452542083208) (lf 1135001672419770412) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832738445) (lf 7305649321597894688782) (lf 14832738445) (lf 14832738445)) (lf 2056371)) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 126457259884646) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 114359947362336) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658419772)) (node (node (lf 990895282853224602) (lf 900814493674995736) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548349) (lf 13289021510) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 8560280145480326545468) (lf 8657838173) (lf 8657838173)) (lf 141303956119745))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 1026930676807270430) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288670369) (lf 8117288045344570212364) (lf 106115288670369) (lf 106115288670369)) (lf 1117020816129425576)) (node (node (lf 14026924169) (lf 954870333855924252) (lf 14026924169) (lf 14026924169)) (node (lf 11879686309) (lf 1144024268595511348) (lf 11879686309) (lf 11879686309)) (node (lf 15101206733) (lf 129751902421006) (lf 15101206733) (lf 15101206733)) (lf 16712114405)) (node (node (lf 17044376608787) (lf 123158725681248) (lf 17044376608787) (lf 17044376608787)) (node (lf 466983) (lf 1135030259722092640) (lf 466983) (lf 466983)) (node (lf 123709890978005) (lf 891809494249029668) (lf 123709890978005) (lf 123709890978005)) (lf 139104664527069)) (node (node (lf 122606352326807) (lf 954846691403137048) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311901) (lf 999920075568562268) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890896033) (lf 127558247841886) (lf 123709890896033) (lf 123709890896033)) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3424613) (lf 13355835527) (lf 13355835527)) (node (lf 11745435815) (lf 1026930677478359080) (lf 11745435815) (lf 11745435815)) (node (lf 12027664488512300269574) (lf 103363488743436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 139104127590573)) (node (node (lf 936845489046913160) (lf 954870334661230632) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 103915460010125) (lf 1144024269400817728) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184283858) (lf 1044931880908816410) (lf 134155184283858) (lf 134155184283858)) (lf 2023655)) (node (node (lf 18143888236557) (lf 1035945575126450262) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515577) (lf 16577036300) (lf 1515577) (lf 1515577)) (node (lf 9298167940976408625308) (lf 8707854084876131860516) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17114587327)) (node (node (lf 35736342749213) (lf 756690506821730332) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138589) (lf 8707502788712033533960) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930430972003) (lf 9445777921807710224476) (lf 59930430972003) (lf 59930430972003)) (lf 3326229))) (node (node (node (lf 13490266249) (lf 3424633) (lf 13490266249) (lf 13490266249)) (node (lf 97318121824421) (lf 1035920280788975656) (lf 97318121824421) (lf 97318121824421)) (node (lf 127556839325832) (lf 8191345237617185357836) (lf 127556839325832) (lf 127556839325832)) (lf 62129722695761)) (node (node (lf 10182981059645553180690) (lf 107213927350316) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1564847) (lf 1135023667752697940) (lf 1564847) (lf 1564847)) (node (lf 5839167513) (lf 8560280126788628873242) (lf 5839167513) (lf 5839167513)) (lf 8389615675)) (node (node (lf 6241361933) (lf 1135033563021803622) (lf 6241361933) (lf 6241361933)) (node (lf 16711688377) (lf 16577200160) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708973726) (lf 999907980739330118) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889525313)) (node (node (lf 15100813471) (lf 7896071240443822080028) (lf 15100813471) (lf 15100813471)) (node (lf 4362592315) (lf 8117414143935113560072) (lf 4362592315) (lf 4362592315)) (lf 57731273252903) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 9150620974244193681436) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241696) (lf 8559928838321111941132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13282160193960349040680)) (node (node (lf 9961593105864873598986) (lf 109964250251288) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12550791341) (lf 1117002670428586030) (lf 12550791341) (lf 12550791341)) (node (lf 5436465167) (lf 11812323342) (lf 5436465167) (lf 5436465167)) (lf 9224480056518695862450)) (node (node (lf 204809) (lf 109964250579008) (lf 204809) (lf 204809)) (node (lf 1482805) (lf 138551887888496) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 129753110380576) (lf 14698569883) (lf 14698569883)) (lf 141304224768237)) (node (node (lf 18144022454287) (lf 900825488791437336) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311931) (lf 13959618640) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313249) (lf 127556637229126) (lf 70925010313249) (lf 70925010313249)) (lf 1157564759124213952))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 8265096195010743402526) (lf 125905692565637) (lf 125905692565637)) (node (lf 7121298999747529801888) (lf 792723703766220812) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1941613)) (node (node (lf 10805682313) (lf 107212853608476) (lf 10805682313) (lf 10805682313)) (node (lf 12684992677) (lf 9298023806540972556346) (lf 12684992677) (lf 12684992677)) (node (lf 14430150867) (lf 8191345238716696985614) (lf 14430150867) (lf 14430150867)) (lf 16980549845)) (node (node (lf 85232590957988797898440714) (lf 138551888470140) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515687) (lf 9372081019704308629600) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 1062946280089419812) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345131228)) (node (node (lf 105014032031887) (lf 8265105198911463276568) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570745373) (lf 6051162634893771505672) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013431976714698912) (lf 140753058660456) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 1144024267790204968) (lf 15503515783) (lf 15503515783)) (node (lf 118210990497927) (lf 114358605185036) (lf 118210990497927) (lf 118210990497927)) (lf 130307430383788)) (node (node (lf 1204243) (lf 1035935127954047016) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 9298167925027583557696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376054807) (lf 8560136011600552755226) (lf 6376054807) (lf 6376054807)) (lf 113643749955258445950943288)) (node (node (lf 4093878299) (lf 1026943873429831776) (lf 4093878299) (lf 4093878299)) (node (lf 4362543129) (lf 12013649934) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 12617908284) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841393)) (node (node (lf 53330676293663) (lf 7084324429206577840156) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472861) (lf 8191047997842755108872) (lf 139101174472861) (lf 139101174472861)) (lf 128108474425509) (lf 3490077))) (node (node (node (lf 122891) (lf 3187075) (lf 122891) (lf 122891)) (node (lf 101716705222821) (lf 9372080988917983051816) (lf 101716705222821) (lf 101716705222821)) (node (lf 876623) (lf 8560289126291302236172) (lf 876623) (lf 876623)) (lf 1657395039200673872)) (node (node (lf 5838675991) (lf 878307492533633076) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 1117010368754810966) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967253) (lf 9445777885523826507802) (lf 8120967253) (lf 8120967253)) (lf 16980598971)) (node (node (lf 88521223397517) (lf 139651063988336) (lf 88521223397517) (lf 88521223397517)) (node (lf 9150449853405299277976) (lf 11006828580) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1843297) (lf 1062963873080770640) (lf 1843297) (lf 1843297)) (lf 70926620958785)) (node (node (lf 15100813469) (lf 954873082634993692) (lf 15100813469) (lf 15100813469)) (node (lf 4228341791) (lf 122054918258696) (lf 4228341791) (lf 4228341791)) (lf 15638257831) (lf 3440943))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 8265006124671624773784) (lf 1135017067730141212) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 8560226073697495678984) (lf 12953575583) (lf 12953575583)) (lf 1908841)) (node (node (lf 1206988891270258698) (lf 3441021) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128104447385737) (lf 7084387488397454164012) (lf 128104447385737) (lf 128104447385737)) (node (lf 1794253) (lf 6936669404126758780942) (lf 1794253) (lf 1794253)) (lf 2056437)) (node (node (lf 14429659287) (lf 1035935128759353396) (lf 14429659287) (lf 14429659287)) (node (lf 12953460909) (lf 1117015866312949856) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 11812470816) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 121508719730843) (lf 7084252369413516525592) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001528627387) (lf 2023600) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510338129) (lf 108864268189756) (lf 6510338129) (lf 6510338129)) (lf 141304359002305))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 7084387480700872769566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744801) (lf 84671790792716) (lf 141300197744801) (lf 141300197744801)) (lf 136904835915977)) (node (node (lf 95668115988614) (lf 1035935126880305176) (lf 95668115988614) (lf 95668115988614)) (node (lf 12483657890) (lf 7822284277342989189172) (lf 12483657890) (lf 12483657890)) (node (lf 1513271053890756686) (lf 1062946278613024782) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389566565)) (node (node (lf 828750302635278472) (lf 1035935129564659776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702859460773) (lf 9150548947436481200212) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555767837) (lf 8560280130087163756576) (lf 53332555767837) (lf 53332555767837)) (lf 139105067049149)) (node (node (lf 52228882915343) (lf 1008916277895102488) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860077) (lf 16577790056) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212113) (lf 127557308317776) (lf 123710025212113) (lf 123710025212113)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 3342685) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 900825489865179176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602263833815416992) (lf 846773496364630028) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 68727060930605)) (node (node (lf 14027202701) (lf 954870333990141982) (lf 14027202701) (lf 14027202701)) (node (lf 15906218125) (lf 1144024268998164538) (lf 15906218125) (lf 15906218125)) (node (lf 6241820755) (lf 90170288537626) (lf 6241820755) (lf 6241820755)) (lf 9298276040562678857908)) (node (node (lf 837756402579759250) (lf 1035944475614822484) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466519) (lf 1117019159479058534) (lf 1466519) (lf 1466519)) (node (lf 139103322218653) (lf 122056797306916) (lf 139103322218653) (lf 139103322218653)) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 7822131141761518780444) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399665325) (lf 8117197971152999383048) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181492323) (lf 8191345275000580702288) (lf 7181492323) (lf 7181492323)) (lf 3211535))) (node (node (node (lf 10268778631) (lf 3457393) (lf 10268778631) (lf 10268778631)) (node (lf 57728185999397) (lf 9150548923247225389096) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 140746884644876) (lf 128107132035271) (lf 128107132035271)) (lf 2080998)) (node (node (lf 945853788618670227) (lf 878300894926897196) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1450159) (lf 9298276011418640646208) (lf 1450159) (lf 1450159)) (node (lf 122609976533143) (lf 127553684439066) (lf 122609976533143) (lf 122609976533143)) (lf 9445854497302812360888)) (node (node (lf 2214830093) (lf 1144037463741677664) (lf 2214830093) (lf 2214830093)) (node (lf 94300641436780481642561560) (lf 12013748250) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 123710025195679) (lf 14765391964) (lf 123710025195679) (lf 123710025195679)) (lf 70927023743073)) (node (node (lf 10625756950164884652056) (lf 900818891990007836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7084401006900703232156) (lf 7305649318299359805448) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 134706081079461) (lf 3211553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 963856089681149980) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 9445795890026731372552) (lf 17114325179) (lf 17114325179)) (lf 66528037642343)) (node (node (lf 11611119757) (lf 3309953) (lf 11611119757) (lf 11611119757)) (node (lf 6789194545579406164104) (lf 954873083708735532) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906513101) (lf 8707556835206096961550) (lf 15906513101) (lf 15906513101)) (lf 2056439)) (node (node (lf 14429708439) (lf 1144021519816441908) (lf 14429708439) (lf 14429708439)) (node (lf 483379) (lf 125357748256868) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 103364830920736) (lf 14967087323) (lf 14967087323)) (lf 70926889361469)) (node (node (lf 121508719730829) (lf 8412417942723020161048) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001528610971) (lf 12617932860) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332689952801) (lf 127555966140476) (lf 53332689952801) (lf 53332689952801)) (lf 141304224751841))) (node (node (node (lf 106501) (lf 3342663) (lf 106501) (lf 106501)) (node (lf 99517413531813) (lf 9371810767442782191646) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557105825) (lf 8559982881516640485388) (lf 106115557105825) (lf 106115557105825)) (lf 128108474212521)) (node (node (lf 14026924173) (lf 878294296783290396) (lf 14026924173) (lf 14026924173)) (node (lf 59927477723173) (lf 954873084245606452) (lf 59927477723173) (lf 59927477723173)) (node (lf 1513271053890756686) (lf 120955809267726) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7852564533)) (node (node (lf 828750302635278472) (lf 1144021520621748288) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098979476296319140) (lf 9150593984532266614870) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839366271999406669852) (lf 9445777888822361391136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224653533)) (node (node (lf 105014166282395) (lf 7896161310237346398232) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311925) (lf 17181892736) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025113761) (lf 127558113624156) (lf 123710025113761) (lf 123710025113761)) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3342687) (lf 13355786375) (lf 13355786375)) (node (lf 6912548903) (lf 954873083440300072) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 999895883695505420) (lf 1859779) (lf 1859779)) (lf 13429788191944845590572)) (node (node (lf 14027202721) (lf 878300894658461736) (lf 14027202721) (lf 14027202721)) (node (lf 103915728511117) (lf 1026930679088971840) (lf 103915728511117) (lf 103915728511117)) (node (lf 14765695186) (lf 891809493577941018) (lf 14765695186) (lf 14765695186)) (lf 974935)) (node (node (lf 981886983952621714) (lf 1144030866671910996) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1368215) (lf 9372081032898448162936) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344028) (lf 8191246171619522560036) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17249067231)) (node (node (lf 8191210140077751713934) (lf 900812294920142876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 5682236760618164142088) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007331) (lf 8560289170271767347292) (lf 15504007331) (lf 15504007331)) (lf 3195157))) (node (node (node (lf 13490004101) (lf 3252619) (lf 13490004101) (lf 13490004101)) (node (lf 10920940888539839889416) (lf 8486529186987256873000) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 127557309112518) (lf 8117504218126684389388) (lf 127557309112518) (lf 127557309112518)) (lf 17047535790)) (node (node (lf 5704687645) (lf 1008913530458210348) (lf 5704687645) (lf 5704687645)) (node (lf 11745419407) (lf 1026937276695609428) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 8117504225823265783834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056315)) (node (node (lf 51129505521677) (lf 1135032463510175844) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622837) (lf 10737836064) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 17181311104) (lf 140202699612319) (lf 140202699612319)) (lf 70926889590881)) (node (node (lf 10805829789) (lf 837755300114546716) (lf 10805829789) (lf 10805829789)) (node (lf 9298010295745849426076) (lf 936845488643768328) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1099008066820260004) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1026906484464451612) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 78074720927756) (lf 1581121) (lf 1581121)) (lf 62129454227497)) (node (node (lf 9961448981879698046982) (lf 878300893584719896) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8560118009301034123400) (lf 954873083842953262) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906480269) (lf 8117306060842591354894) (lf 15906480269) (lf 15906480269)) (lf 1859795)) (node (node (lf 1677910025) (lf 1035935129162006586) (lf 1677910025) (lf 1677910025)) (node (lf 1532083) (lf 1117019164847833190) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 120957017227296) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658288700)) (node (node (lf 990895282651873420) (lf 7822194189957278826520) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222026805) (lf 13288529990) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321697) (lf 114362497499206) (lf 6510321697) (lf 6510321697)) (lf 1157564759124410592))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 1117002669354844190) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695665) (lf 8191075021639542636556) (lf 141300197695665) (lf 141300197695665)) (lf 1049465172316979368)) (node (node (lf 11879587983) (lf 963877533110681628) (lf 11879587983) (lf 11879587983)) (node (lf 12685025453) (lf 9298167918430513791028) (lf 12685025453) (lf 12685025453)) (node (lf 15101206729) (lf 140747018862606) (lf 15101206729) (lf 15101206729)) (lf 16712114389)) (node (node (lf 32437673631771) (lf 125357748936804) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 1144037459111051360) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218715) (lf 936845490522816548) (lf 139103322218715) (lf 139103322218715)) (lf 139104664527037)) (node (node (lf 122606352326799) (lf 9150539907251877609496) (lf 122606352326799) (lf 122606352326799)) (node (lf 33538661785629) (lf 1044956071842349148) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345474209) (lf 129757271130206) (lf 141302345474209) (lf 141302345474209)) (lf 3326217))) (node (node (node (lf 13355901063) (lf 3359079) (lf 13355901063) (lf 13355901063)) (node (lf 15503532199) (lf 1035937876733116456) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106338197510) (lf 8117414146134136815628) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130307497500845)) (node (node (lf 936845490254889100) (lf 963877533915988008) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 130304812884133) (lf 8412724209487914467392) (lf 130304812884133) (lf 130304812884133)) (node (lf 16376365269) (lf 1062946279418331162) (lf 16376365269) (lf 16376365269)) (lf 2023639)) (node (node (lf 33537319477275) (lf 117660831318102) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543157) (lf 1044933529236733964) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 9445723847825856102436) (lf 1826911) (lf 1826911)) (lf 9445881521099733975230)) (node (node (lf 53328528793629) (lf 9150341751067296202780) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472885) (lf 9445372551661757775880) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430971941) (lf 8707908159957497610334) (lf 59930430971941) (lf 59930430971941)) (lf 3162395))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 9150620980841263448104) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249747592) (lf 8560280119092047478796) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 70926084186193)) (node (node (lf 10182981059645553131524) (lf 1116999921515298860) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1433743) (lf 1144030867007455316) (lf 1433743) (lf 1433743)) (node (lf 8120967255) (lf 8560289133987883630618) (lf 8120967255) (lf 8120967255)) (lf 8523833403)) (node (node (lf 6241624093) (lf 1144040762276560998) (lf 6241624093) (lf 6241624093)) (node (lf 12416524441) (lf 1044923081459916832) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621479582) (lf 1044943977013116998) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926889394241)) (node (node (lf 10805813401) (lf 8265006121918684200988) (lf 10805813401) (lf 10805813401)) (node (lf 4362592303) (lf 108860778528776) (lf 4362592303) (lf 4362592303)) (lf 13208400238713586335782) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 1116978477548830748) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705601568) (lf 9445372553860781031436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13282196226605860028456)) (node (node (lf 81605370723245044522893318) (lf 954870333587488792) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12550774947) (lf 1144024268192858158) (lf 12550774947) (lf 12550774947)) (node (lf 6375989319) (lf 891809492772634638) (lf 6375989319) (lf 6375989319)) (lf 2007157)) (node (node (lf 2214797321) (lf 954870336271843392) (lf 2214797321) (lf 2214797321)) (node (lf 4094074917) (lf 139651399532656) (lf 4094074917) (lf 4094074917)) (node (lf 16846119067) (lf 140748226822176) (lf 16846119067) (lf 16846119067)) (lf 141304224768221)) (node (node (lf 52229017165851) (lf 7822284261949826400280) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504365) (lf 16577691740) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838161) (lf 129755660517446) (lf 8657838161) (lf 8657838161)) (lf 1157564758855778496))) (node (node (node (lf 1006706695) (lf 3227993) (lf 1006706695) (lf 1006706695)) (node (lf 125906229436549) (lf 1026907583976079390) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 90169349013516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68727060930667)) (node (node (lf 11879424137) (lf 1116999920441557020) (lf 11879424137) (lf 11879424137)) (node (lf 11611185293) (lf 1008916280176803898) (lf 11611185293) (lf 11611185293)) (node (lf 14698602707) (lf 9445723835731228196878) (lf 14698602707) (lf 14698602707)) (lf 16980549813)) (node (node (lf 85232590957989897410068490) (lf 139651400097918) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515671) (lf 1035953266137808996) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 103365099356196) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131196)) (node (node (lf 122606218076303) (lf 9150548914451132366872) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187765) (lf 792710509358055432) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564941984) (lf 140753327095916) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260685))) (node (node (node (lf 9740061028098481635332) (lf 3195245) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1384489) (lf 7896161319033439420456) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 120955675049996) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 138554371571884)) (node (node (lf 221203) (lf 107213658914856) (lf 221203) (lf 221203)) (node (lf 1433647) (lf 9371954901322555981888) (lf 1433647) (lf 1433647)) (node (lf 5839052823) (lf 108861986488346) (lf 5839052823) (lf 5839052823)) (lf 141303956283625)) (node (node (lf 6241361947) (lf 1035951072684589152) (lf 6241361947) (lf 6241361947)) (node (lf 8120705081) (lf 9530433550) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 1044938479454978108) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841345)) (node (node (lf 35736342732825) (lf 900814493943431196) (lf 35736342732825) (lf 35736342732825)) (node (lf 103915996946589) (lf 8559982879317617229832) (lf 103915996946589) (lf 103915996946589)) (lf 130307497681061) (lf 3359007))) (node (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 97318121808009) (lf 6862999537914772619308) (lf 97318121808009) (lf 97318121808009)) (node (lf 647179) (lf 8707863078881247084556) (lf 647179) (lf 647179)) (lf 1007733)) (node (node (lf 5838725143) (lf 954870335466537012) (lf 5838725143) (lf 5838725143)) (node (lf 11879702697) (lf 1144031966519083094) (lf 11879702697) (lf 11879702697)) (node (lf 6510256153) (lf 9445795899922336022554) (lf 6510256153) (lf 6510256153)) (lf 17114816731)) (node (node (lf 103914654638235) (lf 1135043458626453624) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 990882084149420068) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 999920075367235676) (lf 6510338141) (lf 6510338141)) (lf 70926084087873)) (node (node (lf 123708011454621) (lf 1008916278163537948) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341883) (lf 127552476479496) (lf 8523341883) (lf 8523341883)) (lf 15504007367) (lf 3457327))))) (node (node (node (node (node (lf 286727) (lf 3473717) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 1144024266984898588) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 8560289124092278980616) (lf 17114341567) (lf 17114341567)) (lf 62129454243941)) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128105521225897) (lf 9297996777246626889772) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794243) (lf 84671925010446) (lf 1794243) (lf 1794243)) (lf 2007267)) (node (node (lf 10671546515) (lf 107214464221236) (lf 10671546515) (lf 10671546515)) (node (lf 12953460905) (lf 1135030264822464608) (lf 12953460905) (lf 12953460905)) (node (lf 6376104027) (lf 936845490254381088) (lf 6376104027) (lf 6376104027)) (lf 70926889607277)) (node (node (lf 103914654638221) (lf 900805697581842456) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107355) (lf 135802975027270) (lf 12685107355) (lf 12685107355)) (node (lf 8657838175) (lf 114361826410556) (lf 8657838175) (lf 8657838175)) (lf 141304358969569))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 99517145063587) (lf 837756399626174494) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557171377) (lf 7674539165976971395084) (lf 106115557171377) (lf 106115557171377)) (lf 128108608430249)) (node (node (lf 9597722761) (lf 107212585173016) (lf 9597722761) (lf 9597722761)) (node (lf 12483674274) (lf 8265006135112823734324) (lf 12483674274) (lf 12483674274)) (node (lf 184724396580942) (lf 103363622961166) (lf 184724396580942) (lf 184724396580942)) (lf 8389566549)) (node (node (lf 87971199107208) (lf 107215269527616) (lf 87971199107208) (lf 87971199107208)) (node (lf 846777897163571364) (lf 1008922872280514644) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725987057693) (lf 9445723845626832846880) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719085)) (node (node (lf 86441664369572614550798358) (lf 109961364242456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860061) (lf 15839158380) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490653) (lf 129756331606096) (lf 141302345490653) (lf 141302345490653)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3162463) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 8265006128515753967656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 11812306956) (lf 581699) (lf 581699)) (lf 68726792429613)) (node (node (lf 11879587977) (lf 86868935335966) (lf 11879587977) (lf 11879587977)) (node (lf 103915728511141) (lf 1026922977138868282) (lf 103915728511141) (lf 103915728511141)) (node (lf 7852499029) (lf 7305649328194964455450) (lf 7852499029) (lf 7852499029)) (lf 991351)) (node (node (lf 981871590655615122) (lf 116561319690324) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564839) (lf 1135043453861691504) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 127554355527716) (lf 139103053717661) (lf 139103053717661)) (lf 14093889002893577470014)) (node (node (lf 8191210140627843104918) (lf 7895918118056491204636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665309) (lf 8190984947447971807240) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913024035) (lf 9445723872015111913552) (lf 6913024035) (lf 6913024035)) (lf 3244303))) (node (node (node (lf 11342520455) (lf 3482023) (lf 11342520455) (lf 11342520455)) (node (lf 57727112224777) (lf 8412724196293774934056) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 7674737324360576057356) (lf 114912455614601) (lf 114912455614601)) (lf 17047535790)) (node (node (lf 3557007385) (lf 878304193461829676) (lf 3557007385) (lf 3557007385)) (node (lf 11879702695) (lf 9372062987713613070400) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951430) (lf 129752707727386) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315284664)) (node (node (lf 4093911069) (lf 1035953271707844708) (lf 4093911069) (lf 4093911069)) (node (lf 12953526453) (lf 16577151002) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 14899609694) (lf 140202833862871) (lf 140202833862871)) (lf 70927023743041)) (node (node (lf 10625756967207516225564) (lf 810733702350274588) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697964) (lf 8117306057544056471560) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1099008067021611234) (lf 3277089)))) (node (node (node (node (lf 1106053) (lf 3309881) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 1008892085954936860) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 5903597691702104670220) (lf 12819226783) (lf 12819226783)) (lf 62129454243881)) (node (node (lf 13758603405) (lf 878287699444989976) (lf 13758603405) (lf 13758603405)) (node (lf 8560118009301034123428) (lf 1144024268058640428) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432077) (lf 87970459942926) (lf 14027432077) (lf 14027432077)) (lf 2056419)) (node (node (lf 14429642887) (lf 878307492936286266) (lf 14429642887) (lf 14429642887)) (node (lf 417827) (lf 1117018065336205412) (lf 417827) (lf 417827)) (node (lf 14832853203) (lf 8117414157129253093408) (lf 14832853203) (lf 14832853203)) (lf 68726792364093)) (node (node (lf 846764701413228684) (lf 8264852997332330070040) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16845856923) (lf 16577429564) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329633) (lf 129754989428796) (lf 70925010329633) (lf 70925010329633)) (lf 141304224751809))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 963880282023968798) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728433) (lf 6936696424625011425292) (lf 141300197728433) (lf 141300197728433)) (lf 136904835670185)) (node (node (lf 10805698697) (lf 878300893853155356) (lf 10805698697) (lf 10805698697)) (node (lf 59926403915789) (lf 1008916279774150708) (lf 59926403915789) (lf 59926403915789)) (node (lf 184725470445649) (lf 122055320911886) (lf 184725470445649) (lf 184725470445649)) (lf 7852433461)) (node (node (lf 101165808427144) (lf 116561655914580) (lf 101165808427144) (lf 101165808427144)) (node (lf 1098981675319574692) (lf 1026943867859796064) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839492374438441861148) (lf 846773497975242788) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653501)) (node (node (lf 122606352326811) (lf 8265096191712208519192) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221912093) (lf 999907980940656710) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490593) (lf 129757136912476) (lf 141302345490593) (lf 141302345490593)) (lf 3227913))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 6912532515) (lf 963880282695057448) (lf 6912532515) (lf 6912532515)) (node (lf 1630279) (lf 1044931879969292300) (lf 1630279) (lf 1630279)) (lf 13429788193594314358828)) (node (node (lf 792721504878035080) (lf 878304193193394216) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 130304812916909) (lf 109964048597056) (lf 130304812916909) (lf 130304812916909)) (node (lf 134155184283858) (lf 936845489851727898) (lf 134155184283858) (lf 134155184283858)) (lf 2040055)) (node (node (lf 1286173) (lf 1008923977362178134) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 96766150467592) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811278492) (lf 8117504231320823922724) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17249067199)) (node (node (lf 1318945) (lf 8412471988117571960860) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 78074452492296) (lf 139100906021021) (lf 139100906021021)) (node (lf 1035953273856082082) (lf 9445732885811436437596) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3227925))) (node (node (node (lf 11342651529) (lf 3375481) (lf 11342651529) (lf 11342651529)) (node (lf 10920940896786378440712) (lf 1026913081534218280) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114362699792520) (lf 8191291194421656813580) (lf 114362699792520) (lf 114362699792520)) (lf 17047535790)) (node (node (lf 10182836931263069306884) (lf 1026927928967725100) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1433767) (lf 116561655234644) (lf 1433767) (lf 1433767)) (node (lf 6510272597) (lf 8191291202118238208026) (lf 6510272597) (lf 6510272597)) (lf 8523849851)) (node (node (lf 51131384602653) (lf 126456924340326) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526441) (lf 12013797408) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 936857585956028486) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590849)) (node (node (lf 10805829785) (lf 900825489059872796) (lf 10805829785) (lf 10805829785)) (node (lf 9298023808193998979228) (lf 999895883427069960) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1099008067021611172) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 9150611967044938924060) (lf 29140078338083) (lf 29140078338083)) (node (lf 70922862567457) (lf 8117206980551277395980) (lf 70922862567457) (lf 70922862567457)) (lf 66527500738601)) (node (node (lf 9961593097067773902854) (lf 878304192119652376) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8560118009301034107016) (lf 963880283097710638) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465223) (lf 8191093037137563779086) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 2214797321) (lf 107214866874426) (lf 2214797321) (lf 2214797321)) (node (lf 1466531) (lf 1144040762612105318) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 122056528871456) (lf 16846151899) (lf 16846151899)) (lf 114852675792889672121417788)) (node (node (lf 990895282853224588) (lf 7084360455804573614104) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738222026797) (lf 16577511494) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313297) (lf 120959567364166) (lf 70925010313297) (lf 70925010313297)) (lf 1157564759124410560))) (node (node (node (lf 11074117765) (lf 3260753) (lf 11074117765) (lf 11074117765)) (node (lf 125905424130181) (lf 1135017067864358942) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197695649) (lf 8560009903114404757516) (lf 141300197695649) (lf 141300197695649)) (lf 1117020815994978472)) (node (node (lf 14027071631) (lf 1008913529384468508) (lf 14027071631) (lf 14027071631)) (node (lf 11879686285) (lf 1026919678603984948) (lf 11879686285) (lf 11879686285)) (node (lf 123159329734856) (lf 8117459183229922230286) (lf 123159329734856) (lf 123159329734856)) (lf 16712114357)) (node (node (lf 85231410240267290920763402) (lf 13423370352) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515699) (lf 9298276029010826690656) (lf 1515699) (lf 1515699)) (node (lf 123709890977949) (lf 990888686051360804) (lf 123709890977949) (lf 123709890977949)) (lf 139104664395965)) (node (node (lf 122608365609119) (lf 9298113859841822457880) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810925) (lf 5239505895649074839560) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345375905) (lf 140752387571806) (lf 141302345375905) (lf 141302345375905)) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3424615) (lf 13356032135) (lf 13356032135)) (node (lf 15503515811) (lf 109962437984296) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 8560136003903971360780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 138554371768524)) (node (node (lf 936845490254889096) (lf 1008913530189774888) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 130303739076749) (lf 1008911877164236864) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 103364428267546) (lf 1761367) (lf 1761367)) (lf 8658034793)) (node (node (lf 51129505521691) (lf 1117010368419266646) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 1112516660705427468) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 8707863092075386617892) (lf 69825498701911) (lf 69825498701911)) (lf 2105473)) (node (node (lf 35736342749209) (lf 6641602571436743295004) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557073053) (lf 792718205939564552) (lf 106115557073053) (lf 106115557073053)) (lf 13134604257418583777378) (lf 3195163))) (node (node (node (lf 7379454317793297612932) (lf 3473785) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402149) (lf 1116985074618597416) (lf 128104447402149) (lf 128104447402149)) (node (lf 127557309112456) (lf 8707854071681992327180) (lf 127557309112456) (lf 127557309112456)) (lf 70926084153425)) (node (node (lf 10182981059645553180676) (lf 1135014320024813612) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12819226767) (lf 1008923977697722454) (lf 12819226767) (lf 12819226767)) (node (lf 6510272537) (lf 8707863086577828479002) (lf 6510272537) (lf 6510272537)) (lf 17114833147)) (node (node (lf 51131384569869) (lf 136352529055856) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 1044923082466983968) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621446814) (lf 999913478297469008) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926621089889)) (node (node (lf 123705863938201) (lf 864776897878818844) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592287) (lf 114358336749576) (lf 4362592287) (lf 4362592287)) (lf 15638257891) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1134992876326748188) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664705568800) (lf 5903651734897633214476) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 136904835916005)) (node (node (lf 10671480967) (lf 963877532842246168) (lf 10671480967) (lf 10671480967)) (node (lf 102266259734690) (lf 7084387492795500675124) (lf 102266259734690) (lf 102266259734690)) (node (lf 5302181903) (lf 936845489046421518) (lf 5302181903) (lf 5302181903)) (lf 8389599349)) (node (node (lf 3825410057) (lf 963877535526600768) (lf 3825410057) (lf 3825410057)) (node (lf 93091568025198314593337380) (lf 1144050658216755320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675162) (lf 8117504229121800667168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224768189)) (node (node (lf 18144022421519) (lf 8265006119719660945432) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504349) (lf 14899634270) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510223393) (lf 140750776959046) (lf 6510223393) (lf 6510223393)) (lf 1157563659344150720))) (node (node (node (lf 4764803079) (lf 3195229) (lf 4764803079) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 1134993975838375966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933595545760) (lf 7674584201973245181964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 68726792478821)) (node (node (lf 14026907785) (lf 1135014318951071772) (lf 14026907785) (lf 14026907785)) (node (lf 15906218149) (lf 1026930678686318650) (lf 15906218149) (lf 15906218149)) (node (lf 14430134419) (lf 8707863079980758712334) (lf 14430134419) (lf 14430134419)) (lf 16443547861)) (node (node (lf 102815008792731) (lf 963886881576763476) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 9150621013826612281444) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 108862657576996) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345000124)) (node (node (lf 122606218043535) (lf 9150593950447406153752) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187757) (lf 76974940848136) (lf 106115557187757) (lf 106115557187757)) (node (lf 9445746397716005126304) (lf 8191345269503022563398) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293453))) (node (node (node (lf 1188963496369373188) (lf 3309933) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 22542605918217) (lf 8265096200508301541416) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 122055186694156) (lf 963880284776317062) (lf 963880284776317062)) (lf 1135037413527748780)) (node (node (lf 10403111059) (lf 1116999921246863400) (lf 10403111059) (lf 10403111059)) (node (lf 166030416928806) (lf 1116998268758130752) (lf 166030416928806) (lf 166030416928806)) (node (lf 122609976631495) (lf 114359544709146) (lf 122609976631495) (lf 122609976631495)) (lf 141303956283577)) (node (node (lf 33537051025421) (lf 123158389456992) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825541145) (lf 16577052686) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424395685918) (lf 1062952877964492860) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023808625)) (node (node (lf 53330676293661) (lf 8264916049926136627228) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971885) (lf 8707556831907562078216) (lf 139100905971885) (lf 139100905971885)) (lf 134706081112293) (lf 3440927))) (node (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 128104984289445) (lf 7084360466799689891884) (lf 128104984289445) (lf 128104984289445)) (node (lf 876635) (lf 9445732841830971326476) (lf 876635) (lf 876635)) (lf 958563)) (node (node (lf 10268893331) (lf 963877534721294388) (lf 10268893331) (lf 10268893331)) (node (lf 12953460911) (lf 1026943873765376096) (lf 12953460911) (lf 12953460911)) (node (lf 8120868889) (lf 90170691190816) (lf 8120868889) (lf 8120868889)) (lf 17114816699)) (node (node (lf 121506840682651) (lf 1144050657881211000) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751533025091634) (lf 1441843) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690051153) (lf 1044956071641022556) (lf 53332690051153) (lf 53332690051153)) (lf 116061638510494949099438144)) (node (node (lf 12953329817) (lf 1026930676673052700) (lf 12953329817) (lf 12953329817)) (node (lf 4228243487) (lf 129751499767816) (lf 4228243487) (lf 4228243487)) (lf 15504007335) (lf 3506479))))))
set_option maxRecDepth 524288 in
private def p27125 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c7e18a8de49d4714342a54c739d4631cc0b18c2a9d47057c0bb8cf094f71bf43aa4a79804e3a8a535ca7914d61d8453d4f1d867204aa178c2f106a13bde3a78ef69e371eb402f4391862a102c1c84f198b3614ba78bc31507213c5617a82a089d71b542754f138f7221f43d68f11823a017a561c13515853c3e15e8f0d841a0a9242bc87510ad16be2d78f0b8e9a1e6a74bce9705b53c262b6866a9e0f005c0a64f058032090a781c019047d3b9617a8ee48fc3213c3f049f389f227ca75cc2f51d713b7676e814a8f6321843d84f01899214b277fc5a103cd3bf60ce8efb8b1237e277cc83f1065217642e887d10653bde17b866a8f9b21f43e64ef5869210ea779c7bd1d8207aa778c5491c9f3adc3a685710daa393a777c11901e11f3e43687ce80c700a40314eed841a0912775c21300453ba60f187d58faa21ec3f14e6b8a1a39aa3f4c8170fd1393636a8e4c9dcf0bd43374ee5854e3b8e00c80a49dc306640524edf8a2e122276ec01f09113b6e28c81489db3084c153472b8b5e1caa76bc33d067e13aa76ac43d1da7100417982a69da31d4c2ba4ec3806e3b0a767c44d0d353b3628684889d970af470e4ec9841a08fa763c37108753b162c0852e9d7b00440a54e55806e083475e447d902e1f0223cc47d08f23952761c2bd01213b0643087e69d330a9c74c82a2907f21f441f4ebf8e9a3a6a75ec2bd047d3aee28685749d73029402380d89d6f14343a685a70ae93ad617a8e1c9d67168c2574eb18d761cf2757c16f0a5d3ab62ce84ae9d57009c0414ea9890a3a9e36a86d10ae13a9610680229d4702043db87b910f621f43ea87ad027200140304ea1804e018274fc38702913a760a98e7701ba394a3ecc8610fb13a6e17a866a9d33083416d4e9785ea08341534e958b3e30c2749c5910b3e3452395c74d0ae91c7e38f872b0d353a4635a8a4a9d1f26ac2808b1e9d1b17e43324e8b857608341214e8989063a1e18c831700453a162c8859f1a453a0e17a80a49d0316746d84e7f8e9a1e5273ec74d0ae137260da85729b8f20ec42284a708f214b22c9c5931b8e16142c88dce9b8f164c6e3857d1b91164e2c3859d0b26371273dc495012139e624884889cef01e401681650101375e1268dd69ceb1664257485f9096217a739c37502591bfe08484e8881b1b4420686fe8eab1b443aa4e7186260dac1954e6f80be1f0e3e1887b0f5539b619e8339039939ae2d4854e9cd3020c733c4a71ccb1f0440b883a9cc7101c21e44d58d9e13523d7c86d0f5d398643e885c9c031b3c7004e5f86f238021c0c30d026a0e0272ec30d0701396e19e83390385206e40d84189cb3142c0d281389caf07e42204e5581ba04e2729c1391ca337bc3db44d58c5e1352727c10d1c9b12ec2754e4b905221b43e34e49908e21ec418480590ea2012408c8871021391e12a86029c8b176434d4e2b8d9e0ddc7154e438d9e18ac3724e418d9e38aa71fc6910e7d38f620886689bf709ac19a8dfb0fe5298e0d3833514c61f7a71dc175185138e60ae8cc09c670c4c1ea83670d7a0caa433ce3304dd1fd643387f490e721d44394e378d721cfa197c313065d38d637b873c9c671fd443388769c630c4c1b3832a8393200c43841c5838a0d240e44c1f82ba307a410c6bd0e7d1e9e3d388209c5f1b3c3598e2d06761b92434c6cf0d6e0db437247a98f5221a43404e2d8b92180a40dc81b1007220c40146ff8dfe1d52404c7a910120cd242ac88710a938ae35886e490cb219c4324e298d820cb2713c15d1849389618a86d10dfe1a6a194c31306510cb6189832c9c4735ac3848d649c431bcc1bfc30d06fd387e42a88870fe5387610682a096930dd452f4b4781fe04aa52fc10502551f4643087d0949712ec26847438a26051a193c313064d1d063a186850e81292636a8105097613a24ddc6cf0d6626ea2f7c3f50bd3107c19a8dfb103111163678a5e825f17a434385ee824f04bc19e81268883111419c8440948f292c523876114912cd656e8b350ef22ce256fcadf168e1d745a44e1b8d7e179a534c78b080e1d5242dc37505291e963d2885a94cb0d1c21e46eb86e61baa531c875101511862248460937f1b3c26ac3770dd51336266868909a91ff643387fc937b0c640838de6852f1d34335429185220cec14b49bb86ee1ba24dac9bb136a26f427789be94c30de43754a5f86f21ba252eca5d14ca29a42778a6094bb297453184f114bd297627a84fb14b926ee4d689bb09e226ba4d6c4f509f626b270cc5ad0aed385e35986e29c2b04342b7841309d21a443aa4e1385ca19a2708c367087d383e3de884390c2210a706c02b04ce0182705c2c50cb51fc642587f09c13145434d4e07858a1972702c51909111fbe01787ef010701e40414e03807e0182700c6b10dcd37fe03d80989bfb0dc4221482590f620926fdc887101137e608b81e49bef011404c456988261bdc2b44df58f6e37ce43d87c29be304841a84def90f61f526f6c7d710fa1f126f5c85f10961efa3f7c2230f7621b43f74de98baa19222b4c6d10ad21e0c3aa4de78da609541a84de5881a1bfc1c84de3845208dc0114b4587ee076c20f4a7784a20b7a53aca77168a185453a4a778c0e182c53b4de18c0e2c626efc3550616087c1d4831e9bbb04142744ddb80aa118a6ecc355072a10626ebc5c30be9) (q (ReplayFast.packedGroup 6 0x127c04b50158f963f5a809c23906513fee08e8ffaa02311242898488a01f0b14150500d8e12166c298500b86ae1b6a803d00701e1402628984931fc1401e002805ea00b03747c65003905e1c4a3d8c7b103c91f260d185830f9140067bd8fd71fff1f2c4224479805200f478887ad0f561f5c6f984789ffb13bc2294ffb807a3f7a7fcc2b701213fde248865a9feb12447f04ff38a1a39e27f8c7d310893e8617b80a5082619ba178c20d1f410bb617682f09fdf13cc0f241bf837e07041a84fed897e13aa7bdc5831ef53d66798803f093a3d627f5c7ad1e563d2a7f4c4df09853f560138fd51e61205611580228d0320543404f8d833a387e285813883770594028cf8d1e21013e027805106a106e60dd81b89097093470f884a9fcf14240cd81390fab1f540f24fe58a12066c4364f13807a3c4a7b4c50903363da409c480980320912137c8090fe609ba777c4c91ddd3f8e27184c29fc311242444fdf834616243e4cfd703ca3b043e44fdd806a01dc13e80d49fb7015c1a84fd789423f5a23cc19b08f2025a7ecc0dd01e13f5e0d18096910301344404df5808a127c0cd8153012e37d40404e0384ce380a7eac7ad1fa73cac73b4fcd892a3f327e8c2a1002602427e7c49505ae00dc0484fcd858a02427e5c0810fa31f443de4fc98426173a7d4c6b71f513f1e0d2886a9f8b12840d2809a9f8716d42a74fc19e56020a7dfc6c1065d3ef606e8159109d3eee10985ea9f7308fc12185e506553ede396865c9f6b115416e8fb38be219a27d8c4551f5f17c47094fad9c2e19a27d5c2b90cb53e262508f888cc3178424882cb04fe198431b82410e661cb47d4c36d0dcd3e9e00e82429eeb3dd46ff4fa586da0caa7d1c4551c9637da7d0c2bf04853e7e7558f2d1d413e7615c82a09f3717847c54f99800e1fba7cbc1ab01493e566f28e788f7300f43dc4f938a361a6a7c8c2f513753e3e24886571e4f1ccc3908de51e4e1a6a7adc1591eb51ee6013817302361ee40404f8d9e5a02027c5c2cb0cb53e260d280969f0f0afc32d4f858e4e1a6a7c1c4911f031cb432b4f7f83da0292722c5df1c893df63c0873e8277142409d4f7b8a0e14b26f8c1231be13de627281109ebf141c7af4217842e1e827bbc47d01013dd616e89ba9093102478b482b8ab621244154e8d8e9a3a327b9c0dd02ba04e27b8c70107213dbe1a88f6d820e042c0114f6b9be6025a7b4c7d90f92025a7b3c6bf09a53d9615b8f369ec717e422e4f61807a3d8230dc5d50c353d8608d805c9ebf15f42964f5d809a008a7adc0dd02713d6626c87ab104a114a2edc20f0bb53d5e3a68f5585ca19aa445c81511153d4e2fe85ce8c97192c7a8c47f0a5d1cae28c872a9e9f05cc0424f4d8a12037409d4f4b804e02027a4c74d0cc93cf601e80968bb7176c2fb85ce9d3b17e43344e5f807a017a72cc03d1bfd37ee02980a49bc301c422f4dd99e56375e0168082941b283c2ac8a0c935b0114446c4d908a5221e0d2884f1107001404b48818bf2118243ec04508a521ee02684491d4921d60138dfa90db01f474e486b805a394a429c4971e79214624b84a8909f01f472c484b8d96375a423c6c309a11d1e28089ac8beb1b2c2fa46db8d8e1b6a364c6c90e8d115e2238456827b01f409e413780fa04da09dc07d02751146223845088ab111c22a483d8c12378209cc07d0271026e03d809a863f0c2c18f409580f6025204ec07b0139025e03d809688a7111c229482387e63762040c0790101021603c8084810f01e404342099046082240ac82310291fde41187f6866b21d419a481790ea214a3e9c8170fa51f2e40b87ca890321f4240400d90fa00323f6c87d0fd91f6e42787da905f220c4404829910621423fcc8870ff11f7644387dc86cb212c1b2480f90962232405c86d10791fae43688288f4321ec3d047a390f6211a340c86b0d011206417848086cb203c1b2433590160cd2104c7eb041100363d1800c8f431e840064df7893e01ec6fb4e478d9e397a721c6d31c8d1bfe25f86fe9c5f0ddc7214e2d8c3e38ba70bc6d31c5929a63688a689c2b1b4470a4a618d9e29826efc6cf1c2d1bae36786ea88c71124231445d889211726edc4491bb5130e22584c28dd31b3c37446e58d9e1b92371c6cf0dc5039618c80e48dcf1b3c373432b86260caa301c6d30c051ab63568dde88bf112422f45cf889a173a6eec6d51bb9139e36a84e689db1b5427644e98daa13a24ddc2bf1c39218631589ba909321844244e5380f2056406e8e53010d3d1e17282b31c393c6e04187b98f7221f478d4de58a223792752c0351d493d1615982e31c39372628685a91b9103ee17586688133011403d84470f5a1f14413805f00c2025c04c845301f60ffc1258dfa9e871bec152404b8092012a79ec0791e79012e02583509bf73a8402f835f1bf53d0619a880b10ea1fec16f4f3f8a1a16a42b94f3b80523cea70fce1f04d53cf60138f3c8f6b205c3da4f3d81021f063e08817107612a279dc11b00bd3ce62c584aa9e6f0b941504f358e1e14ba799c03f1d413cc601f8f1084930a0c1a842418492004c12041b983720d426f2c50f0d3520366f28e9a8fcf0cd4411880c8faf21f43eb47b18f621f9a797c2bd1d693cb63d68f2b90fa1ee2794c23105213c9e22584889e4b00fc791c0291e213c866c487091b21) (ReplayFast.packedGroup 6 0x434736809508621cc42a6806d13cf0d3c1a28485096e1e7c35a89ed1f923792036c50f01a601b426886b513450256045823b012a10942868513002626a40e6810d069e0d142428f71054e3e0433182db1bb63f2401a8de50e52153435a863308e6268a11dc4250a1a144c00989a9039a0d3c1a28e6d047621ac6f285c913ce176433482e5053628cc04582da946710c4398832d07d1279e2868513055228cc51f82c5118f141460d40958a1a10942898013135207341a78345012a21ac6f285c90cc921ae39486bf0a990256212850d0a26004c4d481cd069e0d1451981990a0a121433586651f020b7417289e70e621ca46f285f7012a0aa40458c4501922f744358bc8812b0aa4012808b118e020c3db8df3012a21ac6454095807a02524f3c6650a1a144c736854d0f2a1ad44f38de49353103c20582a69347268c57b89a509ea26a257bc4f909ee2c124d1caf71346140457d4a338a1a144c21284870c0a28cc2a6872d0e621ca47b88ac3039a0d141a7810b020e3794591821300460a9451f8fc90cc6181473686e903e21e72622c08b05b600d40694ac38696429a55fc24b0bdd2ac624d809a946f1214761808b065a0a941f78f709467289c5a1409d808a127c04e4a278a7210944e1c6b5136b07c43cf463f88621e7a256c585086f12642564425936a153462286bf21721b0c35a868b0d0608142898511086241c421c8425086e143c28687950c7e198c1538e99003a006410682110176030c1a8828d0222139c2fc8459215e28cc4e18cf91baa372c2c28a26938742bc4e14a3394022ac407389a69387334c4e1864113fe28cc09a8abe938728dc5618a048c7f26d42a68c450d7e42e436186b50d161a0c10285130a2210c48388439084a10dc287850d090a19a416e82ef06a242f476180bb01860a3431984771f8a270c273863e918f30b406e88c6a17f00d40398eec938719a416e89c2a17b08142898431087219a416e90bb8a1a2cb255bcccb01ba2ada85cc4850cad402e351900a9433184450c487f902221fa7e3c6190c1e2c52563cc21182603745634c1b99ca32c46308fc71b65231e6168c571836231c63d50b78da61b443324649895211ec24c86490baa325a85ac4850122004c15250a9893612a27e2c05508c1357601e906a988b26d42a68b438a1e1342596cc9b199603745638159156d2b1e62688c718892af6243834500b23a1a55bcd67165a326a51fc23b025d289e4fe8a31026a2af2511c4d9141b161457b49ed8c4a1ba24f3c5f70dd1270e289850d19aa03746c18d5f02b62cb4652463f8a26143431f8cd3194636046ae81a502b6270a463c15b165918fe289850d118e18fc4f38ca702b628024f3c673193d231e4638673199d231e66b88c713ce17546628ce31e1e28340b88c2493cf2d0c56383a1156d18fe28689e70c7d231e51f8a230742289a31fc07b0a1a14146c386730936362c7e281a50f8a28fc51e88c70c7d279e06e815b165a3b6450f89e7074227b276cc6731aed2cb67e28b259bda213a591c2a71db20c5c6f249b5840a14e4394878f0f0a19948548747936a1d1c59184f709e62ca2591cb2509fa2cb23a3c4ff0e8e13e45914baf8c42385a5b4cdf7175e3ef45b450b38bee3792858c04b00ed42be85790b1161a185c58c50b18c2a186458750af94ae29643098a52a15b136462650ab8c0a11cc14a8afb15f2185c52750a98da6143c28684e9068a37942fe84e6a14f0d042078ed91bc94296288851305ea02d48518f7101523a62851c20520e23b92850c4c92139427e0cc8572a13b05cc83e8e0f0a59426e7338e76a133141c24c8480a12f011422a45538b0a129a2a6c54d090a154a84ac591094d11e60a88478a1133cac6f990890101424e76081e4a1230dd4149508f8a3206bc2b94f738a123dca846c2c505493d7e2648f5ea11739942554875804e00f472c80971d42017c1ff80f9049621d2844c001012d421e2429085870e420e0a59081803a0a9283fc4a710663cac83ec02d02e6020283dc03f08a541e61c3814aa0ef1164726834d0c0541d637c8488825b0de4096488188d22202839c4930312152a6f5c02f0baa37aa838c4011e2d41be1fb841aa0db0f84738506b893612a481c8dfea0d31bdc3aa5067801e1182832c48d096d3b162838ec4a0c703046295061805e0abc041505f90a240e46fb466d8e9a19b282ecf71054d416e818885085c30acc10685130a22387415282e11e2d41661648090a0af05b48179034a0ab1c1432e50538b4e39f2828d04d1cca40d2827c47d1b8d4136013904b82da0202824d02d094d3dae7b587aaa08f1b3c3195045805a056406e80810f6e1eec41287cf08a63ff427b80f0a087066475b50419e56410441984a6a08300fc3db87bb104a1ebc22984f700bd40fe2cc903d833640ee24d9037094d40e63e5883aa06f20c46f98f3ca06b166425350338ce600ac7018851205b1ed441d4853892e40b442941bb804e06ea815c72d0a913f0624b802720523f0481550318fd620d2817ce65010140ae01f87ad104e40aa816c03f01021edc3dd88250f5e40ae22a860f1e6537ae3248deb010540a6013902790a240967328082a047142424050218b4e153a80fcdf3202d407600b8076a0271b04809501b8df63c5a7acc02b1eb140662e4869a8c7f18fc2405017808a))) (q (q (ReplayFast.packedGroup 6 0x1a45458a83072a2a1a034c069150a0e8453f406987360eb453e4065910e28c439487fd00ca176c506406594621cc4394881f146a01a403685130a1a019405b81ff0f3a3c7c324823a80cb01b40ff806d14621cc439481210ffa207c51a853d0a72221c03481130a1e1444289850d039e1d5c03280d305ea02547728107144602941548f171bca17fc2e485fd0076040c19c83f110b613b42388a37046628fc8558a5d083e17ba119c233135207360138f1a8243144c2868f71158608ec17a81cc80cb048403280e509b51ff651887310e52207c51a872d0a22144c16d87fd216e0d3a40fc51305ca08ec78f866a8ffb279c15045ef8d9a2974517824b06b203f45a785ee883f092c134841f05be1ff440f4a3f95a22b3430b8a44946f2a5454d84f1152d28d605d8a310e6201b42888513146a3c5c1a48f1c946b14342898a310e5208ec060873105ea0b7455b8d5b02b6332a0e6c101039928c6036806903fe1e7a517ca31146a13d45174a238a262c8c78f866e81ff040c07f8022941b42dc6f249e785ca0bcc16d8f170549231e42482a4910f1a2c18a823b05ca2e0236fc49b1bfd0d4e24d829d807a39bc6ff412b866e0d1409541b185de0bcc1a8410b83161cc42a6409f8bce0afc2f54069813e143c034818b0e6213442a64069813e01b41bc86cf069e1444289848700d2062405d812b168e0d240818f170046022c85a406986f21ba4287850d1bba1b3c1a7851300d218a430f866908ba19941728f1f054a06c417a810b1bc906c62ed85d905b5042e154861f0cca1e0433482dd0a1e144c28684d10a9a053c1a989e680d30cac1a7810b1bca0c6418a834504760a9409582e500d20b6c39690b8821717dc7e4409f80da1ca435a81f50a9901a626d8069053901b6289850d00da062c29e8189013e06c408580cd03f21e7c3cd86b31e3e42e474c864985ba2cb226dc4871d490b8641884a8821728340d8851300da062c0c4809f0a7a053c286850509b6288c36e86df0d6e042c21c82e505c21e6c78f82a305521924631818b05c2062429e88c7187a217c44348c78316418a443c31d15422aa41cd8ab890bf17546304649829e144c2868649010a1edc6598db5109e339a324c14f0a26143404287bf1e56217c41988870c92126c4638a278ce612a2463c1890a2614344634649996219cc3244887995602143db8cdf1b46213e6f78df30942221a085c10b1b0e312c64f8d77199e35ec01681a50562394a085ca270936042c6268c21189e314406e8673109e12a4117c7d9106d042e51b82a9147e08bc0854a3f841a3874123824105de00d414a4a37893602147958833146e36046c18ed9095128de24d8552944f304c64c8ca1194a328c158802d09321f0604186730f81288e50685130a2201b40c58189013e14f40a7850d1446289c74c8a3385ba2ada26dc06d0a7a136c0d84a279e3e41c43cc4a2388721e7a506c1b100da14f485c84db8d66136a4f6cd67034a326a4f3c50d0a262b1a4e1c5d91bc906c60d8823b05ca01b40c4818b05ba144c04f851321750d4e0168352936b18a43a3480d8212008a26dc1f90f3d0d4e04387b71be637bc5b48b5a869f0c5c1098de4853b083401a82448477041c59141b18a261444036818b0a7a3c7c838879a813f0bd47bf8019054e0c54406406d8a22144c03682f5020e027c85290a30e5a42e47b8886b1645027e03680950a1e144c24381cf08621cc415d82c1040a153405b80af013e06640d8823b0d860fa40728039053a008a11dc2b505820aec16182f5020e0aa4287850d0eae2c8c18a83c51bca13a421289b5052211d411d8233069e0d4c6338c6f187e13641338a4e86a7270c4d18585141a1ba454c8a51155e2b2c36684db06a60c2c55f49c398fa310c8198c68869f2f1c5e08a23178508ee287850d09d210944da834f0a1a26d433485c9047526a623a8c05180e288c601434f8a1e14342748425069e26a24dac5f70cd126a601385130a0a394c66944258bfa118a1a7c50d0c0a11d41a78d6b0ce6358a1a7c605025e358c8148d3f1b3a36642ea858515fd08ee23a8bfd17fe2fec5f18bf509b2175457c423388ea31ec63584d9141a31c2083c6d30da219ba04ac2f50a1e144c15082a300320c5c10980a503e23dc439883ef0a9a1b0c6f28e250d9e1e62036c5130a1a1094736806d020e08ec7b884310e620fbc04a854d04660a66361832c8477041c036850d0a26109473682a505460c5c106821104260b94179828f039a0d3c6f287290dba26d2117c2b1055e34ba085cd5f055634ea083c06d0a1a144c2128107021608ec14c410b8a1a144c212806d020e39b4009822f054e0bbc172806b0519041e73684871ee2102c14e82bb056a07341a6810b020e0a34035802280db1094289850d090e01b44d489c308160a747b681cc938726a4036842505321ca4513854c8533144c2868487158607341a7810b020e2c8c14c8022935301b421285130a1a02547b882a505460c5c10982f3039a0d3c6f2823b8e52270c2a640958a26143424384310e620fbc1f5854d06261b0c20581cd069e042c0838eeb1bc901b62868513084a39b400989a9039a01b479b82a51ee210c439883ef0a9a1b0c51b832d006a08f44f380d280db004c212851300da0ad4172905c80db022c11d84250a1a144c00989a9039a) (ReplayFast.packedGroup 6 0xda41ee83268d2f0c4c18b868b0d2e179c1225107850209d41a8510589b2156a881c10106a1440615d8eb49fa3163474241c183820bde17b8dfa8a5b142429642c1892606341608fd08a5b055c296429f892639b213bc20d053d092613b8248811f14640de82f5014a005c00d8147011e1222843c16703d50a7e1c382bb053d156e0ce850b0ab53af616083870302421c85a8ebd012143fe37f887aa1fb101421d50fb82d6079a87cc41703cd330e0ac816502e6330a40ac23d10293e9e0088fa6a1ef0c4c18b8246a1eb05ac0bb8d1e9e0f06f478380a4a1e7121432e41ab83560522687c17302e2343a812d025095143c62bf85971a5543be0b98d24a1db1b4c23150eb859e430a874c16d1ef5439e1758296a1cb0b8c5e44dcf8b1a168c6e750e383321d142ae50e1841a0ff286fc6bf09a13e4e28e8f92a1bb056404044378b1a10da86dc4850cbd436600a8021047d435e1908240a1ab1a1434785eaa1a71b540868350a1a30f9c09f83eea19f1cbc83450478da6411a866c5f901f53eee1528b691f75432e2488739031639aa851c6b90bd53f9e08081289ed3055c7b44c0582ae3f9a57bc49f15ed0e8e2508c04873f0e8c1cf4f7f892e40d2429c02710a537ae1578dea83930d5c0e44f798ed63dfa4d6c49f13592af61a18abc80cb16d4032405580aa3de2104c30f0411425e15f90a29e9b127c84b4ac385762b0a085c5b5021504b6082812c8e5706bc3954eeb82ba3d32737c4931cdd0f4e1e98eea85330dac14c506d8d7a41b237fc6d50dfd38be3598e2ea023124480850c98bc2196a863c833218b167c32450c389223b72860c5070ab542060cc814c828b0e1c8408144a17b39242ae50bb8d82179a85cc2a91e6d0c361728bc882770c44186813a9c7b38f43324f35806a3cd2856c5b1096d42ae3c68e46a14f125c55f50a5835e14640be81468fcb00143f287cd01e1428e01a8285041a1784121509f86f21b9a838c49b2129418e2cf8cd2845f3ddc1179004a0bb0084150504f8a6a122281bc4990afe129a7bbc4991eed40ae283852e9d9f112c767500582a24012803c2d70cbd1ed66e387b50fa6401a7ecc1511fb140a66c18df684472bec3d5405d80ba001c1115015892e009c8208082905b20b43da8f3a9fd700fc4464a0d908628327edc59120fa05cc264904e9b03099c6c041bb807a06ea7e9c49b206e40d27b8c1431ee13dde2c684a68f97068c25085830a0e1f2a463c49b2069222e33988508deb126c51343fd918e0a821bfc3fd0dea0dfc44586c883933ddc0e4900a911b127444647158de61c527e3c6c31ce13ed635086171f030d8436d4f7f8d3e186436d4f778d460c7a194c6bd06513dae3c783731c013cd613e82429e6726fc1224f1d8c4a199278dc7310a9d3c16013803d1fd6018277cc6b706da1ba2776c36d0d6e0ca257dc49f15f53bae3618e309dcb1cbc32e4edd8e72197276cc4490896276a731c3730f12398a3e5c7cb0ab53a961eb84409d3f05b40424e99806a0c84140823e9ce70b0420f4e6f831a0b4a736c183012120a641485d69ccf0aa475a4e539d6a32ca701c7370d35376e0d281209bab144c0c28e9e9b9714542b84d8385ba3b2a2ffc4a10bfd36060158c4c85a700dc1694d7b858202426afc59909550b4e16980909a5f0d341464cf986d60c9a669c11903c9329677c852e994731ec257419f8b22132457540418082067c04b4c9f9ed6017a64cc03d004e12a44198831106a3cac6f987af1e96025c02f814f0332044c1024c8b807a3c8a63dcfd3106531c63b48ad098df003c7824c6b8056380a634c467109b013423047cb909a1f2c04b4c67853e00740a54c51881a19ba626c49b007a12a48168060989721448168f3298932144622c8350f5e3c8a621c0df0352051a610c2bb1c39306e2f285dd0d35304e0f980a4980f121432d4c0583460482601c0530bfa11825eec1fb1f9d2f261c382a2871714741c58edc90fb127c43e4bc38b3e04744ec4bc18bca17746f24b69857e3c325adc4911d9a2d3e53d8488968f1784596c49516470b5c32d4afb808a37cc4128fb51bfd2be61218241041e0c9434d4af7935a011480a882c827314240ab8138959b05bc2c185071e692b1e2ce84a690fb20946f9804510fa025c26b909e958708341c382a4957f00fc22a4ab98bc21962554c52f1eee2112552c48d154316ac25b4a9b9ca2020254cc42706112a5e3978658952b14342d3902a950f009c4ec4a8580aa3f6a53ec02d010239944284a5d80de39ca527c677095d291603881f5024d28fe0ff8a3780e2049a51ac50d0ae128c677682da945f08646a44a0d906e129a4cbc2ff05411b1e363899701d22832511ce67010128360738aa4933b00f479d4997930a265c076899c93e3014c22f49e786e210fa4edc10509d520a6414887093b300f424d89d7a092017a404c00f101126a601e81cc910f115481884a890b70c14220481f892e1ff62cf84a68e53127c43e46c7930a278c07589f08c93126c25345ff834a3cf22f7c1710aa70aac04344db992232cc2ea8cb0883f124c0c6809086c71b1c1b180f906690e8e1d783b507462a7a04ac095073e275c1ca89da873f02541cc839f14fd08ee7e38a590c1a2952119c2cb0cb9048601e8f6b00c1040e24c8552812b276453e83ab150901b68568c4880d3)) (q (ReplayFast.packedGroup 6 0x1d8456d4699868a1a6427451fb98b2011460a5001855e34c2669c58919a51f260b487c89c1f06947b98ded202d211683e81731c1d20b601f882d1fd511f6874816d20022114000847d209544962838585214143760ac8a229eb744942534e51805a3d6c72890dc933b20d43d7899ca3f3161425389ada06226b27e1c72d1f8541262cf90491e2147de16c841ea3eb0b741a947b589921ed209cc7d71be604e280cc5150a2e1d3432e865b0cca1c9c80c51f385b23b92888c56b222147c60138086952b124454a51ef808e02922e6c2570b9a180a7a8c19b202d19367a8864c9057128426c882b0e5127a630c900a93c70dcc35987930dcd27866ad82ab1a610e7e34c868b0995025604a839f13d227841cb89e293d30ea41ce89e8a3db47b48f78ad90ece2ce28f7c7650efa2b9a8f6c7790eee1d7c56e4c2398aa057461151eb85ea3a72727c50d1c9d43be8f590ef186d47ae0b4816518e947a62b18488a3cf00d41218369220e012c06f51e589223eda8efc1610101414624b9050a0b712fc08480e4a0b300dc82c4deba0b6429a07ac0f509fa03ba23dc673005e0abc6f5847b20491186029846081130d0c19b91df0112178414a51e3830e3f3a72ccba7239a2e0218bc49b1cb1022618b831305ae3f3c0448246a3c31ce489851df862e0c4c01b82d7047d476616a91d8a3bb37fc6f9883121290d4e014811b06a5476e18a8b68a3b30c54189873903160fb28ebc2a9238d475616191c6933f0c5478741d982a2418a0e8c99f03b207444fa499f933e07544c251d3862e0c548465169a2d22e023e0c0270f81422641990891061459e03f84a300b6034289ac02722cd089618a8319226900c60188224a39f473c41888c68c7b20fc24d807b0b32055c2848d5f090218f429751d1906243128b4c317062a45a28e7cdf31bde04e280fd01f0f6d473618b831505720a921afc3ff04960d7c8e5c0f91e814726339859f194546ae24b91aa85c739dc0b2811705c61ef2028c0271536054c0028050944700b45114f5d862e0c642248f5c988b125c01f8c452069471e18b91c5862a0a928e1c2d91cf5470606e8f68a37f02340cb51bd8bbe3e528ddc11d2373099c03151b782a6335a3d8c7b100c5467e0b7919e9df73bec6d142e39d820b8c0f251b58d821a6a171c19905c546ce0b48c5ca3630ad463351af805e415a4e1c5df138546b60a98ce0989300fc62451ab804e4452701c4911c0544562cf9114a35314640de8146a1cb0b3c87251a78a12055c78c51a5870e065a8d1c36104d546860ba919f8e1e14c2633c513030a319a34bd16f05961a5a849cf2b1066040a7afc7bd0b3e424a40fce771e5620cc40f4f4f82e63d3c707ce0f1ebd154e0178552a33b168c25547fd8ffa020a3ecd0050fb220dc21b519b91ca08744774e498062059c18e80ee8abf39242af519985620abc69e4225863a08928cbc02d006230f284dc59f2135428e22684830cba428c32d5195832e051a8c9c5990afe30d266cc15919b13ce633b8f389c7f1a2471f513b8a7a197a701c73922751c963928e029b9f16646e7508ba116020a52bc23b16322c4c3088a569dff105c77f5191940218544e6488384f609cc1a841398336220c09c4b29809a119c22f4b2796521dac593518f892e129a633c38718cd46361c3814ca317056464690858a26062c842409d833202728c4cf4307f9461e7f0847293cb0eb44f251858b4a454a8c1c6b10e7d460615c865ca2ff12347d55041892e41028bec70d0a6145ee2508c9e9d47169475151798a2a15e28bbc46908bd1ff679588330ff9431e79590c6a2eb13842b951738346405a88dc5f1223545c6203866aa2db0b9c8b64435886a0c228b7c313062e08fa8b6c2e906a145ae70086e70d6a15428b4c2e5054d459e0418f2b10661edc6f9849b229a3cf40ec86489dc73b8c79b42e385c637ea8b2c42f0611458e24d8833106220d47958df30f5e3d2c79e81d11cbd45860bb815f19d93f162fc8f631f8a199471e84e90d221d528afc2e5056a0c2213bc2dd04ed45761e482a4813b0b7404e515b950a139423151598b66122c2a7515782e2361a64fc03d193d14ae283852a90eb37cc3d78874a2ab0c4c18a83e4a2a7143443e51518cea3b6a8a7d0690cd512962ce8675094945367558f2d1cbd452e22c8746a2931b3c368879c9db7126c81241af835e05f41c38edaa28f1c143cf514585ca0c228a1cf93029945063e387eb135944fe0b08f04a27b17e47094f198e123c6289dc513030a153a856c48b215944e67328f4aa26f19d4756502f82a640ba882c58922093fbe2778feea057054c0f24f8d8b0640aa783c5191e0d2a6e0a98a9b1f19285630b8a14a26b144c0a64f8d82a63e32899c6b90bd944c60c5854ca25f198c2b8512d862a0c5c15340f182360574078512b8b5214347685129836a0292893c6630c654496818888ca2471b543688576a24306d475b485d8b3a2c0a327c85d0c9d447e201843c9dd306747749004a23b136449850878232421a88dc2dd0ccd44660ce850b0ab9445e2498ecca22b412479851138c02118a871c2f51d36438c0524ee180763b82810c50d2041192e0b7864a8e071d4438151118cc6118a773c6d10da63b9a887c3dd048944363a685a70f39037e06f8022a2170c4c18b8244a21316646be4327845a) (ReplayFast.packedGroup 6 0x118a921c5150911490624685df245a197291fc4bd183548f635e832aa477123432d5029906237cc814523996b2020a8e5c5911cd131ce07f8128989b313483584a918e6097c13188311be6025c1ff91caa46f19cc6c05235855e3aaa919c03d1c1948c601f822300c1293e2cb8a4ea45f11dc4f8522d8e461a6a827c5bb052e17022a1c543209d484e3c09068a0df074c83751b386e61b927b7c40f1edd440e20791028d531aa41d6831ea13f1ad484f4fa587c22082406c1fb237d1ade35b8fa486db1adc1b6832c821f043c4064c7581fe31d2530ca61088a1ac43cd501b879e406a77fc467096d30160cc8efe976715042654b6b8a7e132a5b1c0dd18092d86182879e96b32bec3db422596c6068c0ce8b61044a2d625b1cb631766066c1128b6aa183141c2bf8aa8969b37cc2ff40f181ba03c2574c31910f529ae5708b4d15d1291e5238a6b0eba1dbc3ba8b388b07160c86051ad89d615da889cdf30dbd3a1608d8c729a130b7436f4c2d8b2e166c6894a0b8ad629ea504ca09141613c45084a219a1630b46844a1f8896120c2a784d293fb287c50889fd141d287e50f8a210ee2287250fc777143d38ee241865d0bd9315e62b8c5c99b3101c3aa4789880e1e242214c2999b246cc6184c1f9986307c6148151186538e637e8e089a0f30940ae8c5c94eb00d453a4aeb82d238e24f5caeb13d5307e0b48c1e99b305cc0b28d1498eb07fc58743fb805a0fea639c49b242529d613a8a7498af46b468a4c4f977a313c1338c3a8fa32c5432f43fb82e641f43e880f687030fec1c043a5874a356a45cc8b90045215e32088570cf130b62c1857f1a0d2c2e68a858d1b4120f641e8b0a9847125432b4af38b0a3a12575caeb0a4a14a45834aeb95d6149c579420f841e1a6a5a0cc23168234540aa8ce09847362466b81571a192d060b7816319812cfe0b88d5a962b12142ba4b1398e6362a02bc0572225287e3b68a1e93fb1dac4fe412583fe01c40924b0d985a315c0b18c7494eb082c1214a1b8906121c2a54a19961a28640b98cd894332c346114a138b3a2a1a0afc15f02ee33ca386c70d1e42363a386c70d0e1636ba4feca210eee284a4f5c9fb140a148c4fe43a5940a27ac1d289dc93a3286c50c89d10c1a274a50cc6191431286e4ea8a1d0c1e286a41ec83d162a184c58948898ba229d44444b0f86d604a2586c17102b638ea585cb0f161618345864a758c2e184c46e488991be25dc30a896a90c7218c53a8b4111122cfa52ac5290a4e2502529ca5514a6183c5854a5394a62956303861514a934be22c84ea86eb0dd452e806f1a5d03c601484c901e148ae0b98852a063214481887289ca3142c72852298936426a8b1c02722c537be6f787e319a5488601392209057068c2c185071055489e24b8a22a1bb00bc7344fdf8ad619923f2c1a31fbe1f946695045a08a43728bdc1a322f5486e24f921aa39f38f4834518f857e2da4106865b0cba17942ee91890df63b3c34d851b09113e8e022849f1f451b8e3718ddf0d62195a779d04d02da3bca736c49305a239b431ec0131ec9002e24d819b1ed2025c00587c51be620c431e518d85ca0a8a801c22d0cf933d635086130db52cf6351900b14e7400c4384a718e020ff2537c5d51b5929b634a868f0a3d193641f8e610c9922263078a7090e7068c0cd8cf490c7218c4398a6f0c1229ca439c6170c222cf2431c6190c1a184c536485790ca222233dc67b10c6215c439867f8bea19fc36d4fbd868e0ce41464e5d8936473a652c599194a231a6f6d0172072463a5a5c1b3036e441a571c66b0cca09643014a8b82ae3bf2541cfbd1bda17fa53fc1992319292e2ca84c9135d275e0b487b490ff00fc4eb47178346334a1ddc6bb14950ee600e814c876b1c5c1dc83bb076a2aaa1dcc71715160ee453f4717875e0ecc1d58a828e271bcc389887f1cb919f61b483288bd31c5c33e871888431b2c1ac824d0bd110761fd8e2086631084198841c953f0edc1d28a9e95470e5c1d883a915452b7e5708adf16962b8a912c04523fb3ddc81c8fd68f6304743d8512980a644a406c47d5833a1f52570c74515c147ce3b191fc9f8712447e14ee385ea3b8a7e8c1cf1fa105161618144a1e316648784d5d8ce63572839c5a920e53d4e2ee8f52a25712548f94fed836e44aa7bcc3611ef104260848fec8133127c04c4a7980fa29e257cd10b15f1488e08b87c8a4433c4c8264f018b223c0290fc7490cc9276601485910236276279dc7ab1e75487601390411e95445624b9114a0e71434839521b808a1d347d1c66b0cca0b742f88fa2a3f3126c8fc4f5b893a00fc2c28f5a8fab40142c68151022e1f52732ce6520e147be17a81bd23dd48660168edaa42f00040028eef82d23bba90acd8320bd04e64198139106146f62ec91bc9ea7083c7a95213895240b472f5211804e4102907c02b1785275e24b89d68f6b00a42c8811b0f6948363328e3d14f5482e2db84b6a413119425b4a6387fe298a186c2b506193c3615d8f0ca40f35ac6b486711ad948160178082a4070f041525201899235924f6c9ed1995443e887824290bf217c61e51ff899231724d3c4ff134d2d365a58adf15cb2d2c5a64ae195ca2b7c5a58ae095cb1d7c3b3875b15c92d363b98b4c96971de43b18b4a95c31d7c3ac8ae096971dbc5a551fd8eb2)))) (q (q (q (ReplayFast.packedGroup 6 0xf343718f6b0e5e067c25b8d870a4e13246d04527951a2ab41d48ac8833f194c3288035047a0fdc25d83cd1ed617843718a610e5e149c266819e8a4f2fe46c4811b132626641d4899a879b12ec266823d046e00dc328863b14ae12dc1e68e590a4e132462e87a71b56161424c8aaf01da288a3d3c6d30f3300543288715891241d428a8c1a8bd3145c60d45278a4e29321e6c4cd1b420f34264852795de186457844bb8ca608dc29384bb0bd2295c36985dd0d7219448e38de5002a12222f4c0150ca23b342f486d3002a177432886530d72122430bd1c71bc917a62f085e9006a36cc5fe882d1b3517a683385278ca619442f080350e72004c8c38513231112ee39685e10ca21b8a1fbc653238e00542ee85e10ca2194c35c83f7097610347dd44c3806e311a25dc6d10e5e463a210c4cd0985106e1a386031c791066007845f097a3f821fbc6d11c7212221f8c6d50df248fa1e6ca59149a13ec52843af8ea619aa1d5c6f70d621e0439e435786ae33d214cc77105310e6e0ff8ec686e305c46184329841a0aec74c43279a1e037c0ba8c3281bf037c0b2816918a9037e6878c2e8093012406f431f86e2100c8818351020a15e214dc2fb24990a6629185e883bf0f8c2a2880c827f2c7c569835d027e2acc14c88770fea0c7c1b581df151e0a6c1c9901316220ca459083b30736281c562832719f2296c10a861724c60fda194c36b0726404c588835d20da2c5c1948a0714b608541cc861708410a6e0ef8a8f027e2acc18f8b1f16120eac1ef8fc705350eae0ef8a8f163e04fc559829910e220bc5698b090ef62c843cc869f1b220f141ee8ac5140e149c38a41df863e2c7c09f8ab3053221e43d3886f10222b4c584877b07560ebc59087991b22077c50383c7158a0fcc71043af875641b450381df83be0cc21d5c3b1075e2c848368a06863f3a3c5844299961220745698b090ef613ec57a86c3127a0dac14c8fc707260c7c52d8fb5162208ac11e84f518e62bf40f781f5097629241e68b151cd6133a18fc4f5063e2bf214dc4fb15e904fe58f8b0915a61dec09f84f515fa14044d5829b14b60c7e0378b4885372c7c4f48b1c827f2c7c5698b090a0226ac1d586a30ef60d74438887910061e9c18f813f140e077c837841b14720fd41f98a9d158a04040f78a5d14b6086414d413f90f21e9c58f850113560eac3bd835d100a2d14198841910462a7451c81cf07e22b14080813f0146070a1d5c3ab075a281c59084fb15ea13d42a386bb10253aee09f840b20352c5e1ef9002903b14044d5430186de0c0421d4813899e12ec57e480587ea10623eec6190d5b08640e4429b85362a3a210d263158a0fde14d8a9c879b1aec50384150af6073c51c820507ee204c57e855901fa13d458f909f088a1d5c198881d103220143ee81a7026a2b141e683c9151e2acc18586ad1622218430f8a5b08422c5a409c6bb149212ec75d84ce8fb714342a74381950a118a0bcc1350a4e0e0440981cd0fb605e2027c04f0149454e44784fd1165453607680e9112944c60e68c3102a230926fec1ff1bf943f61b383d108792c6e72d90fc9603199412c866a959f2c0c528860f16012b065678b1b07362b022f7c02f0bdd0d662e68603089a008a137c49b027212aa125c3f504960d641374a6f9b5e29bc6a1508b8e36195a78dc49b211538769238c1a96672cc4599876f15ad07360e681591c3a2f6272fc5b51e353876646816502b2031c66045af886216ba67ec9c31f0533de248865c991b05646654c1385860a8214ec2c32185073659d816502b233040b88c13191a337c2d9811b005a073414e8cdd105a397c67191530f552ce636a86d308b90a762458cd705763f842868e1d19c60b74250829c839b2cec0b8815902ca33046098c8d19be122c2d9802d039a33dc7f0850f19ae1ce41618b39226133de08d8e5f0f563374416918519c507360ac8c8d007a046c6738cc5055e0732646cc1302ca05646608cdf016e321a642c46520c92cee0ac8b3a982705641a98b3b82e6338259cd0df21b52b767a38cc494272ce459d876f15b90d4e08d816502b233040168353229a332c05a8c8686a705940ac8cc102e2053c8b482a9023647d415783531b1e356c8f280b51b22284c642435386a6323477382f5054200640108213016a304c0528cd503e21ce473c83ef22621b0c6f24c8da18632321a9c11b06a62a1c16e859d0b0a430c67e829719ed47d66628eb51c3a3d1c8fa8c8283970cf419c81caa4fb1cbc161865c9de314342d38ef0a4f7146c60d5279a406024293bc36706de0912769c0211da549d620182a6a4e71b5c3bf5271a49e1972937c3c70549487e226844b0bc6188490f869aa4db1aec265526b8e361c9c76752698c3e1992933c0211e6d493e39187351d9d3dc616282f505420a8c00c8021014a3dc49274eb1a0ea3ac2932c34706720a52202c4050395498e125826a828b05f40a252618796197a92fc48d0dc5497624d80972072231a82ac83f20aa14ba88ac02b2229496e01f80610c1e429a41bc843106e40da8cac519232949662ae82dd24af1d143354469809a11a403b512985ea44a2601c4771805495625e856b0a3d494e8c4865ca4a3405c81c888aa49f125424443818de60e02926c36f04a60a32925cb250bfd492606e800ca48f0e24786524589be) (ReplayFast.packedGroup 6 0x356c18e8d308f13120c31586568ebf356c20b8d048eb72014010875b06de3b543af82c30f11238e24186690c46195a3c4c4830cb91d7e3ad836f100a0084769843d07860f64152475b8f12238c3ad880d11ba1d7c7b588de8f131e243ad88050da2101c21e924f07b2471a3c4c75b100a203419f833706e6493c46f844111ba1ddc10188d68eb7201440688e111ba1dac3ad877111be238c46b837304061e22557c8dd11a21dcc4704a8f81d6234a546c6fb10412996278891e9473008476a49d18042304a4d6c1fd100a35a2437c33b14c91b8e2268449124a390c468428f8ace139a0fec60509061b8c402880d13a22e0430290b7051e113422481fd149229349278a8d0836390c444886f1245106e4b8861312cd07f63028805101a274420d86771ac642dc147844d089207f419d836f0c0626b44b8441b889a112420d41fd900a2e044068487003e110c21e80c3249e28e4623876d077e0f5c0fe85b302962cea4e8c80d0c0a42dc1478805089a11244b78e430c060d0c19d8347151e22244378927088610f492782030ed90a3e5628ab3155e181485b8ac5156618442f8880513a218345c0892912d638f4334836f087a094c51c8231051d27464068ac515661b5c4bb461193a218444bb4ab38c0a2a3c5598373124e183c4684ac58c0a120c371886f155f1824303897690df1054402880d155e21ba559c377151d21be302844b12ee29244b58a4d0ca62e045c2886e955f1b5c4064aad8da21bdc76746a986aa1aa2291c523116d2aa6224807308e127864f08c46953b1acc2f5481d804200544348e2f047d184630888dc900b207440284830dc52a3e2418e410dca1acc32b4805889220744029169216e2a3c54e8a8d08312a762418faa951f2034241865d060a2922546c483089a3c9c37b8e36900b42dc8ea8804903b42dc40e4a83901a208477686f7149929866168da10b463452524ca4912f225dc3b789268edb1db44b089630ed6257a52ec8bf1176296e3b588bc8edb1db44bc877712f91db63b8876d12ed24ce499893b0ee224da52cca4d12f61d8c4bb4a5192021da4486481da39a2072526ca4d0ece1de44bf481d857220724c0ca510ece1dcc4c04a5192f61d744bc4a4d925a1d7c4944a4993d224ac3b5892893d31de43b9897c93571de44b041fd93561dac3b988bd03fa24a24d5c8bf12fa07f43bc892a903b120c010844b103921be85186f71835203643789ab13d2203468e8fd5180127a622489e91b3d28e6241927093d327a4437880d1a3a207c6d44a0788d612da4f4c0cb1ad92746306860f11bd26b630c88da935711246cf486f90de31924cdc3cf05492666937823e932703b448e493192d2236430c896a91373dfc41a87af19150e5e1cb88e9073a23ea1cbc397072a2392437cd6d00423d92137c59904dd208e57d8830903b196c32e8f431c89204e57d91d0901b35b42248d9f018202d46328cb51e8e352c4068dbd055e20465ac9204901b2eb42248d9f175620146c88b590bdd201624182cf24e11e6649984ef09fa1c564988ed911351be627b84f51151166e4a089490b03112c224850109ea22744ed893e8a4f1ae42f344c38986255c27988a8898713c427f889e897701348bb43f7935a12b21f8c50902ba3c021dcc38705860ee41524327870e0b0c8414319871e2da212cc59722f908ce2468232813f17742f285e1013e197211bd0551065067e18c80e3183500960cf8653238e0094397800f0ca23f841f88236833f17840cf803508e508de23186d3231d009601b85e1046e318411b84bb0bc200940b98dac804b178411b84bb1b5a36ec2f08ba3004a1c1404087bd10863b141fb8db2846f1c541938805098608dc25d8015004a194438284890a4e14145ce82590b01149e00a86510ca6122429391c70df1149e38a8651002a12242828805098608dc25d8035004a1c1459d859b17f2149c5fd459b8976130c59d8651002a122428283270e2a201411b80250e0a16046d58ce11aca2a0c05c8cac8b032aa42c0859b1ace033468b4237897608dc01b80150ca2194c2448519167620348e38798901b1b4c367912313a207b40c844c3806e194c8e384c316a61e62261c03716a6194c25d91c7006e00543288c5f18ba122426186f91c4d130e01a8037177e194c8e38327002a194424486f9184a130c06e80b924963052402c03718ca00543288805248641d45d58bad1835201625d8db7108a36c237cc6f924f5200e24c8f388f4f19dc6b64715833e00d42f08477096a067a193c19f006a178423b425982e62e720cfc2370e2a067c32987a70f1a295c8e3825881bf0c9c0b380de8f4f1c5411b85e10ca2194c8e382590dc6295a12cc259137510665808e170cc909662f082590832385a38ac4bb006e00942f087050e2a1e9c31d8e5907ed1c560cf84bb006e005401285e10ca21c144018805101a2d545ab8714901b36942bd85ad091243bc2828aa8900b12ec2f08dac9007067c25d8035006e00942f0870517fa200c5da8dcd083220b46e048038af631846d9850702e62aa20cfc5e10ca2067c40184b71b49200e0cf84bb006e00942f0863b1cb20fdc38287a79b5a31844018db2883342dc20c43f787ee1e9c332480382e6430220cc65108323f8437c8c1a8a4f160455443cd8f1e46ca0cfc4bb047a17843288653099a)) (q (ReplayFast.packedGroup 6 0x18bc12242bb882220340fb88050e1a18ac1ee8a5d057620340fb88b70ee623044b48907043a266632388dc916f35243848d428c8f135449b428f88961124147462b901a1dcc0fb899914ba23044798969116e191c3158906933320340fb870d004200544cc880d03ee1c34010801514ba38bc937824694bb20343828179149120164028411133707dc3a083e30042266a402c80513c705e4524880c916b1b042f648058822201445a89ad13c6296e1ee8eec93c726b44f1890b03ee23044b688e1043a350c52d909f0992252a52dc44b14b61ad42654a5b915603ac4a548c1889a23024d6c1f7089a296c35989ad0bcd296e01080151f5209144f1c4d5127522d640281f70042005447b88b513c625b4123824310d209fc4bc86431ad5278e01080151c5e3ea411f48b5882207dc22688b7116a230635985ec916f00849378eec916b20144b688f703ee242c10f8d490c8625e2402c41103ee00843a086b10e761bec3b6c3e3054918ae6a4821f11e510460bc81f7101a22c4208862b117a1db43ba8769117e230435886f70e751db63b688af0c563ea445e476d916e18ac45e841108961db44478805117e1ac42698a5c900b0c6c31588bd082205e445881f7101a113422587050eba1c3446083e91c4a1ad452e476d8c5622f40bc88b1101a42ac45f8773117518ae0bc88b10c562032208c1791162203420888bd0c571de445d441182f222c44068411116e1df445d441182f222c420890ab111e14fc45984870906112c224916b067a13ac27988b4882320342438483089622fc2a8876f117a0e1e35a84d082f32014101880503f205e40fb84870906112c1c387410a960fb635d84d0870f20343b683ed100a07fc1c3895f128e13f44534387803e121c40281f1028e20343b6837302f20e1c0608e63223e19aa0bcc80503ee20342438483085a05e41e883d707b207fc101876d0a9e0fb44f18e23229a252a1f6c4870d6a287a1c3c4870906153c54188bf0ee222da0bcc021240600845328a5b100a18ac0bc842d03ee20341c388f70ee210421c3c3ed1ad6191462388bf070e073252dc02114b505e6402817903f20084532862b090e007c57e81f1028d05e64028393039e121c00f83d7077e0f6445d814b122e25e40f88203119205e44af4afd9176121c2418a830406153a578c3d51c212016402830515e12bd6201917095e3499c4024ac58c8223ba52ec0eb116520164068487003e11044028ea5077e0f640a58ac508860dcc5648a5c95a7229c0738906959334140a88cca958b008493a480580422014221840305412016220880500422992402c441002a00841b9880d090649e401082a507820e1c402462b890600543154aaf955e19c433a8da4955f36e433b8da6951f0ac46ad493192d2191c4bc4889911224c2541cb3b1a0d29961e182a494b70ef41524a39889211ba4f1d153116d20861018442900b44c452e462b83f20242208c20311d90cce02d846e84e304d466b41fd82a6332a0fbc1fd090607dc32b426d84e20ccc13641f783fa20145c28b81082207dc12e880d0906113401080151e4e493c3158923124e278c698824510421bdc7d48ac493c7085410e8a8311f524ce8cd82190436240a315c80517022e149278d5b0906113479381fd1472008400a836724ee18ac69841fd900a2e145c081fd1ad200842258e451266194c7a14933901a10440fe88051ad229645328b81170a112c72284830cba24dc49989e314b529964028b8103fa35a45c2844b1c8a177c40684870906113400f86290cba1db452d897712f21d644bd84071c4a43f448b89070742356c16c83d7188e22ec0a581cc94b720144068483040611047528d0505b20e2c6238ccb02a6296c45f4a59923618a452449ad8c5224ea208c4110906195c0fe88051ad2104420a880d149218a449d8773126d19f65248629126d10460fe88051ad22014406867d08220c4c35e8b851d9e1bdc20a8a5891c70f7c8ae4411900a10445c08b85249d10464028b811ab607dc12e8411100a120c2268b851a623c9c315475b89e2253a315cd65099a18aa33ec1f704ba2014241844d08961b3c3588e011f520cdc208924f1e4e132c6ad8d651a6218ae264831d11f9104601080150bc209120fbc67d03ee1ac43678483089a112c7008fa91c8e0cdc1bb88911e4e23342658a8e83ef238c33e862b135a2034241844b14ca1d6c33184110cb618cc3189069162e07dc3bd877912be159c4aa84f10f12251a0fbc44b12ee24243be896103ee1e244a441f781d603b445488bd00ea07dc093475b901a238c3ad8a5894cb238c3ad880d14b219f432989ad0bbe1134010844b1c4a0a92471c75b11a219f4406892711c6274452648e38eb619f446889270c562034208906911c624a44e8c3771c01238e22587771242159c48f84f1123a1e2635d8b6a8cfb1d6c4d6880d0cfa1e24524467d8eb62abc406462b8eb618ac468880d004244b415389d111c619f446e877911bd238e40688e10ee6237233ec6cf0906113437d8f27230518ae4d6844d004244b415389d10cfa1b3c31587891f1e1bec8c1467d80420a9c3ad89ad101a1134225867d12522b142068e2511c6249c35d8777123a24842b38a64958b2934493467d8cfa26b2559c76312f519f64e889bb100a203433488e30c4e19f449b87791212) (ReplayFast.packedGroup 6 0x112c36184d282f3453447e80e7113904d60c6814f026a0e6416981f7076605e426682ba82f320340fb8179031a0b4c3ae890b04da039c455426d826a07dc169890b031a427c1e34179831a04d4169817911f6039c0768899213e24720fbc39902f220340fb83ab04da20120fbc36b026a1b3c226844b06160cb41b5853f026a42ac35882d3031a053c0bc81f7101a121c00f873d0df6052c1ef8e01029e007c243814b0d8e09c43af80ab1cb50f7e0e68c5302b630921d5c36b05a604d40c6814f090e120c2a58901213e039c450432d86d604d435882d30d9e06340a78179090e120c226844b215614fc0f9916b066e3b3c39286fb04e3053c00f8487028e1b1c196827111f2039c44b439985a605e41d5839911f624ac09a818d029e07dc406844d08960ecc38683e91c4a1ad44c943ab826a06340a781f7090e120c35886f7155a1cec19b916a873304d40c6814f03ee203424384830756427c2a883df0ee60e646d78529128d0f7e0c682d3026a0eac84f890b078f03b44a543ab87560634169880d0ee62b4a1d9c4870906112c1c38550873320340c683b305a6053c0bc81f71e420e641f78c29059a388a1d5c18d05a622ac073890a85a73ea409ac179101a04d4524421b829e121c241844b1506211c2a8413582f2203410d813506261af45568a4d15660c4c35e8aad031a053c0bc81f7101a120c00a892d0ec22484169809107be1d04738853f113213fc48e42d382f2203418986bd155a24b43b08921003e06340a7848703ee0eac0a5844b08922a0c89882d30a7e16a444c891d09ce13cc48f413582f204d447d83c7099a247427f84f111323b6448f43c7901a05e40c69169078e24b43b089210a7e264a1e3c6f70da23b3c35d8992826b203422587630ef20fb409a836a873306340a78487003e0e640a590a508190dae0fb8741031a053c241801506d607dc3a0818d029e121c00f90788733053c241801506d735ec5414135831a053c24384830a9604d40a78487003e0aec2b481471e3e0cb413888f901da2442138c39904e10cb646180ed118904d62438483029e152c226844b003e1cdc15d86d10ad23894392814716ca232409a891685772534076890c843706340bc880d12520f1c15d853f1292086c406818d02f224a41e3853f1292053c0fb8487003e0eac0a582d301d222a2169c6bd0626053c241844d08960dac738832d0e4a0b4c5b3815916a50eae35e86fb07921cf215dc44b24da07dc3a0818d00420eac37d82bb07be0a921d5c94903ee063439d86bd04350aee4a4821b81da24220c6c18d04360aec2088179101a0eac52487790ef615144af43ab831a086c15d8411101a0eac2a283c78a8225821d5c18d13c50db622690ba831b0db410d82bb082207dc406818d0a8a0eac136c4d50efa1d9c4b2418d84da063410d817903ee20342268021002a0f1c12289ad0d661dcc31543c786da1ada136c80d0436097425c826c86db0db410d880d08220f1c0c689ad0ee605e40fb844d0042005488786b30c5719f42f3436d843620341e3826d831a26b43b98646831b06341b6818d04360aec20881f7101a18ac4f185450d7a38d4136462b804220720c6c179101a0634524818d04360aec208880d0a8a174e2a089ab12bd15063be877b12ed09b613689650ec62582136c77b0ed225fa0c6c18d04da12e620882bb0a8a086c40689d1097113564bd876912bd12e646e877d11ad0f1e36782bb089a112c185c725066e3802136c18d0d62104415d8545078e174410d81f7101a09b43498b790e7a0f8c499426d8d621b3c226844b0e4a3b3c1d586fb14a2087469e839512261da448c418d878e0634485893b04da1354470426d84360d540fb821d1a9209b46a38625109625ca136c80d0ce225e20c6c3c704360aec20881f7101a18ac35287750ee611244c0890712be0a3c18583ad043a15044aa8d4916f634fc69e86a9128e12e4383818b031a200440387a919fe30f43fa85d31faa09b2315c21b101a1dcc4cc43c784360aec20881f7101a0f1c22685450c5644cc4ad877b12d518ae460895b0efa25a21e3c21b101a0f1c4b6877312d10f1e40681f7025e05e410d88c113d219f210dc17903ee203422683c7043617b409786b914b1086e0bc8923078e0aec208817903ee2034493862b125629243208d490dc6234410e821b11f6296c47446e382f22bf44df462b889a0084225854512421d943bb892d12521ac41d58e250ed90f1e2088021002a0f1c371862b07c20f8c12346e38dc618ae0bc83c7101a292445b8fa90c5522de010801510d23cca371c2bb082205e40fb880d0a8a248449387650eee24b41d58928878f0aec208817903ee20341e386e30a8a1ae439e89210dee20164968765124d1b8e0bc81f7101a113452486b314b2179a1e3c411078e0f8c163817903ee20344938a59240d0f1e20881790dc620141e38f0c900b20340108015047e38bc52446e3879e3c3215dc411057605e4371899b12551b8e0bc81f7101a201445b812f124629bc3848db9124e181c30a86e2916f20340fb8805116e1c340bc8a5d1182248c57e88d1043a086c5324afd8c5e246a532c8e907ba23ea402c80d0e0a05e4524880d03ee1c343828021100a20761ee926e900b05e449381f7004200543159207058e2074123462b901a008400a8a591236))) (q (q (ReplayFast.packedGroup 6 0xaa401088050d251f761548021002a091c13f8b850d5b3d0c3b64693826a11342258b851a621c7c33fc2ad1ab519e62f886928a4f0aa41698135089a00842258449174a2e8c6dc871f1b1a0ac41568d6918c2351c79a80c508e10c6e241865a84d70aa4241826b0cba09ac293825d055204d400a844b0e360c6c308916f0bc22e9460d431b826a1c6c154844b2146475c85b8e4484d70c6c154852704ba1c541b682d3026a09ac33c88071752487a33cc2a90a4e097438a88d084d7149c18d821510fa093409a875706c209ac3f987f710aa21e433f431b855221f4293824d026a1d5c2268021112a17b4383869d0fba3e0443b87f50cf20c6c15082ff23460ab46b546798fba19e435647dd8552201c51789088cf304d43ab87dd1f02242c43b864510ca19e2356c1350eae25dc35689068e2b113400a868b22de17b2293c2a905a6113400a88c311ae149c38a868b174638ec316916e8e2b235c29388c305a604d438a862d155212d43cf83071ad11c5646b852711860b4c09a8757089a237447088df0c8a23646c787150bda1c1c35f88cd11a62cf407580ed0de6224445688cf101a0f043cf471591ba149c470864511b2363c5d482a90e2a436246cc8dd0a4e23843228ba905520db41698135076e2334464d21f0e0d149e15485f105a6005429388950c5a45bc46448d789060aa432e91d711a317c4464c8010cc9231609a872f171a2e3c93548c3855221f4451c605026a120c226844b0c22197485186b90e5e08d485b860724d61e147128397171921f630282a905a6121c241836d0f3301cc8c34793857e197a3b4c16b0562021238ad2470dc50b8624b887d05c115160fa854e87f3121c241854f0e96286a169c2d3125e1c54169892f0f3204d43c383f90cca187c30343f9826a1e3449d8787127a1bbc3c9891b07f224dc2418657126a19043b48db90a8a199238ac71512711d2e09a844b0d76134c38e8ece85a7112c16984d08d6b228c45542d38d7e1ad416946319b3a13646da42d3899a0b4c318859b174a1d2a318c2d3099a18c4369874b826a24d449b864112761aec38e91691d9d0b4e26681351f06112c2248d9d05a6139c88e8db48c5f01cc317847289d71d2c27583451d9d1b0e46e86c312dd086610c89049183120c32e836c916f121c24188b691731afc241844d0042005432e8e3b1c3618b411f48b78a9e133245ace4d0c8d0f4e0fc8015060a0f5c046830114610636243848307a6153c0c648b387ae46fa451c8a70c82228a42bc021132d203625a88568a4b4364097880c8a47148c4a588bf0a4a258a291ca550a4622ca454c483060a1972450c8bd111e13fc459489f867a3bd242dc6290cad166e22684490d26390c44444fb8896112427d859b0a52258427789db12ad149e22685268bcf113431485e68df70c5437d885a913b1124236846f00e618ca42dc6cf0d623b3a3b2c3d910b50e5e1cb890f0eca23e244ac44d2265219e00a83e3011a28c242bc44900e211ba425c8eb11ca03ac44946c9890e1d2c2b8431b8d9224ac18d88fa8d931b2448583a911ed1b261d886c886db04bc1b690d8900f201c4be480d84e2351a2e9c5d30f3a203240ec4870ce215c23b6c44d08961db2403c9770c8a23d218dc31b076e1b22331c6630541201617e82a08db7121c402469f91fa13fc44a435d8d3e0d7453986da900b1afc50f4101820201da400c6b915591ea612986688f13112c35f8bb28e2b13c427f87148c4f113422486268eeb17c4332476d86261af434d47698c0a181a3b2c3a911cd1d6e37b86b11ef9174e2e9892112521ddc49344fb8a52166c76c84fb0eb51d8622587888a8f1aec225854709a513d64ae84f512a51d7e4a58641128d1cf611c87068e1b1c3445f473b8906195c809865c8d8709348d1438b890e120c226844b003e052c1c583bf0d861a6a39bc61111b625bc30c89708e4b1c9410e89070c82242a392c8e10c822372303c0150036007c2248b0106b2199229fc6290a7d106e09a8757089a1124303864112d6240c0e486051c86106a303c44d0892241c4bb81c90c0a390c30347138c1a23d2386c021002a006c00f88b90c8222ea383c44d11691b8e226844b062646d21f9c3f30e251b2647483ad11c91b0e36786d10f2d1a4e20d860712ed18264b588a309f22542303c41b12de18244b4441b8836181c306896a8c4f095431386028cfb0cf41a682948a53166c29484ff09fa2582294c8a10a5222a2315c67d113e18ac44e467d8cfa18ac27b89408cfb253c27e893e8c8f19f4323894f0a02255a33ec8a1115213d444f4671890e112c22484e709d604342ba464789f213dc4b0462b89e613bc45045818ad223dc56288f28ad324c4322864312d9101608084048a970d847bc824d10cd151630281350eae187c49a88570d911506629870f18b914fe2268a9c865b073c196430b868a0c2a294c4fb0b0113560c58e5e8973112c92142258332089224ec2cf1dc9104624a900687db0ec454f43cd8ece2b921e3c49d22090ece2458ea287571ac41e64099804e02621ccc31323cd0dae2429018865b024c8b3430b867a456a169c5a71c9d0aee0a88ee884e324cc46c88cd043e232a0bcc1a5198103a60bc8895115e03a447e417982f222cc075888e84db08c409741f788020d9c1de843c81cf22f407388a8831b) (ReplayFast.packedGroup 6 0x46416988a50c42219c35a42a7854e0c020c6c2a9031a316c0608d62831b11246ca8301015e32ac0c68f4c84d709ac048844905a611bc1538c5b1b2a0aa46eb87b7104a3d3465582db8162358a153c4491b2a04d405d80a71a2632ac57b921b1b450a66189813506361e7a135c2d3089211bc13580bd014e02440ef857b0532125c2538831104a3d3464d429988923582135c2a9026a11241358c5903be0a3424c849b1b323afc654428d8af600b4734426b8552024424b826b08aa1fac41a84a70af6077a135c001092e11240ef857b1cd247ec10dc0b1188d077e225884709f506366ec8826829b11246ce81350176029c68d8cb315ee486c6da40ed8b3636e2048c0ed029a02441698135096a1e7c0c684fa81db077c15380ed012217c4169889d1b722ea418982d3119204d20efc14d090619740488483029a195c11c8fbf0122120c0a686570472077c37186ed0d820a341898135002a0e4c1e883dd23860e2c10d814d01da04d43ab88bd11620d7445f41df8906195c19f8e28829b024418986bd155a1dd2098c47305a5024614c828d012203b409a84870906112c0a686570cba03ac3cf81f91166437c2a440eb8f120b4c40680eb0d3e2422075c1fb011a04d43ab80eb1292252c351900b10e220bc0ef91bf116606441c983cb123a04c41f9891083bf04d43ab8521152a1c6438883ad0dda1bbc48e8a69129903ae169880d026a112c22486af01d622ac0ef8a9509ce130a0efc1fb05a6203404681350eae46fc459819107260f2c44c813107e6225a0a6c09104d60b4c2a3814d101a077c425414d8122151c14c81350e5e1c9c396826b05a6053404688e511d603ac5228892829b121c226844b003e065c0ca81f903da174c712814c853302440a780ed0be204d45d38ba9054e36e4181863305320234631833305b61ae44008ecf0ba61c740fc88b285b7023409a844b0f3e0c140fc83d705b60a6c2f184d0866711246ce82d30af612d49138da6853317c407682a71b720c0c319826b05a604d43ab88f311ea436447288951a92402c18e88b911ee21c4475882f01d60a64449880d11d90c0e07682a71b7211246ce8091029e09ac16981350eae0974316807317fe00a401f80610f5a3cac8f88c63011a23cc47a88ef11ca170c350882906ad0a9e13586050cf2184409782310e2623ca146c6790c0a0b4c4518611060607260398f28812303b416981350906113400a844b089209345d38ba91b3a0a34089880d00e20fe45ff8daf005200fc02f87ad1e5641f46318091099a148c38f8d8f03920af46a4428d81da09345d48ba70be203a426682d308960fe425a84d10d7e2272126c44b049a03a4268826d89061aec35f8656849b04d4169880d00e2093438d8727025628fc8a48ece849b0b4c038880d026a120c32e86570f3e1e5436d88a903fe101c14680d905b20e6a116c44908da0b4a073c0e71211072618e8175115d03b60e4863b04d60b4c226822d11e61cf4483824d0bda1afc4a380eb01da229c52288ba849b17c431d81c9045a25dc13588f30e7a09343088907026a1d5c80588770fea0854361424d85a618b4136422d83920b4c224822d0c5a01cc239422d839217c4116866522d22002116c61104d60b4c09a8757045a0a9c25184b50f3e0c1447a88cb06c2093433d42a785a61124199822d0c2217c415382f90cd10a9e13588f511ee152c465422d839218ec2f882d3026a121c241844d045a17b438386830d161afc14686650cd21d3416e84fb101a1e2c147837b054e0c041b485bb01aa15440c1814f156d0da609a8487003e02ec2da81f303f6051c5418ab6860328e416942a78036007c17680a302210a3616984b509f508b630881c90c7617c41698135045a230438a90b7243d08b631d82d3026a1cf41169169216e487c1538668845b0b4c09a84b50f3e08b421883d7146e0a32116c13505a612d43ca879f080e11241cd822d113e0a3445a829b890e120c2a488b2851b0b4c25a86db0a5108b616984b5090e007c06181f103f2051c1ef86db114107262f8867903920a6c1168633051908b62c0863b05a604d40398303045a3ef416d8369096a030c180879e845b1604169822d113a160431d82d3026a121c00f84b50f2a1e7c20383d30602030c0f8814707be1c32146c581026a35a41468b6086d32274169431b8d7a2ab42e942c785a6121c2418798854f18ec1698aa90a4a0be46b4429b8be245a4169889d05a642dc25a874b09f509fe0139230839304d4226844b039242dc8b4871e84a70e7c27d41c98cf217c40e48215029704d42438483003e1604129827f051a1e7c1eb84310296153c68c8ce51b5a055c386428d8d260b4a13fc2d304fe04d2129c58105a604d4129827f877e1fca129c58104a618cc18182d300e6008413f829b054d09fe16981350f3e0fa425a808d03f60362129c2d3026a0f443f941c9872619e42f882d30042160413f8d470c660c0c03981c906d20f141468253054d072609a8757039109fe2c083930cf217c409a875704fe18cc11681c9883625f40e4890a84ff16041638d6884d717c4154826b063619e42938569055236e4319827f05a601cc09a802105420a6c3f9c79f0d2712d444e427f84fe35aa293c26b0cf20aa418d85f10a4e18cc34987dd855200844028d6a8d270aa401087dd238a)) (q (ReplayFast.packedGroup 6 0x20d441287af24b5018e6ae925107fe37ac2f98851106a1ebc41c87a50d96007c16f82690ff6018c1b1861c84db00fc6f988250dbe446c853426b837e013a12dcd0504af3d1c67f425388de1982126d04120c1091628690528487345c2c58d1c845b00544128ff31fd6345a10ec2c523c9086633b91e51ad9077e816903683b700548de8f8e83af00f424d802b1899074e344851e83a30c3c18887a0839309543118e16831b005473c414b8e5a12448c0413d8cee3aca09ac13d000a3e22098c1d103b6075c0e9898a81ef142443640f39ce6356a001c0f7000603ca092c045093e3da40018df481db00547f9840c81d7005412b825b004503a600a8b4e81cf125c443409fa15e385c52b40919fb62eea036c74d00d9008600a848b0911007e33992512062417c07e83ff1e81006e3398e74802b03a400a869d05a6006c00f863b0bce112c2688015004225b4355894a804300543538090803f04d400d80210f0e007c00a869d0d9e027c5cf87491d9d027e00a869d0319008600f80e9002a1a7400d86cf05a604d4241844b0892008425a8e5908da3b3c314908b1b6a169c2658daf098e252c048c6a51285008600f80e9002a1a7400d82d3026a120c3cd881d06e636d442d86e8803f03a401084830cae11246ce8555002a112c27384d9003e2562010c2d3002a1a7400d84830a7e179c04f801b026a1e3c048401f8d4a254200ac01b05a604d42248015096a1e1c78e846c802b03b4074801b05a604d424180e70c521b7432b814b031a005401081251b6a04c4074801f089613bc423875f01d50496241801b05a6039c07486290cae121c224812509b2367400f84f70afa162435a8d970a8a3442092c1350036039c36e86cf05a618a40a5818d002a3b3c37686250c0a03a43ab895512b2253c4a889530afa19042e187110bae205c442401581da005422483131726442c5cf8b7909b204920c6c14b026a121c73e414b80361b3c09a844b0892139c275867081cf04d4225844901ce139c3a6867081cf006c073844b070e18aa076c01b05a61124317402181d2006c36782d3026a120c0108015089218a436e8657048a3b3c36480ed1a9234fc6a284d9026325544ac864112a103b609a801b0d9e1b7476786c905a618a4225812509a203b2092c8ff12a2087446a40ed890603a432b844901d61c9431840eb92b613bc4a140e980360b4c09a87811e3a04d400d878d0f0219c435886cf01ce1ba431583370e95039e1698487090601c48c3409180361ac437d86cf05a604d42f3871b118a194c3b68396803f257c4b1864112b5006e16984830892039c00f8091003612d432b862108d9006e00f801b0f3e04d2048c01f003604d43cf809105a6203445289710036007c09a8797051e13e44a9401f8036039c04888c5003e24940748313062a24141ca891481d3024400f80e912ba039c09a8727090e49ac55686d51d4e25d44a98557174103a6048801f12e2039c09a863b0ec239644a2926b0daa13c44a9401f81ce04d431d86d31cb249aa00dc1350036039c396879104a642dc935401b81ce0b4c24188a901d6197432b813101da063400d81c90e6d006e075848301ce04d432b813101da19743c586d105a6005400d801f08920d643a4834d06860cec767826d02960494074418d81d6120c07381350cae04c4076865d0f161b442438ba30e923b3c13685491b5a148c0a5c1f9053503b6073863b01220b4c09a8757089a112c30285df0c4238944b88973120a245437983a1167903ae073863b026a120c07686050cba195c3ca813101d60932098c367090619741e8873a81db08b41698135096a1e52073c09105a6039c07681310c5a189c4b788f112ce190c3ee413181da039c04882d30042005409886210e2a25bc46d88f1029619144b98895047e38cc07381310e2a024407682d30c4223c44b788db029619144b98021002a225411f8971053220343b088a509fe25120a5c2d30c4223c409a8ba9243e1c1c10c8d48826303b407384490c6604c42c08d9d029641747d182f51965052e01086628263039c076904700421ab407380150042090c1388d31228a039c42b40ed81ce04d4163836d111203b45d285250b02181c3a4876c81cf0b4c22680e7096a04c423580710296386c294414b81ce04c406582d300e202fc2358073096a113400a888901da2e945d181df09f6191c85f8a310e9641dc0a54131889204c4169818d0da6039c25a81350c4245a40ef84fb0e961e543cf840707a622da0c6c2d301ce12d4048897112ba112c22484f50a02276c452414d95ee3512073c2d3089211bc0c682a90892039c046814d18b2125c13587eb106a129c74a8301818e311a135c18d01ce023422482a9029a31640488f4d043630520a6c14f05a601c422480850f6e3cac4128833029a09ac32482a799520a360588d6084d704d4224859f0b0a16446888d991b2e07e4886414d8122125c22886f9094d039e1698071031a09ac154844901ce2e9c5d48d9d092e03a4266814d07f20a3463140e784d60b4c03881350906112c22480e901ce134426686bb0d7e408427386b509f218244aa864112b1063604882d3031a344c1538c5b060201c418181650232223a181c2d3089211b404882a91b4e0a9c62d830100e201cc135818d1a2636540a780850f6e20947a68cab0162) (ReplayFast.packedGroup 6 0x125c81490348a7f14fc6e88495008a47f46e68357243633cc6e9819b0b4637b229fcb471b5d14a67978cb1168e32ca292cc4917b113d616a8a96890312045ec4489905a35f21e3c00b078e081c2cf8497094e20c457d8c14878f002c1038c3d222a086c5df41dba16e076a0a6c51302990c9e289818c829b0614193400b8016081c14783c7029a2bdc862883310621f346f98f51202e338c0cc81830e86036c08c8e4909110f1e14782070a4a13d42cf8497094e20c43d1911509262fec1e38bd90a4f144c14f4525851e081c24b8c911a8a167c2538831104a3fac0538be289f713bc5f144eb89d62ffa27ccccb0faa359a265d00517b1130e65787d5190d08b6773822c883f0aa420f867e890f431481c8f50877335b420b8d5a8017002c1e884c284870ab4387816f0c99002e1dc800b182a0ee4005821b040e0ee40058243176e44546084243840e130c2cc84870772002c24b84cb05d6090c81a8833106220943d184f9177213ec5e38507111a00ec87144fb85d606f4052803b1f6113e641f81570a120f1c78c8bc7052e2f2a121c2431efd132e5de91151875130e1dc800b18b9121e1dc800b18c5114e7ab8dba8017121c10384cb08a613d427c800b1d7a13ec2618497055a140405e86750a4735b490d8d668a031c3c2cc8d5f106620fc730864a89f702f46ad400b840e13d4022800b017a332a27cc0bd1a6113d605384f1817a326a277cc9109b302c46984487899613641038d49008a125c8e08ce71d7a121a26cc4d908a513ae65980b11ad513660538cb28997115422944c786ba106a244cebd1b15115605e8d64806300240184453840e114c22a889b17c62ffc1038be9008a002c5ec82b705ca3af45f882ad0e1e122414b8bfb098745cc7ff8acc891330043a086751525121e6c7816f063a166426481191b8e1f4c0014455840e114c622845489071c3c75744518d961b34228445588aa2f3a240cebd17e111560558be888a7081c4098453040e44545fc4453992a02ac69b444b81562f4a1dcc44b08a60ee422a4011802240721dcc0b1017a30548fd820715ee41c472e925d18be20c461281990a3237cc6fb82dd07723e7400e919488ab112c2298455040e2efc88a8c3c88ab081c24084551a8d120624a82d10cb6197435c91690156081c2ec844d188a2fec57b8bce88ab44545fe44538896114c05e8c5c88a7112c103845318822f140158f310f56209485385f101f62bec60b4453840e36b424a82d10cba196c35c91690bb211346a18bf91eb236aa226c3630835112e6b28c47040e112c24b903510622bec224444b840e34c488a8be88893029c64d441d892a382a0f3c1eb03ce13fc0cc877f0e8a2c5220dd0b71c120a7a1fcce5d19950fce6228be287bf1a0420e43dd9d7a2f621ebc07d2045081e1038d1087a7161473443d1904641c2024c66b01462c5200ac01500910f1600a8eb0877f00542a143a1802a3db21cfc0151edd0e6e00a8c74821f00540874399802a31ca07fc01501fd0e5e00a91e8872b00541cc438b802a46f21c3c01510290dc600a8f9486db00545ad4369802a3a1a1b1c01520e90d8600a8ecc86bb005476f4357802a38121a6c0151bc50a7e00a84888047005401142998e9a16ea103c20705320a7c6828be11e8e02c46478cff20c23cac4198851069a19d468e434d808a125c3e288271066405c6fb845508a6129c2ac82dd0be219b468b42999a36081c5f08d05069a0a7c0588c8f21d6345424b907f1a2a128c530857f05310d3e8788d26853f0a7c618434d869a3d1c682434d853e081c6828c3117c233fc68683710162154c5ac8c8e83b70054248848903b646f434385f7069e173a19fc0151fe50cce3398de886372c947c4429f9a0a02f414f4311a05241c2187d039206d0c0e6f982d3906241c2166d21b1ad90b1e53882a4853f081c5f0429b8a0e15fc297428f802a445a13fc4c11835093642087cf000508b600a8ff303b646f42fb8c231f06473c3324207840e344412d824d0459090e1218830849b00ac1268c308487209412142079a0a0a6c688825b040e0b3431e841e840f00ac01f8447056e3d94172918d040e004c14f8cc11e3e01f433385f1214e49244134097807e143475b85a7012e39f2030c02b007e111c41881d11062018441286cb214d09b600a8f551c0a3c7a04bc19909ae025c725907a845b08b468d42439f5e429a116c26d04b6341468890eb048634342f7822d0f6d090e1218c3084e303ec85b85f703b509b6121827104b63444147826d191e0b1c133827e858f125c5bb8b751a4a018425390370b2e34a490d8d2c84db00ac61b8c33181e31ac6c082690cee40dc3d58c39186a1d34136428f9a0a344407d828f0b9a42e2138cd0504b609c4688428f892e03ec2f890a7104e1fac79588351d56129c61991930b2e439c61c42718c0a125c2518271191e2dc45b68d1500c240dc2538d1714c20a3a138c49701f617c485387eb106a3a4c25342518b963d92121c29b1a36005468282d11a22125c7f991e504a2090c2534251904609c2030c07b005600fc24b8447106620c441a8df3104a1ebc6fb9017214e41ec030825107fe03f413183350fce1f7c42c85f50b8a120484c8509034d0a6e6888d05092e34541388823094e40dc2cb82999a2e0a3e90d8d1c84e302ac64742699062))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc3d190e280fb01f40058175041234c46b5802f026e48e2104c1752002204469841d7a136081a0d8c81f040d05d60058c4682b70cfc62f4151867e351209dc88d18f904de15490c313c101f66b28fdb00160f4462e400d8c7a3fe2005c00d001601ee289806189260a7a006c00d1e8e359403080bd00f60184006844f0176081c24b9035106237cc2248497008a3dd46b5407b80c2003403f844f00f60b3409b844880f702ec030c44f00c205440608207027601ec24b8599094e20c46f99173188a01f20a8c061001a01fc22780c1062204dc22780c1040e01ee622823680c300340308f2f00f501860a88061001a04ec054817b1f9e32ca0a8c00d027601840bd8fcf008a125c76582dd1bfe1f1c6f987eb10621ca4253903709ae15ec8478db480c3113c0308557040d018600680610152326c09bc67324290186006813b02f63b0c787838f090a310c765820d0152018401b844f05de016401180e31d963c3c204899f0a8e2d7c12485db03621a6c1918e5480c3125c0228d831bfe41ac6f98675106235b481b806080f7128c06b400d826e01ec00680ab195904de6b2807b801a125c227807b026e05440ad8207206a20d43d78c6b04a5056e060807a82a3156403d413780f600342278137040e324405883f2826f02a4648407b801a01ec2248497089e326c0548207206a20d43d7854880f701fc22782cd0152326c006c44f001a01ec10385291b5e1254022800b06ae47f46d5407d80fa12541ab80bd17f501f605e8bfe80f701fc227800d00f60b32006c0c1001901ee411888a801b002c0ba800d13b22e2c5c48d3703ae19d46b6872b091101863958d66801b00340ba8d6b001612541ab80291a6236046b28d6704d240da006cd6b001a359402d807a801b02ec5ff806117f1002e24b844f0016003409b820700fa02ac05e8bcd007e00a48244137818202a4641400d801a00a40228497089e04dc8248206801b00347a3800b17ae002c022844f07ae02ec10391fd051e3342006c00d0016056c0a89033198905460a8807c82b701f400580bd17b10036005807d001a02ac643415180fe113c06083c6801b113c09b8207001a00fc1118f22826f030403ec00b19950036005807d001a02f40558bcc801b01f422783d7001600341038045017a2f7c8fe833f17b501f6005800d19aa2f5c1eb800b089e081c03e80a7190501f6912833f19a1003605d80c117ad002e0ad8151026e002c10a803f00fa111c06e8c491e4600a433987ad0f56003441290a7049e171c104400b839e01fc227800b0ce631220adc15b045e094e05e823781562f3a117c151045e056c1eb849306c22fbc0538ca082b7121c0a8c44f040e03040a8844f098a081a0a8c23701ba0f5c2278207026e18ec24b815b1cde05420adc23707ae113c10381370926056c5c18b7f1a62075c33a8d6d00ca13520adc23701ba113c10381370c760f5c24b81519ab605440ad831b1acd08de227820702eb02ec5f441518312124c8398097078a39aa09bc175017a0f5c2418137046e05440ba8497089600fc79187ab0f5e209441a907b027a135c6de82450a8905460a880dd1ea211e418d87c71be630243f588310e5204f426b8245181908de0ba82d1017a04dc24183d7046e02f41eb80ab067e130c5e7423782a203747a88479063637cc418813d067e479460541759ad6120c11b803307ae47dc6ad815501ba112418d8174846f120c6b583d717d20cfc27c413787ae120c29780ab026e32cc09b81cf089e01fc1e380bd0156128c1298cb0826f124c0e7844f00fe0f1c82c814f05923d440cd87c50fae037411b81368a5f35ac24181cf089e01fc1e38b471ad1120e2278207090603046ad8d6b07ae1496249873905b21972241c44f040e120c06084c58152326a241c15b01ba0c6c06083931ad60f5c0c48493058a3f346b38013231239aa22ad13b053d0fc62498fcd058a004c861925287bf0b1c14f43d78276338422783d7040e01fc16683df08aa2fe21efc03f0faa3c8c6d587ab0f5e209441a90a7027a17c47a48db087af030409d8d64846f0df48c6413b846e0fc403f844f0b02081c1668aeb0276339c33980bd0a4904ee24b903510661f5c41f8599088e142472e83d70a5a04ec29786f10d4e02ac6598b5d1ee63bac26284830c720f7a2c0c0c107e108de1f88237017a113c5ec8c450ad3030410342378a120fc41688495092e113c060820715d6166411b90348ab301fc22780c10599018e30580628aaf31145f44209841221642fa43f1892e0fc46654551830e470a03dc07b1ad10fc62c88a0d07e1018603f844f059a073c03d8bfd00c2351a1e7c3cf24c1083e1ae865f053e0f8439a8515041e091a2a5c20d24a5148e16292528637011418d4481867e34e20bac33f1acd01ee03f844f059a02a464d82c513b205d2030c07b092e018481b84a70b2e148a0bac63b1cb2125432d865d0bb2177c2268bfb0afe141c81b8e0f106612040ba90548a9334c46358be88a8f02a4658454597fe339c3ea8db48a7f0bfc3ce42cd878e0b3429f4543882619aa29fcf47188d14a64118f7e8623081c1888497206a0f1c7a383c7059a2ef441a87af1e4a081a188c3c718ba0b3616683111e8e3cbc64d42cd840e14a429f8f47008a47f490a8675059a35f229fcf2f195914a610385290a7e) (q (ReplayFast.packedGroup 6 0x2fa40acc09701d6113c0ba815902ca081c8fc82371acd05d60ac80eb005a2d64040415981d6125c2278c9b015e075a09dcac3039904ce0578c9a823f3fb421c9149048a3adc88681b30dc245b486985fb0cd903ae0ba80979e8e007a031c57f0a55007e031800b003e30f203ec0eb06b101b625e84e6803f01f400f8c6b0f5637cc0368df705ba125c4128fb3157d01b600f807d092e31ac3d5882520f6135c55f85f10f5e20d4031800b1fd6425407a806d01f6306460b8245183901b603e801f18d61ebc41a80f500b6113c2518497212a1eac4128feb20f6135c55f85f1206600fc031800b01a60364036813b1b9231da036c06d012d03d633b8eac80db01b4332409798fe0cfc63c401f892e007c2c884a710622bec07a8096822b0b0c50c40f99c7a03a433240e785862f2200fc01f00c6002c62e863b1cb201f4302844f01fa025a00fc097003e002c0318c62803f01f433985d5111620e43d280e710622094031800b01ea40c47a686cd0be62d4400f40f580c6002c5df8063001602c460a40e784ca1b6430e409782ea018e03e80e701f2018c429816120a2009c01f8079092e111c7ad8591212a21fc4188269023e04546f981d1189637ac82f901704c21b2c531406381f2039c03e9169089e181407a849700c63d6c099809724362bec4188ac701fa355204bc0fd1aa1018e07c844f00fa039c01380f523563d6c1038159012e2df46a986731896018c6f5409781f2039c07a807d092e025c28685a905c219cc33b8d5882b3355c3398e8481f301f4073922b01ce113c07a91ab040e03e40ac817f016a0cfc64a417f867e34da0acc07d01ea039c7e08159200234ea0acc44f01ce03d48d581ae81f3113c07380f52356081c7ad8d39016a325a073c0f900fa1814227814d01cd03f624882e505723eac150865d23ca1ae42e6821304e1039e07a8d4902b201f402284970ce6494483580e707fe17cc16f87ff0fc2426c03e81590ce640c4022906b24a20ffc07e817f092e41140d3417fa3f2056607a84fa8267120469b40f99a6203d603e849701ea31ac3d78835212a01f407a82671896125c63587ab104a2afc30685f30d961ebc41a84a720f619dc01f8079005e111c0e88df30f66214c7e082ab23563d6c26e84f701f204846fb83ff14ee1fec3ff87f9066a1f8440c81a7066204cc10b836481f3113c07a807d08f6125c7e0826718d61eac62586770f5e20d425384a300b6181423a82a90556209483d8abf0be205648d582070af6135c0bf80fb01f232b20bfc07d0c0a363c2168f3722be084414983772122268a0acc605052208ec52986b3088a13dc4c840f59fb603d207cc2a90556098a07ac07d089e09e407c867701ea053c0b281cd02e2081c0ac817f17f236c4058872b195a47e46d5417f8a263f0c6c882cf04bd056622780f502ca081c0b881cd00fa03e433b82791ada356c6b285b51c0503d603e80f90cee09e424b802f089e0204795883302b2075c07a80c717f103d624b90eb02fe094c06e80f517e241140588045194d03d601780810f761f3c24b8a23063a03d2129c02f17b2335c05882ab2472321a0bfc17f0a263f0c0638c0082b335946b6849102061cb47788d6681f301f42278497005e11ec005902514fa05940ac820701f2031c12940f993c203e46b2427980fa11ec13c81cd02e2363c1868d6a84f300bc23d80810f6e2bec275427185ca46342268c5084c747948758d9084a711ec302844f17fe053615c8f370b9a384a07ccd6b029a332a03ec07d04a600fc57d8f3a80fb01f422780f9078e002c05a8c1484a703e40058bbf00fa113c07c80c7078d03e640f80f8845f42140e640f981f208bc7ed8d42845f01f407c822f089e081c1298d4902a203e403e91f9045d094e12982a9008a03e48cc9085198a125c8224253805a48e2117c44f035f081c05a8c9081f301f407c822f1fb600bc22791f91b56094c19690152082081c15580811b1206bc59d4253892e113c5fc80c703ad093e13c828704d508be07c802f00fa002c24b822f039e46ac2cf824f094e0abc155883309d63cac040904b18ae32b48728d88845f08bc22780b5040d08be7ed8cac81f303e40d8c44f036103e6129849101f200bc03e822f05520aac76e8d8c84a703e403e802f1b720abc117d239016a32c207cc25300fa08bc13180f905520aac861849123f20d846c54263805e48e415482ab04bf031c8618bf084a708bc022849704e2094c07c82a9055e0aac6c79085208a339a07cc045005e01e4223808313523e7c3db826304be37cc41281d11bee405c7a683ff01f21b2c7a04271818e01f2129c02f17fe0abc91c422f80fa45a41178271018e2f3c80a8f5b055632bc8658ca6845f01f405a802f00fa08bc80a90411eb60abc1558081197e094c6c7422f859200bc0638bd3055e19d41178bd51eae2f42164c02f092e2144812883305520abc1558f2b1b1e462c0404253835e0d4a127c4970ff908de6468171035e356a111c71b0f2d01f60058497089e05d403e8d311ad200bc1298d65044635ac8008237049d094e698802f0b2239a425382a913c220cc79582f523be2f24665424f805e125c22782af202a409c1178e690cea2fbc2cf8d6d2242081a03ec07d193508de734859f015e081a117c49707a5088e31d8e5903b5082633a919c826f) (ReplayFast.packedGroup 6 0x323a0f3c13901ce30546478c91195a32bc017849920ad04e611d80e70272079c62e8d431aca00bc86288331e56096404041e78476079c24d802d20ad079e11d859901ce04e4108828920e239744188835184a37cc40582b90332079a15cc5190ae6135c8ff81190a0508461088dab0346317424d8d650206422412cc30d18ad0846108816d093641c482b9089005e068c6a2421198be41c40d18e5d106230946f981e786ca2ac209cc23b093604e46c48c5d1a860aac1e8413981da084411d888102720d4c0f3849b0659079e0b68599093641c415c90571cba20cc41c883b05ba00bc662883f101e1fa414b8d3d06ae352c33b841703ce09621a9c0e7209e0b7415c432da35e351a15cc49b20e2415c4188001222504e607380ed047608442cc849b1102314c630907102de20ec09c87e9184a146414482b909ca137c1968d2f01aa2c0c33b8352865b384c62342b99cfa15cc6028c64851308ec83888311be620cc3e680e7209e0b7490b86de84230a2411d849b1fa231746c482111a850a2615c823b09360a240b68d4520e2068c84442b98476126c8d782898476126c8388833106220ec41f87a30fd2314c62f816f03460e847bd423b81ce0a2467f823b1a290a2624d80e71a2a039c67f8c31005e0cb4686423b986200bc83888331e563414186823a842300bc0a6c2ab1cd103b60768107812e3652076c0ed017a0402076c09701ce053469f83d701da040604b8d6081db18ec72c82e50572463414481071f3a0c2400c80130422100407690eb22ca0e241e18427209e196487983511c8a384c1ac84e10c4204042b940ed85720b94103809701da413c2cf83f281db0ae48c6828905ca0c242008f9d002600642488fb71fee03b44f386670c4201da1f9c0df032e277c1558d8487af025c62c43c58b4616346e1414d81ce05341eb80bd07890f1e2ca811916c50f1604b8d6e829b025c654814d012e35d40738207029a025c1f980331f9a053c16283c5067e47940c18d730f4e1f6466643c5892a0f1c1e28357107635cc3f4871687e7039c1ebc14d01a90f462cf90dc878f35c472e8ccc878b41c46b843a19fde160a073c0bb01cd0dde8758d6281cf039c0638d62866b43ac64d40e7866a039c808837721d60e3c8658d67199627b4728438fa1d6311a1bbc0e7018e0dda0c6c06503190dde623833f13c2359c8cb909301050dae35986e881cf039c1afc0c71935051602b835081cf0c041af80c71aca039c698802f1cca477c66540e79aca41c441880e7028a37cc16e819915610d9616e80e686bf0c0406389e1193635947328083010a00bc0bb8d3c86b30ae48c6840d1ea90d4e7ab8c64866b025c0638d6086630aac6ad432d8556472a191c499093632e2031c833107e018a188c36b053d0b8617483ae84bf435400f87550831093e1d08350848b012c0708022845f10c42dc42178e5e16ba0dcc2d521ad025e10b8f47045e025c24a821705a2197432d86b922d2176422680bd001606e4122423784be347a0dcc0970182085a04bc2171e8e025c10b81b9061a085c0dc90eb045e0b3c8b4800b05c208dc65582eb01f602c4083866b0bf6093c00582459a2635045fb8f591b4508de11791690016127c02282451a8200bc11d87b71be6209480b8df7046e066416e90b7209e19a42f8845709ae15cc242851505910b8610b81b921d6002c05a8cab1a8236840178cdf16b2477a127c753049e2a641354287a19e196211bd01702f2002c11b8d20848b002c68f8d4f048a33b20dcc09700160c4411782e1042e45a465581b9037a0ae477141b985ca0ae47ce8107231a00641088e9b1d0610340dc828708690c46188800b1b0e0c8c0bb8da08647002c6a0800b1b0e2d642a9431b8b1e43e2188c32705c30b8410b40878f6e021a170c2b9231a0b7e78f8f54810f021c0178d40859b0a7c5e0845482c7058c61342c986ba391432d42b18eee27e2150c2f505823dc213cce170cdd05e60d1817884a7011412942718ba23e0a134c1b71da109863d1826084cb18943a342639c8a1072130c1990146495c2ae425f822e45ec6e24253a2823e22122c02f1be908ee8ef904b198108de022800b1fae3d44677422f842e113c0a6421997ee344c9118da2842f002c6b141d78aa2035a0e9c17b0a95074686a81b194da147c34485ea835f01c43a341a7881a2da20bfc39701d105d637b87830e7d05ce3c1906882b3007c53d413b86c6074c39f40eb93a6273c30989d480bf017c5f640998982039204bc00b18b5017e6bc82671a6900fe19b8343052a45ba00fc3471c2e38f2005c159003e002c251805f007e024c03ccf4701a5017e075921102e900fe075803f02ea3aac1588f4b003e017c03c8f45194d01e603c80eb02ea3d2c75582a9045e05ca03cc1b101d5017e158813b1ab500fe0ba817f007e017c04b8d6a807f03ac013803f00f2007c10a8497088e1edc3dd8f2b104a07443d7883308a22afc75084a90c1e026202fc17f01d605d400f8eab0552017c7a38497095205cc248801f034e43246b441a7843205ca02fc0eb004e00fc03c8497088e20c441a8df3104a07443d78df7202e1144750835f00bd05fe0758175004e410404b817501d63d2c59f817501d63aac0b9801f0552430c729417582b2007c7a38be882e7025c0758d6502e605d490e80ea82eb))) (q (q (ReplayFast.packedGroup 6 0x79c6d0400785d619ac6fd8413033202d40488267005e020c3dd87bd0f5e3b0470680070fde1744028409185d637ec0de8cde80a30144167828680a3361c87a8efb1a2500ee04b80911a7e024461e8091010e2f8c048803b1a62014415490eb09224634136814a80a33aac3db8df3010e01448088c91198a17fc0a840918122021c5df803b0122021c086815b067e2fba0adc29d093200bc19883d2821b03d401d409181220f5c01d863b1cb204340ad849900764044048802b010e07540bb8c4f03b505de0ad8177007508466f28ff483b730546ed8c2483ab021c01d809100a2311a0bbc5550295056e048815b0075048608d89a881fb18ec72c80fc821b17e43328e3d216e124414f8cfd06d9024601d80f5021a126409080910552430c198409184ce00ac812809104e21e9a090c63b1cb2076c6b4410d80760cfc6b380f5867e052a048cf991f3d0146808849105d6433412c80b51bf619ac20981c7021a48ba01dc087007601440488be680a300ec6a1803b187a014401d80971a7d014601d8d31004e00ec043805101ea12642bf90371cd220cc418883505523cac6f987af1e9605dc64883171ec20b7412e830901a210b469e40f580760144013808701ea351c0908f570b22324424d90711cd220cc41c8831106a0aa4795880f1be61ebc7a583171ec205dc16e825d0cd60c240688745082a10b46c8867724e5048601d8d4481eb3a7416e8c9106060c5a028c2eb1bf619ac0cc874500a215fc283826080a341f48668d4705d637ec0cc80b50f7a3cac7608833149e01448738d4a80a3340c2cc816d1bf100ee043821117f2084401d802f01ea07542aa8499047618141338051012600f47b08f0502423e7c3d587af029e06641548df3106a0c5c32482dd0af619a43008d65010e034410d821c80a308446b2803b03aa084465680b500a1098624c90bd094d014624c802f161634547348051055633841868d888477075401d821101ea08ec6b28585051108ee10880f5195a08ec8f58d7e83ab00ec108802f01ea021c130849b007a0a3430282671b02383478281211f3e19dc3d587af029e066415482ab1be620d418b864905ba15ec0ea86690c0236ac14b87a71a4e3644216821c851b36ac6b28289051a17e4332874d1d010a362ce8f571ba50a2624d802f0c9239a4418883522c60aa41558df30f5e0c5c7b082dd04ba3a741848d25085a364a130c08701ea00ec1088261195a44a46d5426184760a2415c828d0b3a098215cccbb016a2bca144c267051232b4146c2eb016a439c6fd81bd1a2a36c462b913902790a2665d82eb016a37ec691819902ca1ec2130cf5719790966175829f1e1237ea11dccad219a36b210ec20521220c2210dc43906b108467ed803a83cf05842848a788077317407a8211007647ac630403b807640dc41887a30a0e15fc24c80f50422014c871403b842203d404381e7007644a462f403b85d600ec6fd866b0c0a11dc4f8856f18bd084607a81e7182a126c01e821118be086c6308e9d05ba477210dc03d1b02383433b87ab18ca37cc6848296842300f424d80e718c23a7416e830f1bfd079e0438bbe83bf0b4c09bc49b1be61e8c0f3403b8a0e15fc24c82eb01ce00ec81b80a504c220c207ac0971b2e025c7ed8c5881db00f4073c1df1c19021e07382db010d039e07384d9010d039e04380a7026e039c04380f501da22040588d69005e02c4108833f1aca412c7958833027a3afc6b642119ace332c8178102826f086c04340f5812e0a3404340ed810e47bc0738087008e02c41938d671aca311c24c858d0a0e05b401781370101039e04380af01623412043c0ed01ea084480880e7010e087401991f7067e02f416291e5077235dc08c82ba843b02f4667414b82960d62043c211043a0cfc043421d81ce03b4108901101ea337c0a98c5a810f03d46a080f51956084407a837701da084480880f51b0e337c62d8da30556213c043421181ea084405e8d628423039c07a821118b632ac66f8fe51b41084607a8d4101ea358c18680f51b42039c62d8d87063a132408c83fa829b1ef44218ec10f6e1e8c0b681a309420e8487440e781ea039c6894139892a0b640a640f581ea13c407680f5017a220407381391a0a35a419f803323ee404405e8d671ab6332c0aa8211027a08746b6414d9fc20744603413981ce03d409c80bd029a0fe46b242119062213c665414d81ea02f407380ed027212547f0849506ae3f440a688311be61e8c6b3849b0a0a068c0f3d259156105368388d64827302f468240f582720cfc07a8139066a079c07a80e7191e32446578ca7005e12642c6814c83cf305407ac139067e03b409c81e701ea126c8088259042243ac6b38ccb13da08ea12cc49b1a8a33140d1823b9eee054c8444211a022431c01785ef236e02020f3c139067e03b409c80f503ce0e3c09c41e7a022079c612815518a5079e8088c2518be314c0cd884f0fc60c6c623814b18c903d609c833f03ce03b409c901101ce330444080f5042234a207ac0e701da04e480881e701ea3304681821182f2394207ac1e701da04e480880e71982073401780810f6e3cac42788331a1603d40a58d2a83cf039c6184139827232b409c80ed110232c4108823b03ce04e46488c9b005e412c7958833027a3d5c65a423b82723052108c13901ce) (ReplayFast.packedGroup 6 0x36dc8928db0812328144ee83b113dd021e5708a6b15be0f343b58ae680bf017c0438ab507522b6a043c3b707622a9a02fca8115220eb4544402b85d200aa01ec415154601a2015c66b080e0c22009cf47000d003e6e7834e800f025c003800f1b29001e00380130a4a021c00380130056402424a8fe1029e001c1508012805745a40764013800e12547f08087002617e43328e3d00560b64895865b0296282c0bf85df03b614547b184cf025626d2015c0070026474c0484013801e021c5fb800f1a82001c01e82d9001e021c07a805f01fa04040eb801300560a941be8cab1ec21eb43eb8cdf1dd63682080c0fd00a6001c01e912b05b2003c04380f500be0a4424a8fe11e2a0bd4741801304260a8c8e181391d760f3c1e0856d0aca17ac3598a471b5103f60038ebd007b003c6a0800701ea474c086803d010e12547f082c5058e035c0098fcd03da07ec0a8835d02ed00f6007810d000e12547f085191b4603d407e817b010e017c7e68013201e0b740158cab007a12847b087c31bfd03f604380d681eb003c6a080070156125400780f5020203041ab80fd19be11e468940f5800e45a424a82d10cba0d8c32d8fe1028606c4003916901ea050c00780ab010e05ec07e803d0056086411b40fd9956003e043815b012e2fd404b815b001e001c07e8d610c763964116833f018239b4168820723ca0f140e3815d02f240ea083c7d519b903f60ad8097000e003c07e808717ca34cc06080ab1cda081c6498479198d03f60ad800f010e025c07e8beb012e003c0ad80fd067e00ac08381871aea099c1918d73199a376c64e4187812e056c003800f067e041c01580fd0a26060c6ba82671ae632741d18f61040e1ebc7e18835100635b20aec7d51911056e003800f0a4a001c31d8e59001e03b40838087092a3f84804814f858a0b1c00980d703123f32083c0070542003a076c4951fc20cfc168865d216e4794793803b8bfa4832007c097007634fc01d808717c6056c01d8007020e34c424a8fe10a0a0b6431d8e590182197408081e70e0a0d5c00791c3029e03b464a8d0108f233220adc007007602ac6984107812e00ec083808717ca001c7b88c93007a34cc31d8e59028635348fe8568820f00ec00381070c7639640a18d30820f001c31d8e59020e02460ad8090820f001c01d8d31092a3f8428280ab05a203d432d865d029e0744382817b1a8603b667f8ca5192100ee043809703aa2fd40ea80070c76396401d82d901da076c24a83572256021c04b8107052211c46cb821d040e02a40c38d6904ce1e9c6c089cd02ba322210ecd9b0f4e39d441a87af2375041e0ea80070c76396401d82d901da076c24a8357010e025c06080ab0cb6197420c82070e6a113423883970b9219a40838ce908f232da083c59905fa2b3c083421b8e6a1a6a0f3c495053e0b6432e8735089a17f47ef842483ab18ec72c803b01da001c16c81d503b7125414f8515216e0b220eac007092a03b414f835d00760b6431d8e59010e197439a841b0bfa19942b5847708b9041e68c8cb1207e3392076c087000e00ec0808be9012e03b46cb80ed000e025c6b080c10156081c6cc8ca903463f4a076c007007604046b28007007644ac24a8fe10296040408380a91ace326c0768d68820f001c01d912b092a3f840a580870b7e041a0a5c5f92419041e89590f1020212547f08291020e052c75e81d082970b6452084950cbe299c10f8a4307c20f2485a4101a2560d6201dc0070c7639640a58143007604020a1c495053e0d7416890b70285052e01d814b0201018e03190368297025c01d814b1b2d071e65c903d19d5052e003849505a219743828097007604346c28569064605bc2cc8d99141a3e32048c4951fc217e40a5866500323c7c846403b812200ec0438be882b712547f0851b0a3a42dc13140918076001c24a8fe10c7639640438091021a056c1ae82c507be035c0098fcd03f607b40bbd12302870c440a1415b8122001c24a8fe102b6052c00c852282b702440038151892a3f840e8841c829717e433284630dfa49520a1c65b1c6e43ca086cf71000d02460038495021a024435c8e068123052c00384951fc242dc31d8e590a36043401d8091029e14640438f930b9238f433280e902a2194c3c281751cf6003c06b8425065e37741028143012a356a0a8c4951c0d052e01d8007012202a40a58d5b02de34120a5cd1502ce3622086c41d000d024685b8007092a3f8428d851d0a3218ec72c8087021a196c8798e450d721c147c98c03012104361628006820f099c6b440f5892a003201dc03b000d024685b863b1cb2146c7c98e450b9219a416e8091093600f46ff87c50f8e20fc3d78e0d1b660a6c6d64091995a32bc41b829a807718ec72c90b7092a0b447f090f306c6196c35c873f062200ec89e81b080771254168865b0c76396485b8fe121e61ae41288f92800f001c01d8d40800f00ec0838007007644f46b140519f263f82003c03b1ac603d4003803b1ac5001e01d8c5b0076021c5fb803b1b4a099c00382a90556361c0288cab1b420c3489f8cde80a303ec17580b50c0217f46fd866b033204340288090821b104c04390cf0cb217ac3428755061a45940e3833d0525001e01d8da5000e00bc04187bb0f5e099c0178f611955001e01d800705d637ec0cc826700a3)) (q (ReplayFast.packedGroup 6 0x5fc7a9801d099a0a2402b8075027237c41a881b300aa038414c41398ea606dc04c869b09be45e204cc723070a06c200ec00700a2087c024803505aa43dc026817f013200742119107028e013401a8227021e0a8200ec00700a2012427a85b9003901d619287350d8900760038f5300a2087c026817f0092026403a803505aa43dc0be801d064a089c7c98395070606b40a4401d82fa00d416a90f7048e0fbc1f2801d0e6a0e0c09c81a9220d01d607e8099000e087c01a804d028e089c011905b08be01d42668746828f001c10f80350092058207ec21f000e00d4028804909ea028e43481608133001c10f803500a23a2c024c21f00920264003804d02fe2ba414a40998146001c10f804900a20b5477280fd013209f4140814595ea110a080c101195e345c0cd8ce2820305e4647819d190d03f60288049043e026400382290202001c16a80fc8133001c02882d5043e01240518ee51bbe0262091c5bf02521d1a072c0e110f502660038f530bca00d412e832905aa3b942df804d01ca08ac04c810f099a0e643a340a3843e012402880a3000e4754026817f05290406391814e8147014402480a3000e0b54136865c8147001c02882d500923b942dc80a281fb08d411483e71fc21c040a740e585aa3b22051c0510092001c16a8ee5043e164c2f280a30dca00d405780c71ea609746b681011fc21d1428282588147377c02b4049800e179410f804d02fe00d402884850ca23a2407280490246413c2e0874d1602028c374826315ea0c7c138820d046d028e072821f0092001c02884850ca200d40268e89024617043a682d5067a0ce4190842b04c60de413880fd0146070a091c5e505aa3d4c10b8ddf00ae080c091823503f60fba091c04d02fe00d40fd820103e60fbc1f5807701fa0e1c712815d0ace03840a2405785020c84214812306f5012610f80e50ca2001c2f28051028e0a6c374804915ea004c73f84428093001c01a804d1d121254242817f05aa01a424a8485000e035402487511836137c02b81bf0ae501a6026817f000e09f4184806922da1394897830a828f00d40268e89090a05fc10b826904fe377c3a88c1b09be015c2b98df1049e06cc883835108520dea072c05103ae039411785ba81cb001c2f282b1043e1ba40eb8af5006a01347448651090a05fc15580e508861e540bd8749054503960038051043e0ac40eb842f0b2602c415585e50dd200d40268e89092a12140bf8f53099a0ae420283990252007408280e5028e307c50442b9800e087c15884cd03ae09f42f286e9006a013403b82ff229619a2155c0070bca0ac4028821f0dd2075c32880c70862164c21882aa8563075c028842706e610ac21485930b7e1944155cd6d054b13349008b271655075e003821f006a01347448651090a17940bf829b0dd2075c2dc879702f61d243a782a3899a00741058c1b1fc60d420ebc0070bca0a6c37486510f3e164c0eb80131ad90a86039845e853701440038329043d0a6685b86590e6a48b214acfe1052714542f4428d86de06e20e1d0d103850a2643489bf0481093e190822b047a093a13fcea9090a15c426f8e1c84db0f0c5b4400f94c2003a130c3c116d109666b189ed04c2359a11cc8691c5e3b2210fc00700a2004c7c8800701ae478c06941ed83da087c50e877b13ed087e3be82b083db2844507877913e9067e3bc861315a905ee3a4874f18362a1401180e1097e05120bbcc431505056e510858d221103960c883c12285014600380e505ae12547f08fcf00a205ec12c8f0e80a3001c0ad85e501ca3f3c24a8f5322d242dc028819282b7039424a8b23000d003e0078da8829f01340bf80351eba008c13f8fe081cb084c10f80e5029d02661c380991fc10396003804d0bca0cac19e823904560e1c072804d02fe001c18c819e81cb039434883fc81c7038c0cf874902ed053e1098007006a053c03782bf1d91053e109826d009a001c01a821f0bca3d4c0a7819503da07ec12e8f5d090a19547648073069a117c1388ed10dfd053e003804d02fe053c8e38289050201cc1a6884d08be09c425f815b0dfe416c60d8519071a0522144c007050f00d47644271809a05fc01a807708be08a4087910684db001c0098f9101a9098e3cf82990f2d0976026817f1eba014212cc70121c109460fc80d881db03b46d44151a4ca0dbc0a8415b82b626f211bd0b7209e16ec1cf874d01f9087e11b821f000e084c01a8281247a058211dc98513e627e211bc213045b001c111c03505e1087e003821d857e196210cc15b05ed028e2dd904f0e9a028c07e4213800e079e00981db9f22034a0ebcb3303ae2cdc3bc8ada83af1dcc3b8876b15b1075650289e513dd071e7c8800680bf061c02f41b18a2e1c0a0c3ca1323e62cdc3ae8ad882ff1b54876405f80be36420bbc2231f0a1e5a0b1c79f0e923e120b0c20d057e091a0afcb0d02be336c0b08d928297052c6c341518cfa054414a415d82b61d4c07e415b8826103c33541519bce1ea20a7c2bf000d052e8b0816318d901a617480690a8637ea0a1c30905d6034209ccf93028d043650089ef0ef2280a080d1ed166a2cc43b18ad681d703ac08086191429040650e8615142d03f633284590af103d64c189c509fe272a034c007059600ac13e80d0807b00f403483ed15560e7455d40ed98ca) (ReplayFast.packedGroup 6 0x1e4c02a8047808e007423a804b0dd6001c04b8d9b00ee42ba023c49500f2036403c8047000e003c00e84190ea21b4460d804b00ee1d4c24284750dd6025c027833b013e35d2027c1b5009e080c8ba82ec80f3011c00e800f009610643a986d1092212543758097016a0bac07d85c11c2e0cec02781bd0322367c60f89fc80ef054416582fb04e63eb432c404b801e0074003804b00eb1d3420c821c8097001c10e801d08da001c7c8804a80ab001c007801d012e0a7c5cb82928097001c2f285dd00aa003c00e90b70832007c3a88c1b00ae01440254057892a131a025c04b01aa001c00e809705960c241738ddf00bd012e003800f216e007420c87511836007c02a8057050209d48838b4b009637c427080e10221015e04b801d00aa001c00790b70526015c32a829e80af42dc20c875118360a4c00f828710d2015c034c33b00bf027c6cd4057806a012c8588387040207bc25f857280ab001c7c88007008e104432c82cb01a5011e00385e50bba003c0238655098d011e32e8495007b01e40034011868e101c2018278801f001c15f800f003a001c32c90b7003e004401e804708321d2460d80510bca38c41434047800e003c32c90b7003a007c20c874918360044028805508da011a02ac03d000e003c32c90b7003a007c20c87491836004402880971b360a1c35b879f08da00d404f8201067642c201ec007001e196485b801d003e10643a48c1b002200f4028c035050208a41229106808f001c00880350026003c32c865d092a479406a804700ee098c00385e5088900f60038011006a003c85b8659003a10643a48c1b003e3b2411583210096008c070835105de26ea015c1db000d004600980070cba12540ed400f800e0afc67b802b00260074003809700223f3c05d8d9f001e0984220400f802200ac00380bb001e104416b8057003a00f42368b0715961dbc582403d806a08e2008c0071f22001c0d38097000e0074009802b002203546cf8035007a080c178807302c221a402f403d8056001c01a8011007a16e42c98186807b028c0034011800e069c0084019806a42c403b83671e05004600e846d003a001c00980971bbe00640e3801080330b541188d9f1b36021c437809e8023004c06a8007003a377c04b8011046a00641018593007a367a00cc0191b0a35b41da805103f6075200cc3ef03f601446cf4011812e0074003801301aa2e5c0158ddf0bca177401a801900aa07e40f8820303fe0d9c0fb80112162450c21183a51ada052c589858b0079015600e8ddf012e367c2dc8050803300d411f801900ee07fc0fa83ef00a900ae0158013003a11c41098491003a001c04b8e6f1f9e0b5c72b829f059a14dc36786d100a22ec202fc593007901562dc859300bd00ae0098007005610440ed402b800e0154015405797ba16fa028c13f007a47cc638403d96122c1c3ac8b048057025c00e80130056007c20c875501d21a4432a803d08e2036412882031ece03b44f582a50b0e36fa01ec01d003e10643aa8691081a43cc04b8013000e00ac2f2847101a6036401e822b047a015c6c28ac100a201a473881fb134501a60d5809102961e9c0af405787d63d9c0fa81fb09ce1d1a01ec3e7007a361202ac49505ae1972015c01d1c5a00ac32a80f88057001c2f291b310d2007404b8419081a00ac1f38d8480a3043c276402b90d246cc01e401d800e007401591db0bf2199437b8e3d216e17847a9805106161d3412486331f521ac440492450d3501462fc8e3d0cca42dc2f08e9d1ea641a40b992130f0a449c0b182830492138c1c0402b803a001c15f8ab8803b001c01580351eba0072026c5851acd0076015804d02fe001c00e84911ea63c9c7f080498a22143c60d8792805700ac00380130092022406c4049800e007402b8055000e4044028804880af004c015801d000e39bc06c402b800e00ac02ac2bf1fee0072028c34b00a100ae00382bf000e179400e8f5300560d2c1a08210805700ac00385e5003a40447a980510c2e3fd400e40518d1a3c5c5b440498bca3d4c108402b800e00748ec85e51ea611dc59c8370803b001c028821f006a01340bf804909ea00740158055051a015c13e814480af0b541208fa71c660ef426690db03623fa457c4055800e13d42e0803505aa43dc026817f1ea601543a9809900ae1a6c26f8dca80af0b54192873507ce102c3e84055800e13d42e08055050200d416a90f714ea01340bf8f5306a2196439a872301ca1a6a02ac007006a0b5487b8a75009a05fc0dc8fa700ae01a4026817f01aa07040df835100aa13946f0406985aa43dc24a820f1f9d015e003803521ee02f4603806880570144024801d043e015c015800705aa01cc037804d000e196c10c84951fb900ae003805100ae012419c834901fa13d400e821f00561334091402b800e0b5401a802b06720d240268075025201da03ac349009a116427484bd1fc212547d080d480af001c0288049043e00d416a90f7009a05fc7a98057220e43fc32c87350e461a6c0708c070841015e003805105aa087c0248a75009a05fc01a90f703720d4402b81051bc1015e003821f0092014401a82d521ee133453a804d02fe06e41a880fd09ea00742df87470092001c02882d5043e00d487b8f5309c60a6200ec007043e00d402882d5009243dc53a84f5009a)))) (q (q (q (ReplayFast.packedGroup 6 0x1540278d67012e358c24c8d05014e2fa484a8833107620fc3f48acd1516356c04ccebd1995025e6b380551ac6341464d81a30afe141c0ef40559ace013c6b18055009a02a4048cbe90932326c4ce84a68113276464d40558176013e623804f1ac6359c24c909b1a09013e623806500aa359c6b184991ada034c5f4804d004e39a4027900080cb01246b140559ace358c0328d6d188e0224218873100aa042c02480af03163a4425d8ef907de0aa464d804d00f235a2044c8451ac901966b38d6300ca022424c8c4717d2341454780270b1a39a2044cd5b0016311c6828d610ed23cac41984370ce601f2032c0891ac6311c5f48a8f00c902260578c47151e358c0058d611936013403c807d910235a203cc673005a3c6a03bc20702d6361203ac28508d101661a2834300b20da2034c00b18b101968498eaa80ab16d4398863e80a3072c7f3404f80a63ad48808e9b05ea3a0c74b87491f2e0e42018c0311c91012e032829e8093002c6b0404782760a7a01ec4910091008e15f865c800f071c003401d857e152a00cc50d004100566ef8288801f497c00740138bb24902008c4911e4d001e003800f212e001c0078b470079003e00380190c763964007872f0026013c0088b2d002a034a008c097003a013c23680190c76396400780230756004c38d872f000e194c0128011008e012c02a404f803218ec00e8e59001e008c3c280130e5e001c77b84190cca17340278035015e49dc21d404f803a006431d80971cb2003c011878508320eac0098471009e366a00ac0150459012e31d8e59172e012a023c6510ca601440694023800e18ec72c800f00321cbc0118047002b00d410682bf137646241798015216e441a011c0070046088c023405fa32227fa023c00700462cb40f34023802618ec04b801d1cb2003c00c872f0e5a001c3298651008e3f3c01181c900be2e1c03a80510176019c034834c80eb3f3c054866900d202841a640698bba038c0c9405180a23f3a02fc861004501460e980d6808f001c7c8801d004607240038235003218ec04b8e59001e194c009871b0e5e2e5c6c2886101a6012c3a7879d0cce102404a81fb01a9008e00e846d012e007431d8e59001e0064003872f1b36009432980470c7639640078019000e1cbc01286530d6e3b2200cc63b012e007472c800f000e008c1d58019092a3f3c1ed81f91cae02f47c5830708e20044034843e8033006419f80190922001c7c3863b003a3964007801900461ce40038653004a0044028843d06ce0dbc76440518c76025c00e8e59001e0064390802319b2001c01286530e720eac02f8075018e014203ac47100ab366c023c09f0676011a00cc1c70031013e0a890ae8033008c31d8e59001e001c00c805500ee00d40278075009e088a03bc0d300ab008c31d801d1cb2003c00382cb15ea015401a827d018e0bfc57886690b9a08fa02ac0190c76025c00e8e59001e008c1d5800708e2366c0278307215d013e2ee85e50ca2131a00cc63b1cb2003c003804f01a600d400c8055000e013c31d8e59001e008c0698019006a0f540b0407586de05841ea8af50879006604b8007003a18ec72c800f0046013c0698011172e00641b7804b0e4610f200cc63b012e007472c800f004600440278b970ca6001c069846d1bfa0062027c0230c76396400780070596013c13e80c700a2090457a8af080a3001c13e80350596008c31d801d1cb2003c008906915e208fc2e682ff0ccd013e00382cb004618ec04b801d1cb2003c2388d9b009e014457a82fb229d013e011863b003a3964007801120d2013c02fc1c905f6199a027c01d0c76025c72c800f0046001c0128d9b08e20b2c1d580d1013e10b4219804784163ee2011c04f0046125431d8e59001e0d7419f8007006e011c7e78fa502c1008e027833f000e3e4400382bf004500ae343868f0e7d008e023800700be00ac03a803502c218ec72c800f009e001c11386bd180e42dc00e80350c76396406a80671696008c08485730af2238c0ba4075800e011c111802b8056017e0238097003a001c165805f04fa3cd412085cd10d2218c6cd405f809e42dc00382cb0c76396402f80b505d603ec0a18255075e09ec135405f803a025c6cf801d000e011c1658471012e366c028863b1cb2003c715883d1c861a1c34a84d3009e42dc1708883180e017c06881fb02ee043202fc27b01a206cc2b98a5f00be01d457789a7163101d63be877715a1017e581819f160901461208869215d013e003804f008e2cb2027c047000e013c2488f8b012e00746b0404f800e3e44028863b1cb2003c023800701a600d4027805596d22a340b0404f8c7639640078055000e013c11388e280ab001c02880d3006a011c0b04051803a013c003827d08e2011c31d80971cb2003c7158d9b0b72164c5818b050c262bfa027c0071f22001c0238b2d009e088c069404f808e18ec00e8e59001e001c1658f8b061209047d38c6f092a0ba44349069009e19940a1803500f9011e31d8e59001e001c2ee85e50ca2131c023404f803a025c18480c705ce11c402f404b80a2306a023c01d0c7639640078651053e056420c400f803a001c0078075000e011c3c98055008f001c10e8007008e012c007801d0832195436887530ea2306c028828700a200d4115839b08da0062023c007008e) (ReplayFast.packedGroup 6 0x30941be850b01f1043615a918c81db217c6308673003602c407685b5165d042e030810b020e006c0278d671ac20fdc224410b8036311c6308c5918be02c433983f7182902be440801a813f027c00d4097812e006a030c061015e006c6b28c470892128c00d80651a0a164472e88c7199620cc266883f0212356c0c0920102d204644fd80711311026664d8e5d013100c608c8030815f041c057410989924682083c0bd003502be005801b18b22204034806118623d1c00d885f025e13348ff811915da01c44d84069818e006a030c50d00c2311c00d80bd1e8e03cc00d80b1186201a460a88811d2a3184082883b0fd23d5c076830d015e3092081c00b1b0903ce00d84a3018e0192076c0ed187a305442f8c5318ca0ab424d870b01e503fe3398ca281fb066c81540f38c9e129206bc4c9063a046406b40ed8ce619d464040e9841a3b2407f8b0e81c3444414f40d99cde124c14f820d057a4024163400d83060032048c491053e143c26886870d7e3e3a029c4991acd006e0298be90122036479780530036024406c8d31001635846b384a3000e35ac02784ad106a1ebc0548d05023a46e4074401b80a6006c6b2828f01b1024602980d900363594147809081b3014c25180071ad6311c024801b1aca038464d80ed1a62399c7558f2b106644dc0818d6d1ace3adc8908199037a34140fe80d881db014c02480e11936128c0038d6b188e11ec074d1eb1ad1038625180071ad6038402786751ada3a343398d6881c303f462340919ace0134048405380a6006c5fc80e1094603a45fe800717fe19cc0608be1051e2fec21b88330fae124c07284ca81d3014c005913d17e9038602980e100162fd2070c053177e44f45fe84a3000e2ffc23d8f4717c502be0cd81d880a7006c02980e1015e124c006836103060624103800b020e3662070c4a3000e014c00d80ab01c232cc6d7849b227a36e401480c11a36045c6458c9f22f61ebc0cc8db5106a3adc09e8dbc81c3006c02980e109260adc17280e5231a0b0416f40e1815603a465640a1855a0cca029c0a100a6038417580b501d90386050805305d6128c00380b501e6346c070816b02a6363c1868ce681e7014c05080b5227a03cc2cf913d016a0b8c07941058ce612ba07dc11d134903ce68c847b04ad03b6103816501c3167c01380ed1e95036608e810c8143014c00580270946001c05080e101b2042465440e199662f0c68d40d98142006c02980f3227a04140708673246e042c12b40a18036014c079800b0946001c8b480d91952367423780fb1e8e028207dc49b0946001c0058d9d172a2e440138605021e36640818585106220d407d8e68821f128c0038d9d0b52047c6cf867510b9036602984a3000e0364659913d020b3d1c05140d98036014c07984a3000e036489e810f020a36d2087c4a3000e36e47a38f571a9236f45578d8081b344f40878121055e128c0038f472332351406c830d10622d34662410f8b523d1c7ab849b021e0abc8cc8d4b085a19d464c410f804e1f04734859d1b7503ce00584a3000e32b46d78d9701d344f47a38dad246e350a070c0f30936009c83082af0f6e44d476d8e691be619d42c28f3d1a5a410c694405381c202d41758c31001631646fd80530946001c6318e950222318423b867308c212bc2f888390f4a03a408741118332002c62c85f90cce118c3a284d70ade317c24c855f1eed043e7a38c3c81c330547a3800b18b2128c0038c6301c230f2086cf5f1e95042e8b190a882132f0c10341058b0a046c54340fd804e3a12044c2b52109006e00d808917d103ee15788748113006c04480fb0152275c68240fb80363f6c623408980360222027c4a30cea013a07cc1a5026903ce7a38d4681db1eec3d787bd1d8204747888ee103c903a6133861a81cf14b47f88fd881cb0adc8c6800d02820a7a06bc169049a467a00dc0d70156006c06084a3000e2ffc5e7849b17c2002c5fa8f4717c603945f882ad0a0219cc89e8bfc81cb39741ee401b81ae030406b80ab01d2035c05580e5003648dc0738207227a3462073c0d701560394907801b8c76323c0798caf01f232c4076801b01ce04046438833000a055c3eb8e1e81f3002c89e8ca881e7323c0058ca901e6321c07c913d196103e631d801b106620fc7ab91a7196903ce0058ca9227a03b62cc863b042a32c426d801b1066090c1868ca681d3128c00389d91965039606b80ab13b2038e7a38c9081c348dc89e8c6081b335246a386f51921006e00d88c71965035e29080d7039e30a47ed87b5177d035e7ed8bbf186202d44ec8c1481ab0c740b880ee81a721ac5a140af8016365a032c007017635ac6b180af00ca025e00588811ac1019603286750266311c90c8a8f1586025a057cd6300ca311c6989001005e454409940a3996211ec64840a18016366c23d8d3e813f002c4408c5880cb02ec0038d6b1ac601946238d6d009202bc39588811936025e24d802d039a02047958833144e35a2032c007009d015680f8084809f35ac6b3804f00aa025c6b68d631a0a161424c80651aca027c02980a717d20474253883110761e8c3f49009199606742ad91191dfa07a426b874502aa10544f884631ab611dc31287310f2d027e04b8d651ace013c02a8d631a0a161404880331936068c7bb883b0fd2418c0b380f2812f)) (q (ReplayFast.packedGroup 6 0x317c4158c588083024c080805519b900be4c78a2903ba272200dc14d1d3d003605f809300a600bc030400589160ecc1dd80988007000c020800c8007000c00d800517d2359c5648ffa800b003403d8004806b2fa40508d668037003405f800300f9003600d8003800602f401a80050006124c006809e80830a3c0024035818a000e01a80030196002a01ac0030016000c0028031177e11e46124005800a3594002807d006a02fc0028be9023a011201ac0050037000c6234005800a006c06580608037001400d80cb00d1006e00280bd003500be0d185bb0b2a133408c84c9135e014451d401b800a032c7a380030b2a006c06b808902322d8c1868082800b000c002802f17f23174247847901ca3382017c005018a00140018bbf023a165409384cd23fe00ba002c07900c204742ca8005024e133426489af1eae1702010cf4700650016030807500a5000e0028d6b0006032c00281bb17fd00160018093000a008401a815301960104245804f20022a3c61083611465013e2458153010a1edc42783611acd01060018021006a032c0cd80f71ac900d60108003000a032c6654021800a00d4020802117d101067a38003000a00d40a98041091600845f190610f6e213c1b08bfa8083066c01080f717f100d66658bd9012e2b72016d22117b500860a980271e260202002c0030062000c002802101963592010c16d0b2a1484001802d20961ef40a68ec1108600849008d67023214c480681eb0e0a35b420a874d0b561e6a010c003019600160018005037601045fc85190041001601681270a42133408c904b0f7a3b043dd87cf02da165403f80050992428477782af132a262428280da8063122c293400380d203bc001400582da165408c8e7709920fec3de8ec1108607ac0f28109201a14c41aa86a90342206a001c0330232059473b87bb0f7a1f3c760871700a6000c01a819b01ba03f407b81e3014e15ec2d08061082a022402787311e15000e0b28e770f761f3c3df87f100660abc08c807d005a03440028061000604bc02685d5006202240c2898d00de01c402f400380b618144408063093e000a002c1651cee1ef4760871700a6146442187bb0f9e0012077cf4700f90346049807f01a1036e06d85210b2a065c0f283cb210102be91a8f2d2465025e08e80ae80ef11ac8324075899205a408c87c9000204643f240458b2a049c90084cd005f00bc4d7404197f6059473b81a30f7a3b04669402f896a2682004c11d0b2a3bca002c5950232042477781e50112036c53f4003a0c21edc6f980410f7a3b043dd87cf104a1efc3f882af005e01d403b80451bea37dc01a80970112001418e811901de000c0048ffd0442092c843410b930e12d44c5406580ca01e2083cbe9105a3582082c5b3091612da081c48d057e471c8c784b9002503668e680d88147028c93e40ff8146197207cc0a31fc103ce91d800681db419400340e981460d5a009c01324750366246917f06ba12e472240d59aca02ee3dc8be8815f0abc4d440a7805e0352051c48d000d02860b38ffa813f00d423c8078813b068c0cd8c2a813316943ed40979baa02748d84005800a455a044c0051b0d020e0028c2680fb00146b14079800a2fda03bc005173101d60028b9a80d300146d34063800a3652030c0051b41014e0028da2809f00146d4404d800a3692024c0051a25010e0028caa806b001466f4033800a350200dc005187d002e62d80058946001c00d80050066346c02d84eb218a00140198d1b001631ec6314033800a01a46b5400b8036001405e8d6a800b006c0058033000a220400d80b109460194682859f01fe35a2002c01b0016010c00280331936012464791c9006a32c2024c01b000a0d7a005c00500160122021c005003613bc019804300164184795883300920134058859f020a01f2026c01b1102028a024c2a70035010e00280f3003634140588c8e800b006c0198005094601949148d04806b00d403a80c704fa0acc07440059e8e006c0218005006634c4440847b1ad1010e00280af00660124021849b009a00bc8308f2b1066289c1e98db2809b35146a3858500f10126002801b1102010c019849b005a45440418f2b1066289c229404380660abc034922919fd00160248f470016358402680330036002c24d8d3f1b322e445ca802f20c21edc3de8df31d82031c10381a30b1a01047eb809b000a010c54d8cdd061a040c03b90fb03ca0fd41ad8f40809b00cc03482070016126c69f90611e5620cc1048f571b3d00ce026809700650136083809f0067018400d84a30216018c019810700ca056c0278d671a0a014c6b284ab106620fc5668d5b0946006c0328d05014e0262019c107009a0364029804f095620cc3f687cd1ad2006c05d8d05006634c42ea841f1ce600c46ad4063803601846238c6118be02c43398c15095a20c46f9808918ba028403180691862068c1378ab104ee3092031cc5d0a8247fc03140a18112018462f8c610ce61614251812f10be02842dd8b2e81430c0400d4089988e3d1c0308c5f18c219cc25688311be6006c0588c15025e217c0448c3103462ac416e80a1056a319c0e28a3c8143006c0588c151862068c61e8c610ce612b44198e611062161462980a108fe04da044cc610b0a19cc25688311be620cc3eb801b016230540768089021a) (ReplayFast.packedGroup 6 0x139c00f83bf0a720994076401f800e02fc07f8c23011601d200dc003000e1234006829f000200ac266801b03260b6489580f3017e03fc2de800f241a007c093803c803700ac2668093000207140018007091a003414f8fcf017e03140e88127052203cc61182d906c6147c71f8b41005e1e347b5801a8057000c003848d001a0a7c015802d8a7a023407f402b8006003400083f0804b15ac3a3401b8262260c02889c0801b024c001800d0002064460f801b004a00ac01680cf000600ac003801b216e0362016c007091a11ac01680550cae38043588337051618d42fb84c680ab001c24685d90bbe1b9c023c337098d00b600380cb091a11ac50390b7053e0d7425c83970ac219942fb802d008203cc31b876500d6019c142837504760da410d83b8808342dc71b91d51c8900b600380cb091a281c85b86571c8a0d1419b834100aa04a421e83b9047500ae04980030002006c012800d099a001c246800f0056049c01680ed0e8e11cc22c845b0cca0384334402d8056011c00180930002006c012800d0322001c24680cf00820d8c1cb80f30cd6199435c8e3705fe17248aa84c68057011c00180930002006c012800f001a307c0c8802d01e600ac076876500e607b40758cfb078e374a015c003001a000400d8093004a003c01680f3008e001c246829f072e158458086651652180c161802a808f000c049800100360094007800d000e123407f8657005a049c06784cd008203b43a382f908e611643344041800e123417c83970cd500b62668007091a00b40768eff00e210643a3856b053d00b614f83970ac22ca420c4025800e0a5c55285ab0e9a199401280770c4a14fc0674025800e2a942d5874d00461cbc3938665091a0a5c85b802d019e11cc17e82f90bfa116407985eb1cfa009434b8292805b1d342d58eff01962b8c02786950f3a1ba419e8e5b2359008e0038665091a195c3cd87950c420dcc1b5401b801a13340018007091a0004049801b0b7a03b4011802d00ee033c03080f3059e011a016c003001a16f407680930002071460f8191000e1234007802d1dfe01c4039801f005f03d40758872805b024c00081c5183e0644093802d01e9008e001800d003616f40768007091a195c011807700c1006e0498081019e000c01780f30102049c00d8041012600040e2800d099a307c0c8830505f219ac3c1875b026203d2017c081024e006c01780930002071400684cd183e0644001806101da1e3401a40818006006c38d802f0082024c00081c5001a133460f8191000e1234503846b01961e343c887830cd621246ad80810c6e0a141ba8034810317843298fbf0129006e0018007091a024c00d9181019d01860938001001a307c0c88045812600040e284cd0c5200d608080f48037000c003802f01fe0aa400688810196006c6b2402f8082000400684cd0006001c2468023005e0a7c38d800714da147c25e8b2915c61e0c3ad8060805f024c00081c5183e0644093802d01ea260c4e2878d1ed613f4017402d8336068c04e802d19e1008e0018007091a195c01180348083028c001401b8002011400d8040806b00040068003000e12340e8829e803f106400f9068801b000c19f800d0126033c00180070002003414e818f00a600d40378093091a3e6c01c808100b31ccc85b829f00b242cc9064081801a000c01a8007091a3e6c01c8001053a063c029806f012601ee32b8075800e42dc246829f00b2270a037c4651f8900d60068093019e000c000800d053a063c029803508e603b41df8007091a08cc12f8656806b000c000800d053a063c029800f024e00d402fc007091a0a7c1df920d0a7200f68a580ec806b000c003848d23010036001833f001a14840018007216e12340008093038a017c0c7803d00a611041dc829f0a22483401a8a07077e14cc32b838b0c3e0c541a28337068208940948755144a03d45168a2b010e0e9c1bf40358a1e139c2888007091a003c01a86570a6a14e4030c1af01d900d601a841880a7001c2468f830e5a16c4029403d831e001c85b848d1652119c6348eff0d3242b42fe844107720a7c1df80911f1e143c01e8fbf1bba1b1a02fc29d000501561898315066e0d0441083e880a7153c069854c806b1d5490683471c2d003602980028003000402f8003000e123414f851301d2003406280348003000c0748007091a0a7c282805f00aa1654850800318be05bc7fd800100de2efa000c1a30b2a11f40a6806120961f8c0008fef0f9501be00380cb188d015600180e9000e123414f851300aa017a030c4a11be61e8c92c809a80ab0e4c06f80551b563fec5fc405f8006001c030805f00de165403a80c51ab501d60938007091a0a7c289851b01d20b64062912b01fe480408c85bd24da26ba037c007091a0a7c28980c51ac9017e030800301d201ec02f80751b15017e0018007091a0a7c28980e9024e000c003848d099a01bc02f407b80c2000c003848d053e144c074807b1b16037c7fd8bf280f7000c003848d053e144c07481270006001c24684cd1aca01be24e82cf0b7a483407990650c4211cc007914a80c3000c003848d053e144c074800300aa014c02fc0751acd01560018d6500a7032c003405182260784017404f8882227c58d874d0b562a842bb8575097a34bc332404182da01040928d98808b))) (q (q (ReplayFast.packedGroup 6 0x132400489b30ece00141cb89b880270054093801d001e133401b800b823a292a000c00f0022004c005800d000200cc01140019e9e0abc000801a8017004c2be8507001e002c0178007213a008a007c01b001e0034066802480430084006400f801e008c019800c801f00e4009800d02ca003c018802c807300640064037804a005601b8015003500de066800d002b02dc0548014801f0674007401d80f2007405c8be8800f001c019c0c5003500860618024800b00dc01c80130066123c011848b0022123401784b3004200d4012859502da121400e904d000a00243de8199082a210c2b9900d0a6204b48a3801e8073123c2458011108a008a019c033006f033400d4033806600d6065801a8067122c00880250b2a12c425980fb00390086245800b89920042001c003001601f4055800c802b002c001c07d000600d403c80211d561eec3d787bf0fe200340138f47016a012401c8015227a00da00ac033009a0054133805c8073003401a8079016a0474024402180060abc01040379e62018a01ac00d016201f2000c00101c500be0008cb2805b0004643402b8002320a012c001191d008e0008c14803f000465a401d80022f3a00dc0011935004e0008cae80230004656400f9bde4012006c0010085001682687bd1d8216546fc4003800e01a2000c0130002000c06180068007004c003848d000200442d684b70192000c00286250c523d2432b8e010d620cdc7e484c6800b001c24684b7001e11cc3a680230cca1c9c2fe80470dd1000e0098007000200442d6848d096e03a4006800503ea0cfc26681950006188400f4005812600040098011001a007400385ad190a123425b80cd00362bd40f881ff000a13343a380250bf62ebc079865707b210f471f8ed6804b004c003848d003f1994012829e800b001479f401b812600040098011001a0074074801b01e60cfc08a800100260044049800d003a001c2d680cd003d006e003848d019216b425b85df0bb21884332833f099a006c09584c6803b001c2d68c85091a032425b90b70e9a3d2401185f70e4e040c14f84c700722af200dc2051c2a1d1a006c01d099a00440008013000e12342d684b7019211cc006801b03ea00aa00dc01d099a00440008013000e12342d684b7019211cc006801b03fe00ae01280f88037007400880010026001c24685ad096e0324239801b01d20334541801f83da35b200ec011067e004a006c5ad0cca003422c84cd0e8e07bc70c401b800e00643a684cd000e123490585b70cca1e7422c81ff0e8d00460008013000e032406680110176311a008c0130022000400380cd1ac900460098007091a000404981050192006c00e80390022119402c8007091a01ea008c007019204142468473001e007c14f803b0021007e0078007020a032423985b3091a007c0fa829f241a14ec8a5401d8002004c003802b091a149c00e4011a16e0044095805e803f16cc24691590cae007c2a6402b8b6612348f087390316456432b801f8a1e437a00dc001031a004e00d80130186000200dc01300fa03040004015809a17540194013802600bc00d802b0175004e0158d65002a006400940158056005400d81071acd006e0168012802b00bc0098015003e00b406a4015802600040668d6b002600042d9848b24120334017801b240e000406485b317d2359c6b48d6d015e00d42c386d71a620aa400a8b308037006c009403582422fa2017c02b188d00b606480008057004c00fc0cd0001006e245804b0001004e03e8013001601a47a38033015e48d402687b7227a2bec031401380260194000401380f2031c000c0011a0a004c00d848d053e00045b78b731e8e45fc8c08e130b921ae401785f91f26131c00f401b8002004c01680010036024c61880cf0002006c5f0802b1a32346c7a3913d19fe34445ac92348057000468d8013005630c4016c0c51a0900ae000801b17c202bc12d401f9982000468b82531a21006e00d80011a09006e065801380020122006c66508b228d2001c007091a03cc1f186568003000c003848d001a0a7c85b80010036143425c84cd003e064c16c912b017e049c01591d3002500ae07f8007017e03cc246829f216e003c0128665005e031401b803f0525007e0018007091a003414f801b0a1a13340008093018a007c016802b000e123425c835d053e1434020841c8057001c062802d017e00aa016c007091a44ac55285ab0e9a3d2402786250f39007e00380bf024e3f3c246829f0a1a133400f800f005a0094332841d005f1ae42e485ea804b158c012402d800e02fc062802b9f9e049c24680ff18460b647df804f07721b1a00fc007018a02fc246912b154a16ac3a6804f08e61994011879d0bfa1c9c374833700ad006e0018007091a003414f80010036007c015819305b244ac07985bd241a1884076402b800e1234016829e803f00340018007003602fc093848d053e024c00f84cd005616f4906806f01da189403687468057024c001800d0036001c05f8127003e133400081c5091a0a7c895802f0056422c28f84bd006a260c4e384f3138900d60008093020100ae0498003001a006c00380bf024e007c895802f008a00ac076878724d100be0008b408057024c001800d0036001c05f8127003e133400081c50069007e003848d053e143c029920d00de) (ReplayFast.packedGroup 3 0x72005c015001634540058015198633040138fcb01e1002e03f8015001600240c8800f001a0072007c0b3000100360b68595002a016c08e81270215002e6b280b90001002600082f50002002401881bd002a02947838017015a46948d440098002023c0008007002a06f475c4007800202e40014005816e0006000800f0021000600080350019000600a800f003a049c00084cd00160092000c00f099a00740068001002a049c0028021022e16ac2bd80070052003c2648009003e00bc0b48989000e1c2407389b7005606043a04009800a03140064005802a049c00e80230026003400085ab001e133401b811d003e)) (q (ReplayFast.packedGroup 2 0x6400840078006000400a80050016003c00e904d0f7a210c29080090026001c8744009800614840044007800e480200ac007188d004e0038d668023001c6b2400d800e332a000c0ad0001002e0038d04801300040568001001600540048c1f032202cc093801d023613348ff898880170024000800b0166) (ReplayFast.packedGroup 1 0x90026001c00680dd00060004002800f002a002c00e80271535001e001800700620042004c003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27125 : (runProg 6 (evenMask 217) (s27125,get4 s27125 0) p27125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h10 h24 h34 h36 h38 h44 h72 h74 h85 h98 h103 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u72 Z821 72),(R (R Z5153 u36 36) u120 120),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 Z1580 91),(R (R Z6847 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u119 Z2639 119)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3874,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1029,Z5436,Z1029,Z1029⟩,⟨(R (R u37 Z1888 37) u38 38),Z7033,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z544 91),Z4444,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1238,(R Z5769 u36 36),Z1238,Z1238⟩,⟨(R u44 Z2242 44),Z7405,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z705,Z4732,Z705,Z705⟩,⟨Z1470,(R (R (R Z6454 u24 24) u34 34) u98 98),Z1470,Z1470⟩,⟨Z2438,(R Z7678 u24 24),Z2438,Z2438⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z904,Z5190,Z904,Z904⟩,⟨(R Z1632 u24 24),(R Z6920 u24 24),(R Z1632 u24 24),(R Z1632 u24 24)⟩,Z2676⟩,⟨⟨(R u72 Z332 72),Z4096,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5592,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 Z1973 37),(R Z7113 u24 24),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z596,Z4528,Z596,Z596⟩,⟨Z1344,(R Z5788 u36 36),Z1344,Z1344⟩,⟨Z2329,Z7463,Z2329,Z2329⟩,Z3192⟩,⟨⟨Z732,(R Z5012 u36 36),Z732,Z732⟩,⟨Z1507,(R (R Z6552 u34 34) u98 98),Z1507,Z1507⟩,⟨(R u44 Z2454 44),(R (R Z7742 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3745,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z931,Z5320,Z931,Z931⟩,⟨Z1656,Z6953,Z1656,Z1656⟩,Z2764⟩,⟨⟨(R u72 Z393 72),Z4188,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u85 Z1129 85),(R (R Z5668 u36 36) u120 120),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u121 Z2109 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2981 121)⟩,⟨⟨Z654,Z4596,Z654,Z654⟩,⟨(R u91 Z1383 91),(R Z5857 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2368,(R (R Z7523 u34 34) u98 98),Z2368,Z2368⟩,Z3208⟩,⟨⟨Z770,Z5062,Z770,Z770⟩,⟨Z1529,Z6722,Z1529,Z1529⟩,⟨(R Z2487 u108 108),Z7783,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3823,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z999,Z5387,Z999,Z999⟩,⟨(R Z1814 u103 103),(R (R Z6997 u34 34) u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2805 u120 120)⟩,⟨⟨(R u65 Z447 65),Z4308,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1176 85),(R Z5748 u120 120),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2209,(R (R Z7356 u34 34) u98 98),Z2209,Z2209⟩,Z3096⟩,⟨⟨Z680,Z4664,Z680,Z680⟩,⟨(R u27 Z1403 27),Z6146,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2409,(R (R (R Z7643 u24 24) u34 34) u98 98),Z2409,Z2409⟩,Z3270⟩,⟨⟨Z796,Z5115,Z796,Z796⟩,⟨Z1545,(R (R Z6783 u34 34) u98 98),Z1545,Z1545⟩,Z2580,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z852 u21 21),Z5158,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1590 91),Z6875,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2649⟩,⟨⟨(R u72 Z284 72),Z3884,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1034,Z5457,Z1034,Z1034⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),Z7059,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z554 91),Z4460,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1249 u120 120),(R Z5773 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2285 37),(R Z7428 u24 24),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3172⟩,⟨⟨Z712,Z4912,Z712,Z712⟩,⟨(R u85 Z1482 85),(R Z6469 u24 24),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u44 Z2442 44),(R (R Z7691 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3297⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3645,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z913,Z5261,Z913,Z913⟩,⟨Z1644,Z6926,Z1644,Z1644⟩,Z2687⟩,⟨⟨(R u72 Z381 72),Z4112,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1095,Z5602,Z1095,Z1095⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7128 u34 34) u98 98),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4544,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1355,Z5799,Z1355,Z1355⟩,⟨Z2348,Z7479,Z2348,Z2348⟩,Z3196⟩,⟨⟨Z751,(R Z5018 u36 36),Z751,Z751⟩,⟨Z1511,(R (R Z6560 u34 34) u98 98),Z1511,Z1511⟩,⟨Z2465,(R (R Z7747 u34 34) u98 98),Z2465,Z2465⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3754,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z935,Z5370,Z935,Z935⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6973 u24 24),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2776 u38 38)⟩,⟨⟨(R u72 Z397 72),(R Z4240 u120 120),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1133,(R Z5708 u36 36),Z1133,Z1133⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7314,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z668 u69 69),Z4612,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1388 91),(R Z5870 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,(R (R Z7528 u34 34) u98 98),Z2376,Z2376⟩,(R u119 Z3239 119)⟩,⟨⟨Z774,Z5066,Z774,Z774⟩,⟨Z1533,Z6727,Z1533,Z1533⟩,⟨(R u121 Z2516 121),Z7811,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3386⟩⟩,⟨⟨⟨Z175,Z3833,Z175,Z175⟩,⟨Z1009,Z5400,Z1009,Z1009⟩,⟨Z1854,Z7004,Z1854,Z1854⟩,(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120)⟩,⟨⟨(R u10 Z472 10),Z4328,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u119 Z1183 119),Z5752,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R Z2219 u108 108),Z7364,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u10 Z684 10),(R Z4680 u120 120),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1422 91),Z6258,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,(R (R (R Z7648 u24 24) u34 34) u98 98),Z2418,Z2418⟩,Z3274⟩,⟨⟨(R Z802 u8 8),Z5127,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1549,(R (R (R Z6819 u24 24) u34 34) u98 98),Z1549,Z1549⟩,(R Z2590 u98 98),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5175,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),Z6887,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2656⟩,⟨⟨(R Z298 u69 69),Z4060,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1038,Z5492,Z1038,Z1038⟩,⟨(R u101 Z1939 101),(R (R Z7085 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z560,Z4480,Z560,Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5778 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2310 101),(R (R Z7444 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3179⟩,⟨⟨(R Z719 u74 74),(R Z4942 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1496,(R (R Z6533 u34 34) u98 98),Z1496,Z1496⟩,⟨(R u44 Z2446 44),(R (R Z7696 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3306⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3689,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z922,(R Z5270 u36 36),Z922,Z922⟩,⟨Z1648,(R (R Z6936 u34 34) u98 98),Z1648,Z1648⟩,(R Z2694 u120 120)⟩,⟨⟨(R u72 Z385 72),Z4148,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1115,(R (R Z5613 u36 36) u120 120),Z1115,Z1115⟩,⟨(R u72 Z2050 72),(R (R Z7133 u34 34) u98 98),(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u121 Z2973 121)⟩,⟨⟨Z618,(R Z4560 u36 36),Z618,Z618⟩,⟨(R u27 Z1363 27),(R Z5847 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2355 u38 38),(R (R (R Z7502 u24 24) u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3200⟩,⟨⟨Z755,Z5023,Z755,Z755⟩,⟨Z1515,Z6600,Z1515,Z1515⟩,⟨Z2475,(R (R Z7758 u34 34) u98 98),Z2475,Z2475⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z954 27),(R Z5375 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1786 u36 36),(R Z6979 u24 24),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2796⟩,⟨⟨(R u72 Z401 72),Z4272,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1137,(R Z5714 u36 36),Z1137,Z1137⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z7338 u24 24),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z672 10),Z4628,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1393 91),(R (R Z6061 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2380,Z7552,Z2380,Z2380⟩,(R u119 Z3251 119)⟩,⟨⟨Z778,Z5083,Z778,Z778⟩,⟨Z1537,Z6743,Z1537,Z1537⟩,⟨Z2541,Z7837,Z2541,Z2541⟩,Z3417⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3859,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1015 u24 24),Z5405,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1867 u98 98),Z7012,(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2870⟩,⟨⟨(R u10 Z481 10),Z4352,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1188 85),(R Z5758 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2226 44),Z7383,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u10 Z688 10),Z4700,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1426 91),(R (R Z6311 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2429 u103 103),(R Z7654 u24 24),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3278⟩,⟨⟨(R u72 Z811 72),Z5139,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1553,(R (R Z6829 u34 34) u98 98),Z1553,Z1553⟩,Z2594,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,(R Z5183 u120 120),Z894,Z894⟩,⟨(R Z1628 u24 24),Z6896,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2665⟩,⟨⟨(R Z323 u8 8),Z4080,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1069 85),(R Z5544 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1960 37),(R Z7107 u24 24),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4512,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5783 u36 36) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),(R (R Z7449 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3184⟩,⟨⟨Z724,(R Z4981 u36 36),Z724,Z724⟩,⟨Z1503,(R (R Z6537 u34 34) u98 98),Z1503,Z1503⟩,⟨Z2450,(R (R Z7736 u34 34) u98 98),Z2450,Z2450⟩,Z3313⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3694,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z927,(R Z5276 u36 36),Z927,Z927⟩,⟨Z1652,Z6945,Z1652,Z1652⟩,(R u37 Z2706 37)⟩,⟨⟨(R u72 Z389 72),Z4168,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u85 Z1125 85),Z5641,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u57 Z2067 57),Z7140,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2977 121)⟩,⟨⟨Z640,(R Z4580 u36 36),Z640,Z640⟩,⟨(R u91 Z1379 91),Z5851,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,(R Z7507 u24 24),Z2361,Z2361⟩,Z3204⟩,⟨⟨Z761,Z5028,Z761,Z761⟩,⟨Z1519,Z6715,Z1519,Z1519⟩,⟨(R Z2482 u108 108),(R (R Z7763 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3373⟩⟩,⟨⟨⟨Z139,Z3792,Z139,Z139⟩,⟨(R u91 Z980 91),(R Z5379 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,(R (R Z6992 u34 34) u98 98),Z1799,Z1799⟩,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u72 Z405 72),Z4292,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1141,Z5735,Z1141,Z1141⟩,⟨(R u44 Z2175 44),Z7347,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u10 Z676 10),Z4644,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1399 27),Z6106,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,Z7565,Z2389,Z2389⟩,Z3265⟩,⟨⟨Z784,Z5090,Z784,Z784⟩,⟨Z1541,(R (R Z6769 u34 34) u98 98),Z1541,Z1541⟩,Z2568,Z3446⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3864,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1022,Z5415,Z1022,Z1022⟩,⟨(R u37 Z1879 37),Z7026,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2881 u24 24) u55 55)⟩,⟨⟨(R u27 Z518 27),Z4424,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1230 72),(R Z5762 u36 36),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2233 44),Z7392,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z695,(R Z4716 u120 120),Z695,Z695⟩,⟨(R u91 Z1430 91),(R (R Z6362 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2434 u103 103),(R Z7663 u24 24),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3282⟩,⟨⟨(R u72 Z817 72),Z5145,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u27 Z1560 27),(R (R Z6842 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u119 Z2626 119),Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z823 72),(R Z5154 u36 36),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1584 91),Z6852,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2644⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3875,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1030,Z5441,Z1030,Z1030⟩,⟨(R u101 Z1890 101),(R Z7056 u24 24),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u91 Z546 91),Z4448,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u72 Z1239 72),(R (R Z5770 u36 36) u120 120),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7406,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3155 u117 117)⟩,⟨⟨Z706,Z4904,Z706,Z706⟩,⟨Z1476,(R (R (R Z6455 u24 24) u34 34) u98 98),Z1476,Z1476⟩,⟨Z2439,(R Z7679 u24 24),Z2439,Z2439⟩,Z3293⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z906,(R Z5243 u120 120),Z906,Z906⟩,⟨Z1635,Z6921,Z1635,Z1635⟩,Z2677⟩,⟨⟨(R u72 Z334 72),Z4100,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5596,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z2011,(R Z7114 u24 24),Z2011,Z2011⟩,(R u57 Z2950 57)⟩,⟨⟨Z608,Z4532,Z608,Z608⟩,⟨Z1348,Z5789,Z1348,Z1348⟩,⟨Z2341,Z7474,Z2341,Z2341⟩,Z3193⟩,⟨⟨Z733,(R Z5013 u36 36),Z733,Z733⟩,⟨Z1508,(R (R Z6554 u34 34) u98 98),Z1508,Z1508⟩,⟨Z2455,(R (R Z7743 u34 34) u98 98),Z2455,Z2455⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z932,Z5345,Z932,Z932⟩,⟨Z1657,Z6954,Z1657,Z1657⟩,Z2766⟩,⟨⟨(R u72 Z394 72),Z4204,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u85 Z1130 85),(R Z5670 u36 36),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2112,Z7301,Z2112,Z2112⟩,(R u121 Z2982 121)⟩,⟨⟨Z660,Z4600,Z660,Z660⟩,⟨(R u91 Z1384 91),(R Z5858 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2369,(R (R Z7525 u34 34) u98 98),Z2369,Z2369⟩,Z3210⟩,⟨⟨Z771,(R Z5063 u36 36),Z771,Z771⟩,⟨Z1530,Z6723,Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z7790,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3828,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1003,Z5390,Z1003,Z1003⟩,⟨(R Z1817 u103 103),(R (R Z6998 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u119 Z2850 119)⟩,⟨⟨(R u65 Z450 65),Z4312,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1177 85),(R Z5749 u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2211,(R (R Z7357 u34 34) u98 98),Z2211,Z2211⟩,(R Z3099 u108 108)⟩,⟨⟨Z681,Z4668,Z681,Z681⟩,⟨(R u27 Z1404 27),Z6150,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2411,(R (R (R Z7644 u24 24) u34 34) u98 98),Z2411,Z2411⟩,Z3271⟩,⟨⟨(R Z798 u8 8),Z5116,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1546,(R (R Z6796 u34 34) u98 98),Z1546,Z1546⟩,Z2582,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z859 65),Z5165,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),Z6877,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2651⟩,⟨⟨(R u72 Z285 72),Z3886,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1035,Z5462,Z1035,Z1035⟩,⟨(R u101 Z1933 101),Z7064,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z555 91),Z4464,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5774 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R Z7429 u24 24),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3173⟩,⟨⟨Z713,Z4914,Z713,Z713⟩,⟨Z1483,(R Z6471 u24 24),Z1483,Z1483⟩,⟨Z2443,(R (R Z7692 u34 34) u98 98),Z2443,Z2443⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z918,Z5266,Z918,Z918⟩,⟨Z1645,Z6927,Z1645,Z1645⟩,Z2688⟩,⟨⟨(R u72 Z382 72),Z4116,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1112,Z5606,Z1112,Z1112⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7129 u34 34) u98 98),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4548,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1356 u74 74),Z5800,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2350 u38 38),Z7482,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3197⟩,⟨⟨Z752,(R Z5020 u36 36),Z752,Z752⟩,⟨Z1512,(R (R Z6566 u34 34) u98 98),Z1512,Z1512⟩,⟨Z2469,(R (R Z7754 u34 34) u98 98),Z2469,Z2469⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z941 27),Z5372,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6974 u24 24),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2777 u38 38)⟩,⟨⟨(R u72 Z398 72),Z4256,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1134,(R Z5710 u36 36),Z1134,Z1134⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z7333 u24 24) u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z669 u69 69),Z4616,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1389 91),(R Z5871 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2377,(R (R Z7530 u34 34) u98 98),Z2377,Z2377⟩,Z3240⟩,⟨⟨Z775,Z5070,Z775,Z775⟩,⟨Z1534,Z6730,Z1534,Z1534⟩,⟨(R u121 Z2523 121),Z7812,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3841,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1011 u24 24),Z5401,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1863,Z7005,Z1863,Z1863⟩,(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120)⟩,⟨⟨(R u10 Z475 10),Z4336,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u119 Z1184 119),(R Z5754 u36 36),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2220 u108 108),Z7365,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨Z685,Z4684,Z685,Z685⟩,⟨(R u91 Z1423 91),Z6274,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2420,(R (R (R Z7649 u24 24) u34 34) u98 98),Z2420,Z2420⟩,Z3275⟩,⟨⟨(R Z803 u8 8),(R Z5128 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1550,(R Z6820 u24 24),Z1550,Z1550⟩,(R Z2591 u98 98),Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5176,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),(R Z6889 u24 24),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2658⟩,⟨⟨Z300,Z4064,Z300,Z300⟩,⟨Z1039,(R Z5504 u120 120),Z1039,Z1039⟩,⟨(R u101 Z1940 101),Z7086,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z565,Z4488,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5779 u36 36) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z7445 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3180⟩,⟨⟨(R Z720 u74 74),(R Z4956 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1500,(R (R Z6534 u34 34) u98 98),Z1500,Z1500⟩,⟨(R u44 Z2447 44),Z7719,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,(R Z5271 u36 36),Z923,Z923⟩,⟨Z1649,Z6940,Z1649,Z1649⟩,(R Z2695 u120 120)⟩,⟨⟨(R u72 Z386 72),Z4156,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u85 Z1122 85),(R Z5616 u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u72 Z2052 72),(R (R Z7134 u34 34) u98 98),(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u121 Z2974 121)⟩,⟨⟨Z619,(R Z4564 u36 36),Z619,Z619⟩,⟨(R u27 Z1364 27),(R Z5848 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2356,(R Z7503 u24 24),Z2356,Z2356⟩,Z3201⟩,⟨⟨Z757,(R Z5025 u120 120),Z757,Z757⟩,⟨Z1516,Z6654,Z1516,Z1516⟩,⟨Z2476,(R (R Z7759 u34 34) u98 98),Z2476,Z2476⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3778,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z967 91),(R Z5376 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1787 u36 36),(R (R Z6982 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2797⟩,⟨⟨(R u72 Z402 72),Z4280,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1138,(R Z5716 u36 36),Z1138,Z1138⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z7339 u24 24),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z673,Z4632,Z673,Z673⟩,⟨Z1394,(R (R Z6064 u34 34) u98 98),Z1394,Z1394⟩,⟨Z2381,Z7554,Z2381,Z2381⟩,(R u119 Z3257 119)⟩,⟨⟨Z780,(R Z5084 u120 120),Z780,Z780⟩,⟨Z1538,Z6745,Z1538,Z1538⟩,⟨Z2542,Z7839,Z2542,Z2542⟩,Z3420⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3860,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1016,(R Z5408 u120 120),Z1016,Z1016⟩,⟨(R (R Z1868 u98 98) u108 108),Z7022,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2871⟩,⟨⟨(R u10 Z482 10),(R Z4356 u120 120),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z5759 u36 36),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u44 Z2227 44),Z7384,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z689 10),Z4704,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1427 91),(R (R Z6312 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2430 u103 103),(R Z7655 u24 24),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3279⟩,⟨⟨(R u72 Z812 72),Z5140,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1554 27),Z6833,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2604,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z5184,Z896,Z896⟩,⟨Z1629,Z6897,Z1629,Z1629⟩,(R Z2670 u36 36)⟩,⟨⟨(R Z324 u8 8),(R Z4084 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1070 85),(R Z5548 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1962 37),(R (R (R Z7108 u24 24) u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4516 u36 36),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1307,(R (R Z5784 u36 36) u120 120),Z1307,Z1307⟩,⟨(R u101 Z2320 101),(R (R Z7450 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3186⟩,⟨⟨Z726,(R Z5002 u36 36),Z726,Z726⟩,⟨Z1504,(R (R Z6539 u34 34) u98 98),Z1504,Z1504⟩,⟨Z2451,(R (R Z7737 u34 34) u98 98),Z2451,Z2451⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨Z928,Z5278,Z928,Z928⟩,⟨Z1653,(R Z6947 u24 24),Z1653,Z1653⟩,Z2753⟩,⟨⟨(R u72 Z390 72),(R Z4176 u120 120),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u85 Z1126 85),Z5661,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u121 Z2093 121),Z7158,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2978 121)⟩,⟨⟨Z643,(R Z4584 u36 36),Z643,Z643⟩,⟨(R u91 Z1380 91),Z5852,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,(R Z7509 u24 24),Z2362,Z2362⟩,Z3205⟩,⟨⟨Z764,Z5029,Z764,Z764⟩,⟨Z1520,Z6717,Z1520,Z1520⟩,⟨(R Z2483 u108 108),(R (R Z7765 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨(R u91 Z982 91),(R Z5381 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1800,(R (R Z6993 u34 34) u98 98),Z1800,Z1800⟩,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z406,Z4296,Z406,Z406⟩,⟨Z1147,Z5736,Z1147,Z1147⟩,⟨(R u44 Z2177 44),Z7349,(R u44 Z2177 44),(R u44 Z2177 44)⟩,Z3074⟩,⟨⟨(R u10 Z677 10),Z4652,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1400 27),(R (R Z6130 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,(R (R (R Z7633 u24 24) u34 34) u98 98),Z2404,Z2404⟩,Z3266⟩,⟨⟨Z787,Z5091,Z787,Z787⟩,⟨Z1542,Z6774,Z1542,Z1542⟩,Z2571,Z3456⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3866,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1026,Z5417,Z1026,Z1026⟩,⟨(R u37 Z1880 37),Z7027,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z2884 u24 24) u55 55)⟩,⟨⟨(R u27 Z522 27),Z4428,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1232,(R Z5765 u36 36),Z1232,Z1232⟩,⟨(R u44 Z2235 44),Z7394,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z699,(R Z4720 u120 120),Z699,Z699⟩,⟨Z1446,(R (R Z6363 u34 34) u98 98),Z1446,Z1446⟩,⟨Z2435,(R Z7664 u24 24),Z2435,Z2435⟩,Z3283⟩,⟨⟨(R u72 Z818 72),(R Z5148 u36 36),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u27 Z1565 27),(R (R Z6843 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u119 Z2627 119),Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z826,(R Z5155 u36 36),Z826,Z826⟩,⟨(R u91 Z1585 91),Z6859,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2647⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3876,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1031,Z5443,Z1031,Z1031⟩,⟨(R u101 Z1891 101),Z7057,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z548 91),Z4452,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u72 Z1241 72),(R Z5771 u36 36),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2276,(R (R (R Z7424 u24 24) u34 34) u98 98),Z2276,Z2276⟩,Z3158⟩,⟨⟨Z707,Z4910,Z707,Z707⟩,⟨Z1477,(R (R (R Z6456 u24 24) u34 34) u98 98),Z1477,Z1477⟩,⟨(R u44 Z2440 44),(R (R Z7688 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3294⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z908,Z5247,Z908,Z908⟩,⟨Z1642,(R (R Z6922 u34 34) u98 98),Z1642,Z1642⟩,Z2681⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4104,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5599,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z7115 u24 24),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z612 u74 74),Z4536,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1351,Z5793,Z1351,Z1351⟩,⟨Z2342,Z7475,Z2342,Z2342⟩,Z3194⟩,⟨⟨Z739,(R Z5014 u36 36),Z739,Z739⟩,⟨Z1509,(R (R Z6556 u34 34) u98 98),Z1509,Z1509⟩,⟨Z2463,(R (R Z7744 u34 34) u98 98),Z2463,Z2463⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3749,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,(R Z5363 u36 36),Z933,Z933⟩,⟨Z1658,(R Z6971 u24 24),Z1658,Z1658⟩,Z2768⟩,⟨⟨(R u72 Z395 72),Z4220,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u85 Z1131 85),(R Z5671 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u10 Z2124 10),(R (R Z7310 u34 34) u98 98),(R u10 Z2124 10),(R u10 Z2124 10)⟩,Z2998⟩,⟨⟨(R Z665 u69 69),Z4604,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1385 91),(R Z5863 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2371,(R (R Z7526 u34 34) u98 98),Z2371,Z2371⟩,Z3211⟩,⟨⟨Z772,Z5064,Z772,Z772⟩,⟨Z1531,Z6725,Z1531,Z1531⟩,⟨(R u57 Z2499 57),Z7803,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3829,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1004,Z5394,Z1004,Z1004⟩,⟨Z1850,(R (R Z7000 u34 34) u98 98),Z1850,Z1850⟩,(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120)⟩,⟨⟨(R Z455 u74 74),Z4320,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5750,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2214,(R (R Z7358 u34 34) u98 98),Z2214,Z2214⟩,Z3100⟩,⟨⟨(R u10 Z682 10),Z4672,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1420,(R (R Z6254 u34 34) u98 98),Z1420,Z1420⟩,⟨Z2412,(R (R (R Z7646 u24 24) u34 34) u98 98),Z2412,Z2412⟩,Z3272⟩,⟨⟨(R Z799 u8 8),(R Z5117 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1547,Z6797,Z1547,Z1547⟩,Z2585,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z5168 u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1592 91),Z6882,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2652⟩,⟨⟨(R u72 Z287 72),Z3891,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1036,(R Z5464 u36 36),Z1036,Z1036⟩,⟨(R u101 Z1934 101),Z7065,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z557 91),Z4468,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5775 u36 36) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z7434 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3174⟩,⟨⟨Z717,Z4915,Z717,Z717⟩,⟨Z1489,(R (R Z6494 u34 34) u98 98),Z1489,Z1489⟩,⟨Z2444,(R (R Z7693 u34 34) u98 98),Z2444,Z2444⟩,Z3302⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3651,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z920,Z5267,Z920,Z920⟩,⟨Z1646,Z6928,Z1646,Z1646⟩,Z2689⟩,⟨⟨(R u72 Z383 72),Z4128,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1113,(R Z5608 u36 36),Z1113,Z1113⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7131 u34 34) u98 98),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z616 u108 108),Z4552,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1357 u74 74),Z5820,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2351 u38 38),Z7485,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3198⟩,⟨⟨Z753,Z5021,Z753,Z753⟩,⟨Z1513,(R (R Z6568 u34 34) u98 98),Z1513,Z1513⟩,⟨Z2470,(R (R Z7755 u34 34) u98 98),Z2470,Z2470⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3757,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z945 27),(R Z5373 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6977 u24 24),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2778 u38 38)⟩,⟨⟨(R u72 Z399 72),Z4264,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1135,(R Z5711 u36 36),Z1135,Z1135⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z7334 u24 24),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z670 u69 69),Z4620,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1390 91),Z5872,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2378,Z7534,Z2378,Z2378⟩,(R u119 Z3245 119)⟩,⟨⟨Z776,(R Z5078 u36 36),Z776,Z776⟩,⟨Z1535,Z6732,Z1535,Z1535⟩,⟨(R u121 Z2529 121),Z7833,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3854,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1012 u24 24),Z5403,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R (R Z1865 u98 98) u108 108),Z7010,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R (R u119 (R Z2857 u103 103) 119) u120 120)⟩,⟨⟨(R u10 Z478 10),Z4344,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1186 85),(R Z5755 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2222,Z7371,Z2222,Z2222⟩,Z3105⟩,⟨⟨Z686,Z4688,Z686,Z686⟩,⟨(R u91 Z1424 91),(R (R Z6309 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2424,(R (R (R Z7651 u24 24) u34 34) u98 98),Z2424,Z2424⟩,Z3276⟩,⟨⟨(R u72 Z805 72),(R Z5134 u120 120),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1551,(R Z6821 u24 24),Z1551,Z1551⟩,(R Z2592 u98 98),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z5179 u120 120),Z883,Z883⟩,⟨Z1606,(R (R Z6891 u34 34) u98 98),Z1606,Z1606⟩,Z2660⟩,⟨⟨(R Z321 u8 8),Z4072,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1040,(R Z5542 u36 36),Z1040,Z1040⟩,⟨(R u101 Z1941 101),Z7089,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u44 Z574 44),Z4496,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5780 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),(R (R Z7447 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3181⟩,⟨⟨(R Z722 u74 74),Z4957,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1501,(R (R Z6535 u34 34) u98 98),Z1501,Z1501⟩,⟨(R u44 Z2448 44),(R (R Z7733 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,(R Z5274 u36 36),Z924,Z924⟩,⟨Z1650,Z6941,Z1650,Z1650⟩,(R Z2696 u120 120)⟩,⟨⟨(R u72 Z387 72),Z4160,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u85 Z1123 85),Z5636,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u72 Z2055 72),(R (R Z7136 u34 34) u98 98),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z2975 121)⟩,⟨⟨Z621,(R Z4568 u36 36),Z621,Z621⟩,⟨(R u27 Z1377 27),(R Z5849 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2358,(R Z7504 u24 24),Z2358,Z2358⟩,Z3202⟩,⟨⟨Z759,Z5026,Z759,Z759⟩,⟨Z1517,Z6658,Z1517,Z1517⟩,⟨Z2477,(R (R Z7760 u34 34) u98 98),Z2477,Z2477⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3784,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z971 91),(R Z5377 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1788 u36 36),Z6986,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2798⟩,⟨⟨(R u72 Z403 72),Z4284,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1139,Z5732,Z1139,Z1139⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z7340 u24 24),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z674,(R Z4636 u120 120),Z674,Z674⟩,⟨(R u27 Z1395 27),Z6086,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,Z7556,Z2382,Z2382⟩,Z3260⟩,⟨⟨Z781,Z5085,Z781,Z781⟩,⟨Z1539,Z6747,Z1539,Z1539⟩,⟨Z2554,Z7843,Z2554,Z2554⟩,Z3441⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,⟨Z1018,Z5409,Z1018,Z1018⟩,⟨(R Z1869 u108 108),Z7023,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2873⟩,⟨⟨(R u10 Z484 10),Z4360,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u119 (R u85 Z1190 85) 119),(R Z5760 u36 36),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u44 Z2229 44),Z7388,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z690 10),Z4708,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1428 91),Z6333,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2432 u103 103),(R Z7656 u24 24),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3280⟩,⟨⟨(R u72 Z814 72),Z5141,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u27 Z1558 27),(R (R Z6839 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2616 u55 55),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,(R Z5187 u120 120),Z898,Z898⟩,⟨(R Z1630 u24 24),Z6900,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2673 u36 36)⟩,⟨⟨Z326,Z4088,Z326,Z326⟩,⟨(R u85 Z1073 85),(R Z5550 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1969 37),(R Z7109 u24 24),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2946⟩,⟨⟨(R u44 Z583 44),Z4520,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u10 Z1324 10),(R (R Z5785 u36 36) u120 120),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2322 101),(R (R Z7452 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3187⟩,⟨⟨Z728,Z5003,Z728,Z728⟩,⟨Z1505,(R (R Z6548 u34 34) u98 98),Z1505,Z1505⟩,⟨(R u44 Z2452 44),(R (R Z7738 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3727,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z929,(R Z5299 u120 120),Z929,Z929⟩,⟨Z1654,(R (R Z6949 u34 34) u98 98),Z1654,Z1654⟩,Z2755⟩,⟨⟨(R u72 Z391 72),Z4180,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u85 Z1127 85),(R Z5665 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2102 121),Z7162,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z644,(R Z4588 u36 36),Z644,Z644⟩,⟨(R u91 Z1381 91),(R Z5853 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,(R (R Z7512 u34 34) u98 98),Z2365,Z2365⟩,Z3206⟩,⟨⟨Z765,Z5033,Z765,Z765⟩,⟨Z1527,(R Z6719 u24 24),Z1527,Z1527⟩,⟨(R Z2484 u108 108),(R (R Z7767 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3376⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3811,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z989,Z5382,Z989,Z989⟩,⟨(R Z1812 u103 103),(R (R Z6995 u34 34) u98 98),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4300 u120 120),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1148,Z5737,Z1148,Z1148⟩,⟨(R u44 Z2179 44),(R (R Z7353 u34 34) u98 98),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3089⟩,⟨⟨(R u10 Z678 10),Z4656,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1401 27),(R (R Z6131 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,(R Z7639 u24 24),Z2406,Z2406⟩,Z3268⟩,⟨⟨Z789,(R Z5092 u36 36),Z789,Z789⟩,⟨Z1543,Z6775,Z1543,Z1543⟩,Z2574,Z3460⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3868,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1027,Z5431,Z1027,Z1027⟩,⟨(R u37 Z1881 37),Z7028,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u27 Z531 27),Z4436,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1233 72),(R Z5767 u36 36),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2236 44),Z7396,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z700,Z4724,Z700,Z700⟩,⟨Z1447,Z6377,Z1447,Z1447⟩,⟨(R u44 Z2436 44),(R Z7673 u24 24),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3284⟩,⟨⟨Z819,(R Z5150 u36 36),Z819,Z819⟩,⟨(R u27 Z1566 27),(R (R Z6844 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u119 Z2632 119),Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3568,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z830,(R Z5156 u36 36),Z830,Z830⟩,⟨(R u91 Z1586 91),Z6874,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2648⟩,⟨⟨(R Z272 u38 38),Z3881,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1033,Z5452,Z1033,Z1033⟩,⟨(R u101 Z1898 101),(R (R Z7058 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z550 91),(R Z4456 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1244 72),(R Z5772 u36 36),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u37 Z2278 37),(R Z7426 u24 24),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3160⟩,⟨⟨Z711,(R Z4911 u36 36),Z711,Z711⟩,⟨(R u85 Z1481 85),(R Z6460 u24 24),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u44 Z2441 44),(R (R Z7689 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z911,(R Z5254 u120 120),Z911,Z911⟩,⟨Z1643,Z6924,Z1643,Z1643⟩,Z2683⟩,⟨⟨(R u72 Z380 72),(R Z4108 u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5601,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7118 u34 34) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4540 u120 120),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1354 u74 74),(R Z5798 u120 120),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2345,Z7478,Z2345,Z2345⟩,Z3195⟩,⟨⟨Z747,(R (R Z5017 u36 36) u120 120),Z747,Z747⟩,⟨Z1510,(R (R Z6558 u34 34) u98 98),Z1510,Z1510⟩,⟨Z2464,(R (R Z7745 u34 34) u98 98),Z2464,Z2464⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3750,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,Z5366,Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6972 u24 24) u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2771⟩,⟨⟨(R u72 Z396 72),(R Z4239 u120 120),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1132,(R Z5694 u120 120),Z1132,Z1132⟩,⟨(R u44 Z2129 44),Z7311,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z666 u69 69),(R Z4608 u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1387 91),(R Z5869 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,(R (R Z7527 u34 34) u98 98),Z2374,Z2374⟩,(R Z3233 u55 55)⟩,⟨⟨Z773,Z5065,Z773,Z773⟩,⟨Z1532,Z6726,Z1532,Z1532⟩,⟨(R u57 Z2503 57),Z7807,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3830,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1005,Z5397,Z1005,Z1005⟩,⟨Z1851,Z7001,Z1851,Z1851⟩,(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩,⟨⟨(R u10 Z471 10),Z4324,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u119 Z1181 119),Z5751,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2217 u108 108),(R (R Z7359 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u10 Z683 10),Z4676,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1421 91),(R (R Z6256 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,(R (R (R Z7647 u24 24) u34 34) u98 98),Z2414,Z2414⟩,Z3273⟩,⟨⟨(R Z801 u8 8),(R Z5123 u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1548,Z6800,Z1548,Z1548⟩,(R Z2588 u98 98),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3586,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z866 65),(R Z5174 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),Z6886,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2654⟩,⟨⟨(R u72 Z288 72),Z4052,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1037,(R Z5472 u36 36),Z1037,Z1037⟩,⟨(R u101 Z1935 101),(R (R Z7072 u34 34) u98 98),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z558 91),Z4472,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5776 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2307 101),Z7438,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3178⟩,⟨⟨(R Z718 u74 74),Z4930,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1493 85),(R (R Z6496 u34 34) u98 98),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2445,(R (R Z7694 u34 34) u98 98),Z2445,Z2445⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,(R Z5269 u36 36),Z921,Z921⟩,⟨Z1647,Z6935,Z1647,Z1647⟩,Z2693⟩,⟨⟨(R u72 Z384 72),Z4140,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1114,(R Z5610 u36 36),Z1114,Z1114⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7132 u34 34) u98 98),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4556 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1358 u74 74),(R Z5839 u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2353 u38 38),(R Z7501 u24 24),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3199⟩,⟨⟨Z754,Z5022,Z754,Z754⟩,⟨Z1514,Z6582,Z1514,Z1514⟩,⟨Z2471,(R (R Z7756 u34 34) u98 98),Z2471,Z2471⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z951 27),(R Z5374 u36 36),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1765,(R Z6978 u24 24),Z1765,Z1765⟩,(R Z2779 u38 38)⟩,⟨⟨(R u72 Z400 72),Z4268,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1136,(R (R Z5713 u36 36) u120 120),Z1136,Z1136⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7335 u24 24),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z671,Z4624,Z671,Z671⟩,⟨(R u91 Z1392 91),(R Z5981 u24 24),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2379,Z7540,Z2379,Z2379⟩,(R u119 Z3246 119)⟩,⟨⟨Z777,Z5082,Z777,Z777⟩,⟨Z1536,(R (R Z6738 u34 34) u98 98),Z1536,Z1536⟩,⟨(R Z2537 u117 117),Z7836,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3415⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3858,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1014 u24 24),(R Z5404 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z1866 u98 98) u108 108),Z7011,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u119 (R (R Z2858 u103 103) u117 117) 119)⟩,⟨⟨(R u10 Z480 10),Z4348,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R (R Z5757 u36 36) u120 120),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u44 Z2224 44),Z7372,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z687,(R Z4696 u120 120),Z687,Z687⟩,⟨(R u91 Z1425 91),(R (R Z6310 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,(R Z7652 u24 24),Z2427,Z2427⟩,Z3277⟩,⟨⟨(R u72 Z808 72),(R Z5138 u36 36),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1552,(R Z6824 u24 24),Z1552,Z1552⟩,(R Z2593 u98 98),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z888,Z5180,Z888,Z888⟩,⟨Z1622,Z6895,Z1622,Z1622⟩,Z2662⟩,⟨⟨(R Z322 u8 8),Z4076,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1041,(R Z5543 u36 36),Z1041,Z1041⟩,⟨(R u37 Z1959 37),Z7090,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z576 10),(R Z4500 u120 120),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5782 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),(R (R Z7448 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3182⟩,⟨⟨(R Z723 u74 74),Z4980,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1502,(R (R Z6536 u34 34) u98 98),Z1502,Z1502⟩,⟨Z2449,(R (R Z7735 u34 34) u98 98),Z2449,Z2449⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z925,(R Z5275 u36 36),Z925,Z925⟩,⟨Z1651,Z6942,Z1651,Z1651⟩,(R Z2699 u120 120)⟩,⟨⟨(R u72 Z388 72),Z4164,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u85 Z1124 85),(R Z5639 u120 120),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2058 u103 103) u120 120),Z7139,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,(R u121 Z2976 121)⟩,⟨⟨Z639,(R (R Z4576 u36 36) u120 120),Z639,Z639⟩,⟨(R u91 Z1378 91),Z5850,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2359,(R Z7506 u24 24),Z2359,Z2359⟩,Z3203⟩,⟨⟨Z760,Z5027,Z760,Z760⟩,⟨Z1518,Z6713,Z1518,Z1518⟩,⟨Z2481,(R (R Z7762 u34 34) u98 98),Z2481,Z2481⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3787,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z977 91),(R (R Z5378 u36 36) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1791,Z6988,Z1791,Z1791⟩,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u72 Z404 72),Z4288,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1140,(R Z5734 u120 120),Z1140,Z1140⟩,⟨Z2170,(R (R Z7343 u34 34) u98 98),Z2170,Z2170⟩,(R u44 Z3069 44)⟩,⟨⟨Z675,Z4640,Z675,Z675⟩,⟨(R u27 Z1398 27),Z6088,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,Z7558,Z2388,Z2388⟩,Z3264⟩,⟨⟨Z783,Z5089,Z783,Z783⟩,⟨Z1540,(R Z6767 u24 24),Z1540,Z1540⟩,(R Z2562 u34 34),Z3443⟩⟩,⟨⟨⟨Z191,Z3862,Z191,Z191⟩,⟨Z1019,(R Z5412 u120 120),Z1019,Z1019⟩,⟨(R (R Z1870 u98 98) u108 108),Z7024,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z2876⟩,⟨⟨(R u10 Z485 10),Z4364,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u119 Z1194 119),(R Z5761 u36 36),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u44 Z2230 44),Z7389,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z691,(R Z4712 u120 120),Z691,Z691⟩,⟨(R u91 Z1429 91),Z6335,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2433 u103 103),(R Z7662 u24 24),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3281⟩,⟨⟨Z816,(R Z5144 u120 120),Z816,Z816⟩,⟨(R u27 Z1559 27),(R (R Z6840 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u119 Z2621 119),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,(R Z5188 u120 120),Z901,Z901⟩,⟨(R Z1631 u24 24),Z6917,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2675⟩,⟨⟨(R u72 Z331 72),Z4092,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5587,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R Z7110 u24 24),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u44 Z585 44),Z4524,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1329,(R Z5787 u36 36),Z1329,Z1329⟩,⟨Z2325,Z7462,Z2325,Z2325⟩,Z3188⟩,⟨⟨Z729,Z5005,Z729,Z729⟩,⟨Z1506,(R (R Z6550 u34 34) u98 98),Z1506,Z1506⟩,⟨(R u44 Z2453 44),(R (R Z7740 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z930,(R Z5308 u120 120),Z930,Z930⟩,⟨Z1655,Z6951,Z1655,Z1655⟩,Z2758⟩,⟨⟨(R u72 Z392 72),Z4184,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u85 Z1128 85),(R Z5666 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2106 121),Z7164,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2980 121)⟩,⟨⟨Z647,Z4592,Z647,Z647⟩,⟨(R u91 Z1382 91),Z5854,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,(R (R Z7522 u34 34) u98 98),Z2367,Z2367⟩,Z3207⟩,⟨⟨Z768,Z5039,Z768,Z768⟩,⟨Z1528,(R (R Z6721 u34 34) u98 98),Z1528,Z1528⟩,⟨Z2485,Z7782,Z2485,Z2485⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3816,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z992,Z5383,Z992,Z992⟩,⟨(R Z1813 u103 103),(R (R Z6996 u34 34) u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2804 u117 117)⟩,⟨⟨(R u65 Z443 65),Z4304,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R Z1170 u21 21) u24 24) u55 55),(R Z5747 u120 120),(R (R (R Z1170 u21 21) u24 24) u55 55),(R (R (R Z1170 u21 21) u24 24) u55 55)⟩,⟨Z2207,(R (R Z7354 u34 34) u98 98),Z2207,Z2207⟩,Z3091⟩,⟨⟨Z679,(R Z4660 u120 120),Z679,Z679⟩,⟨(R u27 Z1402 27),(R (R Z6132 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2407,(R Z7640 u24 24),Z2407,Z2407⟩,Z3269⟩,⟨⟨Z793,Z5095,Z793,Z793⟩,⟨Z1544,Z6776,Z1544,Z1544⟩,Z2578,Z3463⟩⟩,⟨⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1028,Z5432,Z1028,Z1028⟩,⟨(R u37 Z1885 37),Z7030,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u91 Z541 91),Z4440,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u72 Z1235 72),(R Z5768 u36 36),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2239 44),(R (R Z7401 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z701,Z4728,Z701,Z701⟩,⟨(R Z1469 u21 21),(R (R (R Z6453 u24 24) u34 34) u98 98),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2437,(R Z7674 u24 24),Z2437,Z2437⟩,Z3289⟩,⟨⟨(R u72 Z820 72),(R Z5151 u36 36),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1570 27),(R (R Z6845 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u119 Z2633 119),Z3542⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27125 ok27125)
