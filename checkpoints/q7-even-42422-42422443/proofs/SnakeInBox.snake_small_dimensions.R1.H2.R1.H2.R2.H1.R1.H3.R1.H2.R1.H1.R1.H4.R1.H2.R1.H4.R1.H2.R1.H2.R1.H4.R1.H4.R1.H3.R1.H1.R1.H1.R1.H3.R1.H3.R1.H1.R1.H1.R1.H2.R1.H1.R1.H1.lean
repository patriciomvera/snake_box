import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s21136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956697333860) (lf 57349) (lf 57349)) (node (lf 132503030800529) (lf 84671522357256) (lf 132503030800529) (lf 132503030800529)) (lf 9371954918370892693662) (lf 70927023841377)) (node (node (lf 376838) (lf 7896017197248293535772) (lf 376838) (lf 376838)) (node (lf 4362592303) (lf 7305793435686459179020) (lf 4362592303) (lf 4362592303)) (lf 131407143526599) (lf 3457381)) (node (node (lf 120956816408716) (lf 8265006128515753967656) (lf 120956816408716) (lf 120956816408716)) (node (lf 8486466154191170060422) (lf 129755660517446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9298240007368016167116) (lf 878307491057238046)) (node (node (lf 101716705222793) (lf 1008916280176803898) (lf 101716705222793) (lf 101716705222793)) (node (lf 122060220711062) (lf 130855037943876) (lf 122060220711062) (lf 122060220711062)) (lf 2039929) (lf 1008923977362178134))) (node (node (node (lf 1089541) (lf 8486213926217247342616) (lf 1089541) (lf 1089541)) (node (lf 1564839) (lf 8191237149027105013768) (lf 1564839) (lf 1564839)) (lf 8657838113) (lf 141304359002305)) (node (node (lf 5838725143) (lf 8265105201110486532124) (lf 5838725143) (lf 5838725143)) (node (lf 4362477601) (lf 9445732841830971326476) (lf 4362477601) (lf 4362477601)) (lf 132506789404873) (lf 3449251)) (node (node (lf 999903581619609750) (lf 9150620980841263448104) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1925325) (lf 107762474844186) (lf 1925325) (lf 1925325)) (lf 140203907735727) (lf 1008913530458210348)) (node (node (lf 128655344107682) (lf 1080987068756918336) (lf 128655344107682) (lf 128655344107682)) (node (lf 6376087579) (lf 7305793455477668479024) (lf 6376087579) (lf 6376087579)) (lf 16980599003) (lf 1117019164512288870))) (node (node (node (lf 13355786375) (lf 9150422813661565763608) (lf 13355786375) (lf 13355786375)) (node (lf 12416622745) (lf 108861046964236) (lf 12416622745) (lf 12416622745)) (lf 8634112179769926238370) (lf 9482770506747171700960)) (node (node (lf 101715631349897) (lf 8264952079822667284510) (lf 101715631349897) (lf 101715631349897)) (node (lf 1153027620231053472) (lf 107762877497376) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 9150666052579047833768) (lf 116561319952468)) (node (node (lf 123705863938193) (lf 1117024660526923820) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040714439) (lf 120957017227296) (lf 16040714439) (lf 16040714439)) (lf 141303419347121) (lf 1144021519816441908)) (node (node (lf 7449468967) (lf 8265105231896812109908) (lf 7449468967) (lf 7449468967)) (node (lf 558499136593936412) (lf 8781650085962545086532) (lf 558499136593936412) (lf 558499136593936412)) (lf 141304224768221) (lf 109962438246440))) (node (node (node (lf 7379454317793297612932) (lf 8264852999531353325596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3959857197) (lf 9445453618654073847820) (lf 3959857197) (lf 3959857197)) (lf 1062977070778040516) (lf 3408175)) (node (node (lf 18143888236557) (lf 1080989265498505246) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 108863462883376) (lf 125908377247941) (lf 125908377247941)) (lf 2056427) (lf 963877532842246168)) (node (node (lf 6912598055) (lf 9297996781644673400884) (lf 6912598055) (lf 6912598055)) (node (lf 134705007206597) (lf 9445723845626832846880) (lf 134705007206597) (lf 134705007206597)) (lf 8121131061) (lf 116561655914580)) (node (node (lf 35187660783656) (lf 76974940848136) (lf 35187660783656) (lf 35187660783656)) (node (lf 9298154428528259072156) (lf 8781713150650979549278) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 14093889002893577404478) (lf 1135009370343440442)))) (node (node (node (node (lf 548871) (lf 1135043455203901560) (lf 548871) (lf 548871)) (node (lf 8855301943827497320592) (lf 8781343808202534502408) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53332690051105) (lf 70927023611969)) (node (node (lf 97317584773261) (lf 1080962877084827676) (lf 97317584773261) (lf 97317584773261)) (node (lf 8523341855) (lf 8707745985290935238668) (lf 8523341855) (lf 8523341855)) (lf 1044962122311188646) (lf 3424615)) (node (node (lf 52229017165851) (lf 1035937876733116456) (lf 52229017165851) (lf 52229017165851)) (node (lf 128106595147913) (lf 127558113624156) (lf 128106595147913) (lf 128106595147913)) (lf 9298226494919463764140) (lf 109964250382376)) (node (node (lf 828759099802173576) (lf 8486511182484352008250) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167513) (lf 130855172161606) (lf 5839167513) (lf 5839167513)) (lf 141303956185273) (lf 1135024766928781398))) (node (node (node (lf 9463472261) (lf 1080956279746527256) (lf 9463472261) (lf 9463472261)) (node (lf 1515577) (lf 8560280116893024223240) (lf 1515577) (lf 1515577)) (lf 141302345474209) (lf 141304358904001)) (node (node (lf 14429659287) (lf 9298167905236374257692) (lf 14429659287) (lf 14429659287)) (node (lf 70922862469153) (lf 87971265249306) (lf 70922862469153) (lf 70922862469153)) (lf 128108608430249) (lf 3383707)) (node (node (lf 432380750814494748) (lf 7084360466799689891884) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 1794243) (lf 130852219371546) (lf 1794243) (lf 1794243)) (lf 8855513644349823500462) (lf 109964250431534)) (node (node (lf 7315267629) (lf 1135039060378615872) (lf 7315267629) (lf 7315267629)) (node (lf 14832853147) (lf 8781641067768174051376) (lf 14832853147) (lf 14832853147)) (lf 17114816699) (lf 139654084452478))) (node (node (node (lf 13194743562244) (lf 1117002668952191000) (lf 13194743562244) (lf 13194743562244)) (node (lf 16711688377) (lf 129751768203276) (lf 16711688377) (lf 16711688377)) (lf 64328745918533) (lf 9482770504547611443392)) (node (node (lf 101165808427144) (lf 9150395795362336374814) (lf 101165808427144) (lf 101165808427144)) (node (lf 581699) (lf 129753110380576) (lf 581699) (lf 581699)) (lf 8255283307) (lf 126456924602470)) (node (node (lf 123708011454617) (lf 8264979110216524578862) (lf 123708011454617) (lf 123708011454617)) (node (lf 6107603027) (lf 130852622024736) (lf 6107603027) (lf 6107603027)) (lf 1153054011731804336) (lf 1135014320964337722)) (node (node (lf 16040468655) (lf 1144046260975550548) (lf 16040468655) (lf 16040468655)) (node (lf 139103053766869) (lf 8781641079862801956934) (lf 139103053766869) (lf 139103053766869)) (lf 141304224653533) (lf 864785696119324716))) (node (node (node (lf 1879154692) (lf 8264898035527627112476) (lf 1879154692) (lf 1879154692)) (node (lf 8389091373) (lf 120955675049996) (lf 8389091373) (lf 8389091373)) (lf 1892455) (lf 3391797)) (node (node (lf 51129237069837) (lf 8264916056523206393896) (lf 51129237069837) (lf 51129237069837)) (node (lf 8412634141899923931268) (lf 129754184122416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792429613) (lf 131954482806808)) (node (node (lf 15503515811) (lf 963880283500363828) (lf 15503515811) (lf 15503515811)) (node (lf 134154714497220) (lf 8707908125872637149216) (lf 134154714497220) (lf 134154714497220)) (lf 7852564533) (lf 126457260564582)) (node (node (lf 97318524493969) (lf 84671522357256) (lf 97318524493969) (lf 97318524493969)) (lf 69825364418591) (lf 141304358887647) (lf 1135012668878323776)))) (node (node (node (node (lf 1597573) (lf 6198808653873847435288) (lf 1597573) (lf 1597573)) (node (lf 1507509) (lf 107761266884616) (lf 1507509) (lf 1507509)) (lf 70925010329633) (lf 70926620958785)) (node (node (lf 96767761850508) (lf 8412553052910864777244) (lf 96767761850508) (lf 96767761850508)) (node (lf 17114341567) (lf 8707754992490189996044) (lf 17114341567) (lf 17114341567)) (lf 57731273498665) (lf 3441003)) (node (node (lf 86441664369572614550798358) (lf 8265096200508301541416) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1044945627757707400) (lf 127558247841886) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826438291503) (lf 1116999921246863400)) (node (node (lf 8560118009301034123400) (lf 9298185936127558189114) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8120967253) (lf 130856648556636) (lf 8120967253) (lf 8120967253)) (lf 136905574121656) (lf 131956429316192))) (node (node (node (lf 1105927) (lf 8264952076524132401176) (lf 1105927) (lf 1105927)) (node (lf 4362543145) (lf 8707863076682223829000) (lf 4362543145) (lf 4362543145)) (lf 140752589668512) (lf 141304224751809)) (node (node (lf 14429708439) (lf 9298185919634883772444) (lf 14429708439) (lf 14429708439)) (node (lf 141300197744801) (lf 108861986488346) (lf 141300197744801) (lf 141300197744801)) (lf 136904835899593) (lf 107212585435160)) (node (node (lf 88521357598865) (lf 1080966176693501996) (lf 88521357598865) (lf 88521357598865)) (node (lf 14832738501) (lf 8707655920994969059354) (lf 14832738501) (lf 14832738501)) (lf 132507192107241) (lf 878304193998700596)) (node (node (lf 15906250925) (lf 131956429357152) (lf 15906250925) (lf 15906250925)) (node (lf 14698569883) (lf 8781695110963702595632) (lf 14698569883) (lf 14698569883)) (lf 2072701) (lf 864774701003046936))) (node (node (node (lf 92919001325703) (lf 9150539907251877609496) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819325083) (lf 7231817308207136849932) (lf 12819325083) (lf 12819325083)) (lf 128108474425541) (lf 3375389)) (node (node (lf 102815008792731) (lf 8265006123018195828766) (lf 102815008792731) (lf 102815008792731)) (node (lf 1859779) (lf 1622086) (lf 1859779) (lf 1859779)) (lf 16040960235) (lf 138551552508028)) (node (node (lf 8265006124671624773784) (lf 8486511175887282241582) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14698602707) (lf 8707655924293503942688) (lf 14698602707) (lf 14698602707)) (lf 2007267) (lf 963877535526600768)) (node (node (lf 16040583343) (lf 1080990369439334496) (lf 16040583343) (lf 16040583343)) (node (lf 123709890928797) (lf 9445732873716808532038) (lf 123709890928797) (lf 123709890928797)) (lf 1153060609606975708) (lf 837768496401563700))) (node (node (node (lf 95118293082253) (lf 9150341751067296202780) (lf 95118293082253) (lf 95118293082253)) (node (lf 8389140533) (lf 140746884644876) (lf 8389140533) (lf 8389140533)) (lf 13208364209916567371846) (lf 3473719)) (node (node (lf 6241394717) (lf 1080959579355201576) (lf 6241394717) (lf 6241394717)) (node (lf 47283765264390) (lf 120959433146436) (lf 47283765264390) (lf 47283765264390)) (lf 68177036607532) (lf 878304192388087836)) (node (node (lf 26940786663433) (lf 1080989266974900276) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151175) (lf 120958090969136) (lf 5839151175) (lf 5839151175)) (lf 16712114389) (lf 139651400097918)) (node (node (lf 106114751766697) (lf 107761266884616) (lf 106114751766697) (lf 106114751766697)) (lf 140202833862871) (lf 140203773386943) (lf 126457260146790)))) (node (node (node (node (lf 1335443) (lf 8486204919017992585240) (lf 1335443) (lf 1335443)) (node (lf 1396149973103722518) (lf 130851011411976) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6510321697) (lf 581032529705566272)) (node (node (lf 14161240211) (lf 1080969474154692636) (lf 14161240211) (lf 14161240211)) (node (lf 12819226783) (lf 8781641047976964751372) (lf 12819226783) (lf 12819226783)) (lf 132506789404901) (lf 3424627)) (node (node (lf 122608365609119) (lf 8486511172588747358248) (lf 122608365609119) (lf 122608365609119)) (node (lf 7114276930) (lf 130857722298476) (lf 7114276930) (lf 7114276930)) (lf 140203907735787) (lf 878307491996762156)) (node (node (lf 12550774947) (lf 963880284305670208) (lf 12550774947) (lf 12550774947)) (node (lf 65977140805656) (lf 140752387571806) (lf 65977140805656) (lf 65977140805656)) (lf 8389615707) (lf 131956697751652))) (node (node (node (lf 319495) (lf 9297969744653746339864) (lf 319495) (lf 319495)) (node (lf 8120639529) (lf 87970325725196) (lf 8120639529) (lf 8120639529)) (lf 15504023779) (lf 141303956250849)) (node (node (lf 1677910025) (lf 9298275991627431346204) (lf 1677910025) (lf 1677910025)) (node (lf 141300197630113) (lf 129752707727386) (lf 141300197630113) (lf 141300197630113)) (lf 132506789159081) (lf 107214061830190)) (node (node (lf 123708011454623) (lf 131954818514988) (lf 123708011454623) (lf 123708011454623)) (node (lf 14832738445) (lf 8560181047596826542106) (lf 14832738445) (lf 14832738445)) (lf 132507192074417) (lf 1008913530995081268)) (node (node (lf 1433647) (lf 1117018065336205412) (lf 1433647) (lf 1433647)) (node (lf 53332555767837) (lf 9445624786226239815748) (lf 53332555767837) (lf 53332555767837)) (lf 8658067565) (lf 864776900026302492))) (node (node (node (lf 110512261177481) (lf 1080987066072563736) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362559541) (lf 8117288045344570212364) (lf 4362559541) (lf 4362559541)) (lf 134705812644037) (lf 3408169)) (node (node (lf 981886983952629915) (lf 1117002669354844190) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 46184119418884) (lf 1933420) (lf 46184119418884) (lf 46184119418884)) (lf 16040943843) (lf 878304192119652376)) (node (node (lf 1368227) (lf 8264979113515059462196) (lf 1368227) (lf 1368227)) (node (lf 6241820755) (lf 8781532972581023940640) (lf 6241820755) (lf 6241820755)) (lf 1859795) (lf 131954483134528)) (node (node (lf 35737416622125) (lf 1135039062794535012) (lf 35737416622125) (lf 35737416622125)) (node (lf 9298167940976811344076) (lf 8707863122861712195676) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2089087) (lf 1135006071808557108))) (node (node (node (lf 918828891648401540) (lf 1080958479038251036) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557138461) (lf 8191147079233580695564) (lf 3557138461) (lf 3557138461)) (lf 131407277777123) (lf 3547567)) (node (node (lf 121506840682651) (lf 9150395800859894513704) (lf 121506840682651) (lf 121506840682651)) (node (lf 127008023044231) (lf 130855037943876) (lf 127008023044231) (lf 127008023044231)) (lf 132507057823917) (lf 963877533110681628)) (node (node (lf 10920940896786378440712) (lf 9298276004821570879540) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 122609976533143) (lf 108864805060676) (lf 122609976533143) (lf 122609976533143)) (lf 16980549813) (lf 131955624009812)) (node (node (lf 132504104607917) (lf 127552476479496) (lf 132504104607917) (lf 132504104607917)) (lf 140202699579599) (lf 1153061708313116862) (lf 1026937272937513044))))) (node (node (node (node (node (lf 155653) (lf 136355549151352) (lf 155653) (lf 155653)) (node (lf 132504104607889) (lf 7231817306008113594376) (lf 132504104607889) (lf 132504104607889)) (lf 9371950412022486253726) (lf 70927023841345)) (node (node (lf 376862) (lf 8264952078723155656732) (lf 376862) (lf 376862)) (node (lf 8523358271) (lf 8117450174931155845132) (lf 8523358271) (lf 8523358271)) (lf 131407143297191) (lf 3539301)) (node (node (lf 120957017759884) (lf 1080969474959999016) (lf 120957017759884) (lf 120957017759884)) (node (lf 8486466157489704943750) (lf 130855172161606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9298240007368016167084) (lf 109964250300446)) (node (node (lf 128105521225897) (lf 131954818629690) (lf 128105521225897) (lf 128105521225897)) (node (lf 999917328870719638) (lf 140750642741316) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658034793) (lf 1026938375871692886))) (node (node (node (lf 872488965) (lf 6641584554839210524696) (lf 872488965) (lf 872488965)) (node (lf 1564823) (lf 8781532959386884407304) (lf 1564823) (lf 1564823)) (lf 141302345490653) (lf 141304358969585)) (node (node (lf 10268893331) (lf 9298122869240100470812) (lf 10268893331) (lf 10268893331)) (node (lf 8657575985) (lf 8707908114877520871436) (lf 8657575985) (lf 8657575985)) (lf 132506789404841) (lf 3473785)) (node (node (lf 999903581552459926) (lf 1117024660258488360) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1695939) (lf 120956614574106) (lf 1695939) (lf 1695939)) (lf 140203773452463) (lf 131954482970668)) (node (node (lf 128655344124066) (lf 9298167925027583557696) (lf 128655344124066) (lf 128655344124066)) (node (lf 14967087323) (lf 8191237171017337569328) (lf 14967087323) (lf 14967087323)) (lf 16980598971) (lf 1135033563021803622))) (node (node (node (lf 13355901063) (lf 9297996766251510611992) (lf 13355901063) (lf 13355901063)) (node (lf 16711622837) (lf 120955675049996) (lf 16711622837) (lf 16711622837)) (lf 1876069) (lf 9482770506747171700928)) (node (node (lf 87971199107208) (lf 8412526032412612132894) (lf 87971199107208) (lf 87971199107208)) (node (lf 9445602264933327044768) (lf 108862389141536) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1925227) (lf 117660831580246)) (node (node (lf 123708011454621) (lf 1135039059036438572) (lf 123708011454621) (lf 123708011454621)) (node (lf 16040845519) (lf 122056528871456) (lf 16040845519) (lf 16040845519)) (lf 141303419314353) (lf 878307492936286266)) (node (node (lf 7449600047) (lf 9150548947436481200212) (lf 7449600047) (lf 7449600047)) (node (lf 558497487125119004) (lf 9445804930211334963268) (lf 558497487125119004) (lf 558497487125119004)) (lf 139105067180253) (lf 1008898685172187176))) (node (node (node (lf 7379454317793767399558) (lf 1080950782456741916) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3959857181) (lf 96766418878476) (lf 3959857181) (lf 3959857181)) (lf 1099005867797004484) (lf 3440943)) (node (node (lf 2214830107) (lf 9298185920734395400222) (lf 2214830107) (lf 2214830107)) (node (lf 125908377182341) (lf 120958090969136) (lf 125908377182341) (lf 125908377182341)) (lf 1941613) (lf 1008913529116033048)) (node (node (lf 11342766243) (lf 8265006135112823734324) (lf 11342766243) (lf 11342766243)) (node (lf 1098999269653364932) (lf 8560289137286418513952) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389566565) (lf 117661167542358)) (node (node (lf 106114751783085) (lf 76974940848136) (lf 106114751783085) (lf 106114751783085)) (node (lf 9298167940976408625308) (lf 9445795937305731367006) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 14093889002893577273406) (lf 1008911879311720512)))) (node (node (node (node (lf 1106053) (lf 1144050654458658936) (lf 1106053) (lf 1106053)) (node (lf 8855301943827497287824) (lf 87970057289736) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 794719) (lf 70926889590881)) (node (node (lf 97317584773257) (lf 9150395794262824747036) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953575611) (lf 8781532961585907662860) (lf 12953575611) (lf 12953575611)) (lf 1071983720075411622) (lf 3457383)) (node (node (lf 6375612447) (lf 131954818482216) (lf 6375612447) (lf 6375612447)) (node (lf 128106595131529) (lf 129757136912476) (lf 128106595131529) (lf 128106595131529)) (lf 9298240007367613317292) (lf 1008913530189774888)) (node (node (lf 1044936280432255142) (lf 1080987068354265146) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8120967255) (lf 140750776959046) (lf 8120967255) (lf 8120967255)) (lf 140754200461544) (lf 1026943873429831776))) (node (node (node (lf 13221568645) (lf 6862972505321892069400) (lf 13221568645) (lf 13221568645)) (node (lf 3825639465) (lf 8781641045777941495816) (lf 3825639465) (lf 3825639465)) (lf 140752589668572) (lf 141304358772929)) (node (node (lf 10671546515) (lf 8486529180390187106332) (lf 10671546515) (lf 10671546515)) (node (lf 96718788228421268019740704) (lf 1261594) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 136905372803301) (lf 3408255)) (node (node (lf 432380750814494744) (lf 1080962878158569516) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 1925315) (lf 140747824168986) (lf 1925315) (lf 1925315)) (lf 9372026984762365821102) (lf 1035935128356700206)) (node (node (lf 59926672416781) (lf 1144046259633373248) (lf 59926672416781) (lf 59926672416781)) (node (lf 14967070931) (lf 8560289146082511536176) (lf 14967070931) (lf 14967070931)) (lf 16846250171) (lf 1135043458626453624))) (node (node (node (lf 21990836584452) (lf 1135017067461705752) (lf 21990836584452) (lf 21990836584452)) (node (lf 12416524441) (lf 130851279847436) (lf 12416524441) (lf 12416524441)) (lf 13134604257418583777378) (lf 9482761497348356702400)) (node (node (lf 1269787) (lf 8412553054010376405022) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 130852622024736) (lf 1614019) (lf 1614019)) (lf 7449960547) (lf 16107307075)) (node (node (lf 123708011454609) (lf 9150422825756193669166) (lf 123708011454609) (lf 123708011454609)) (node (lf 14430150867) (lf 140748226822176) (lf 14430150867) (lf 14430150867)) (lf 1153054011597586608) (lf 1144021520219095098)) (node (node (lf 131403519221927) (lf 1080987070233313366) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510733455517) (lf 8560289158177139441734) (lf 121510733455517) (lf 121510733455517)) (lf 139104664527069) (lf 131952939237420))) (node (node (node (lf 2952896516) (lf 8412471988117571960860) (lf 2952896516) (lf 2952896516)) (node (lf 8389091357) (lf 122055186694156) (lf 8389091357) (lf 8389091357)) (lf 57731273482311) (lf 3473717)) (node (node (lf 6241361947) (lf 1080958479843557416) (lf 6241361947) (lf 6241361947)) (node (lf 8412670170696942895236) (lf 130853695766576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68177036656740) (lf 1116999920173121560)) (node (node (lf 15503581351) (lf 131954818580532) (lf 15503581351) (lf 15503581351)) (node (lf 1098999269653364932) (lf 8781713116566119088160) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7852433461) (lf 16107765955)) (node (node (lf 106114751783057) (lf 87970057289736) (lf 106114751783057) (lf 106114751783057)) (lf 567506335982895190) (lf 141304358887615) (lf 1144019868133081152)))) (node (node (node (node (lf 1204359) (lf 6862891440528599253016) (lf 1204359) (lf 1204359)) (node (lf 16376070325) (lf 120955406614536) (lf 16376070325) (lf 16376070325)) (lf 794717) (lf 581033629485826144)) (node (node (lf 96767761850504) (lf 1080966175619760156) (lf 96767761850504) (lf 96767761850504)) (node (lf 12819325103) (lf 8781541968785162420236) (lf 12819325103) (lf 12819325103)) (lf 66527500754985) (lf 3482023)) (node (node (lf 88521357615255) (lf 9150539916047970631720) (lf 88521357615255) (lf 88521357615255)) (node (lf 127556839325832) (lf 129757271130206) (lf 127556839325832) (lf 127556839325832)) (lf 61030009716782) (lf 1135014319756378152)) (node (node (lf 1044936280432255112) (lf 9150620990736868098106) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 6510256153) (lf 140752253354076) (lf 6510256153) (lf 6510256153)) (lf 140754200363192) (lf 1117015865977405536))) (node (node (node (lf 73735) (lf 8412526029114077249560) (lf 73735) (lf 73735)) (node (lf 4362543129) (lf 8781650052977196253192) (lf 4362543129) (lf 4362543129)) (lf 140752589652128) (lf 141304224686305)) (node (node (lf 14429642887) (lf 9150620974244193681436) (lf 14429642887) (lf 14429642887)) (node (lf 106115288670369) (lf 120956614574106) (lf 106115288670369) (lf 106115288670369)) (lf 136904835899561) (lf 107212853870620)) (node (node (lf 106113677910169) (lf 9297996777246626889772) (lf 106113677910169) (lf 106113677910169)) (node (lf 15906480325) (lf 7305793443383040573466) (lf 15906480325) (lf 15906480325)) (lf 141303419363565) (lf 878307492533633076)) (node (node (lf 15906218125) (lf 1117015866312949856) (lf 15906218125) (lf 15906218125)) (node (lf 16846119067) (lf 8191246189211708604484) (lf 16846119067) (lf 16846119067)) (lf 70926889607277) (lf 1008889889079164952))) (node (node (node (lf 110511187370119) (lf 8265105198911463276568) (lf 110511187370119) (lf 110511187370119)) (node (lf 16845889723) (lf 8559982881516640485388) (lf 16845889723) (lf 16845889723)) (lf 130307497681093) (lf 3440927)) (node (node (lf 120409073868947) (lf 963880282023968798) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 1802332) (lf 1613893) (lf 1613893)) (lf 15906726115) (lf 139651064135806)) (node (node (lf 8265006124671624773776) (lf 1080987067548958766) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14430134419) (lf 8781442900588476366880) (lf 14430134419) (lf 14430134419)) (lf 2007251) (lf 1008913531800387648)) (node (node (lf 1071961176731410598) (lf 1117024664016584800) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103322218701) (lf 8781695123058330501190) (lf 139103322218701) (lf 139103322218701)) (lf 1153060609606910172) (lf 864790094165835828))) (node (node (node (lf 112711552868493) (lf 6641602571436743295004) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362444829) (lf 7231916387398939181068) (lf 4362444829) (lf 4362444829)) (lf 13208364209916567371814) (lf 3506487)) (node (node (lf 6241361933) (lf 8264952085320225423400) (lf 6241361933) (lf 6241361933)) (node (lf 56079858286598) (lf 122058944790596) (lf 56079858286598) (lf 56079858286598)) (lf 139104396091627) (lf 878307490923020316)) (node (node (lf 31339370061833) (lf 9150620987438333214772) (lf 31339370061833) (lf 31339370061833)) (node (lf 6376054855) (lf 122057602613296) (lf 6376054855) (lf 6376054855)) (lf 16712114357) (lf 963886881576763476)) (node (node (lf 97318390276241) (lf 108860778528776) (lf 97318390276241) (lf 97318390276241)) (lf 123710025162911) (lf 1153061709118554334) (lf 16107765904)))) (node (node (node (node (lf 1597587) (lf 9150287705672744402968) (lf 1597587) (lf 1597587)) (node (lf 1564857) (lf 140746616209416) (lf 1564857) (lf 1564857)) (lf 70925010313249) (lf 141304359002361)) (node (node (lf 115459056910483) (lf 1008916278163537948) (lf 115459056910483) (lf 115459056910483)) (node (lf 17114325167) (lf 8560289126291302236172) (lf 17114325167) (lf 17114325167)) (lf 136904835916005) (lf 3473779)) (node (node (lf 855771900802187414) (lf 1080987067146305576) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1695949) (lf 140753327095916) (lf 1695949) (lf 1695949)) (lf 140203907735783) (lf 109964250415148)) (node (node (lf 15772115117) (lf 1008916280579457088) (lf 15772115117) (lf 15772115117)) (node (lf 1794139) (lf 130857722298476) (lf 1794139) (lf 1794139)) (lf 8523833435) (lf 1117018065000661092))) (node (node (node (lf 581639) (lf 7896044216647034552344) (lf 581639) (lf 581639)) (node (lf 8120639513) (lf 1146892) (lf 8120639513) (lf 8120639513)) (lf 15369789603) (lf 141303956250817)) (node (node (lf 2214797321) (lf 1080956280149180446) (lf 2214797321) (lf 2214797321)) (node (lf 869299194036617376) (lf 130852219371546) (lf 869299194036617376) (lf 869299194036617376)) (lf 136904835670185) (lf 107214867136570)) (node (node (lf 88521223381137) (lf 1080987067414741036) (lf 88521223381137) (lf 88521223381137)) (node (lf 15906480269) (lf 8560280126788628873242) (lf 15906480269) (lf 15906480269)) (lf 141303419363505) (lf 131954483036212)) (node (node (lf 3288719399) (lf 1117019164847833190) (lf 3288719399) (lf 3288719399)) (node (lf 68725718556701) (lf 8191345268403510935620) (lf 68725718556701) (lf 68725718556701)) (lf 8658067549) (lf 109961632940060))) (node (node (node (lf 6198790635083801870468) (lf 9150593950447406153752) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362559533) (lf 8191075021639542636556) (lf 4362559533) (lf 4362559533)) (lf 134706081079493) (lf 3457321)) (node (node (lf 981886983818403986) (lf 8265105202209998159902) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 54980212441092) (lf 1949806) (lf 54980212441092) (lf 54980212441092)) (lf 16846282987) (lf 878307490654584856)) (node (node (lf 1859747) (lf 8412553066105004310580) (lf 1859747) (lf 1859747)) (node (lf 51132995625029) (lf 8191345248612301635616) (lf 51132995625029) (lf 51132995625029)) (lf 137455329886418) (lf 1116999922857476160)) (node (node (lf 35737416622121) (lf 1135043461646352504) (lf 35737416622121) (lf 35737416622121)) (node (lf 8265136760400524181660) (lf 9445732885811436437596) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023726687) (lf 864793392700719162))) (node (node (node (lf 918828892453732493) (lf 6862999529118679597084) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389042221) (lf 8560081960708442816524) (lf 8389042221) (lf 8389042221)) (lf 128108608643271) (lf 3514795)) (node (node (lf 121506572230797) (lf 8264979106917989695528) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 140750642741316) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 139104396091565) (lf 1008913529384468508)) (node (node (lf 97318121824393) (lf 8265006138411358617658) (lf 97318121824393) (lf 97318121824393)) (node (lf 122060220809414) (lf 120959433146436) (lf 122060220809414) (lf 122060220809414)) (lf 16443547861) (lf 1117009268907638868)) (node (node (lf 132503030833297) (lf 129751499767816) (lf 132503030833297) (lf 132503030833297)) (lf 8265145767599913156766) (lf 1148555359906676926) (lf 131955623592020))))) (node (node (node (node (node (lf 548869) (lf 138554572406908) (lf 548869) (lf 548869)) (node (lf 8855301943827497320616) (lf 8117261021547782684680) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 6510338141) (lf 70927023808609)) (node (node (lf 88520417976457) (lf 8412526031313100505116) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228341791) (lf 8191237151226128269324) (lf 4228341791) (lf 4228341791)) (lf 1071984270166999238) (lf 3359079)) (node (node (lf 1302559) (lf 963880282695057448) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 140750776959046) (lf 128106595147973) (lf 128106595147973)) (lf 8855504637150434525356) (lf 878300894658461736)) (node (node (lf 128104984289417) (lf 1117002671233892410) (lf 128104984289417) (lf 128104984289417)) (node (lf 6510272597) (lf 120959567364166) (lf 6510272597) (lf 6510272597)) (lf 13872528070710125199416) (lf 131955758227542))) (node (node (node (lf 4630585349) (lf 6862945483724127797272) (lf 4630585349) (lf 4630585349)) (node (lf 1368215) (lf 8191246156226359771144) (lf 1368215) (lf 1368215)) (lf 123710025212065) (lf 141304358969537)) (node (node (lf 10671562903) (lf 8486511165991677591580) (lf 10671562903) (lf 10671562903)) (node (lf 8657575969) (lf 8781713105571002810380) (lf 8657575969) (lf 8657575969)) (lf 136904835915977) (lf 3416479)) (node (node (lf 1318945) (lf 1135039058768003112) (lf 1318945) (lf 1318945)) (node (lf 1794255) (lf 122056126218266) (lf 1794255) (lf 1794255)) (lf 9372026984762366017742) (lf 1116999921515298860)) (node (node (lf 1417261) (lf 1080989267780206656) (lf 1417261) (lf 1417261)) (node (lf 14832853203) (lf 8117459201921619902512) (lf 14832853203) (lf 14832853203)) (lf 17114816747) (lf 136355549569144))) (node (node (node (lf 13356032135) (lf 963880281621315608) (lf 13356032135) (lf 13356032135)) (node (lf 12953526441) (lf 122055186694156) (lf 12953526441) (lf 12953526441)) (lf 59930162520133) (lf 9482770506747171569856)) (node (node (lf 101165808427158) (lf 8486313008707584557086) (lf 101165808427158) (lf 101165808427158)) (node (lf 1153027619828400288) (lf 120957017227296) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 7449976939) (lf 123158389719136)) (node (node (lf 106113677861009) (lf 1144046258291195948) (lf 106113677861009) (lf 106113677861009)) (node (lf 130856783569094) (lf 127554087092256) (lf 130856783569094) (lf 130856783569094)) (lf 1085498367919587504) (lf 954870335869190202)) (node (node (lf 11142328850567662002214) (lf 1080987070099095636) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 558499136593887260) (lf 8191345269503022563398) (lf 558499136593887260) (lf 558499136593887260)) (lf 141304224719085) (lf 131952670801960))) (node (node (node (lf 7379454317793767399556) (lf 9150296715071022415900) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8389091381) (lf 107761535320076) (lf 8389091381) (lf 8389091381)) (lf 1099008066820260036) (lf 3506479)) (node (node (lf 51129505521691) (lf 9150620975343705309214) (lf 51129505521691) (lf 51129505521691)) (node (lf 8412670172896167502018) (lf 122057602613296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68726792478821) (lf 1026927927625547800)) (node (node (lf 15503532199) (lf 1080969475765305396) (lf 15503532199) (lf 15503532199)) (node (lf 120960574963908) (lf 8707863089876363362336) (lf 120960574963908) (lf 120960574963908)) (lf 8389566549) (lf 123158725681248)) (node (node (lf 97318524526737) (lf 8117197971152999383048) (lf 97318524526737) (lf 97318524526737)) (node (lf 1826911) (lf 9445804950002544263272) (lf 1826911) (lf 1826911)) (lf 14093884496544365527102) (lf 131954281414720)))) (node (node (node (node (lf 1204357) (lf 1144052853481914492) (lf 1204357) (lf 1204357)) (node (lf 8855301943827363070096) (lf 8191075019440519381000) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8657838175) (lf 70926889590849)) (node (node (lf 87970662154376) (lf 7084387479601361141788) (lf 87970662154376) (lf 87970662154376)) (node (lf 12953575599) (lf 8191246158425383026700) (lf 12953575599) (lf 12953575599)) (lf 1908841) (lf 3539303)) (node (node (lf 2080595991) (lf 1117002670025932840) (lf 2080595991) (lf 2080595991)) (node (lf 127556839325892) (lf 130856648556636) (lf 127556839325892) (lf 127556839325892)) (lf 1957999) (lf 131952670171176)) (node (node (lf 1044931881915957384) (lf 9298167921729048674362) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6510272537) (lf 122060555403356) (lf 6510272537) (lf 6510272537)) (lf 1153058410180968632) (lf 1035951072684589152))) (node (node (node (lf 13221601413) (lf 6862999526919656341528) (lf 13221601413) (lf 13221601413)) (node (lf 3825639449) (lf 9445723832432693313544) (lf 3825639449) (lf 3825639449)) (lf 123709958095008) (lf 141304224751857)) (node (node (lf 14429642899) (lf 1080989265364287516) (lf 14429642899) (lf 14429642899)) (node (lf 106115691323553) (lf 96767358402586) (lf 106115691323553) (lf 106115691323553)) (lf 132506789388489) (lf 3441023)) (node (node (lf 432380750814478360) (lf 9297969755648862617644) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 1925339) (lf 7231916395095520575514) (lf 1925339) (lf 1925339)) (lf 9372026984762097385646) (lf 1116999921649516590)) (node (node (lf 7315234829) (lf 1008923977697722454) (lf 7315234829) (lf 7315234829)) (node (lf 16846151899) (lf 8707863098672456384560) (lf 16846151899) (lf 16846151899)) (lf 16846119099) (lf 1144050657881211000))) (node (node (node (lf 21991843241990) (lf 7896161310237346398232) (lf 21991843241990) (lf 21991843241990)) (node (lf 16711622825) (lf 140746884644876) (lf 16711622825) (lf 16711622825)) (lf 13134604257418382426180) (lf 3383707)) (node (node (lf 32437673631771) (lf 1080966175753977886) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630403) (lf 1441840) (lf 1630403) (lf 1630403)) (lf 8255299691) (lf 16107724944)) (node (node (lf 7084274890716363292816) (lf 963880283097710638) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14698586323) (lf 8117360113933724549152) (lf 14698586323) (lf 14698586323)) (lf 1666398940121808978) (lf 109964250579008)) (node (node (lf 131404458762415) (lf 9150593984532266614870) (lf 131404458762415) (lf 131404458762415)) (node (lf 139103053766813) (lf 8707863110767084290118) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131228) (lf 1135001673762045996))) (node (node (node (lf 2953019405) (lf 8486258964412544385052) (lf 2953019405) (lf 2953019405)) (node (lf 4362510381) (lf 129751768203276) (lf 4362510381) (lf 4362510381)) (lf 61029942616135) (lf 3359031)) (node (node (lf 2214830093) (lf 6641611585233067819048) (lf 2214830093) (lf 2214830093)) (node (lf 8412670172895966150788) (lf 140749300564016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 59930498072620) (lf 1135014318682636312)) (node (node (lf 15503515783) (lf 1080987067951611956) (lf 15503515783) (lf 15503515783)) (node (lf 134155184283844) (lf 107763951239216) (lf 134155184283844) (lf 134155184283844)) (lf 16980582645) (lf 136352865214584)) (node (node (lf 132504104607919) (lf 1114120) (lf 132504104607919) (lf 132504104607919)) (lf 432397797070389278) (lf 141304358756543) (lf 116561655496788)))) (node (node (node (node (lf 1335431) (lf 7895909108658213191704) (lf 1335431) (lf 1335431)) (node (lf 16376070325) (lf 122054918258696) (lf 16376070325) (lf 16376070325)) (lf 6510321697) (lf 581033629485629504)) (node (node (lf 792721505079361672) (lf 9150422815860589019164) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819325087) (lf 8191345237617185357836) (lf 12819325087) (lf 12819325087)) (lf 66527500738601) (lf 3359091)) (node (node (lf 105014166282395) (lf 8265105207707556298792) (lf 105014166282395) (lf 105014166282395)) (node (lf 127556839309448) (lf 129757942218856) (lf 127556839309448) (lf 127556839309448)) (lf 69276682502190) (lf 878300894926897196)) (node (node (lf 11745468579) (lf 1135039059975962682) (lf 11745468579) (lf 11745468579)) (node (lf 8120868889) (lf 129757271130206) (lf 8120868889) (lf 8120868889)) (lf 8523849851) (lf 1135030264486920288))) (node (node (node (lf 4764803079) (lf 8486313005409049673752) (lf 4764803079) (lf 4764803079)) (node (lf 8120705081) (lf 8707908112678497615880) (lf 8120705081) (lf 8120705081)) (lf 6913040483) (lf 141304224686273)) (node (node (lf 7895918115861830975622) (lf 9298194926834138529820) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 141300197695665) (lf 122056126218266) (lf 141300197695665) (lf 141300197695665)) (lf 136905372803273) (lf 107213659177000)) (node (node (lf 106113677910161) (lf 1080969475228434476) (lf 106113677910161) (lf 106113677910161)) (node (lf 13758931085) (lf 8191237158922709663770) (lf 13758931085) (lf 13758931085)) (lf 132507192107185) (lf 109964250480692)) (node (node (lf 130304007577741) (lf 1035953272043389028) (lf 130304007577741) (lf 130304007577741)) (node (lf 9224371956933029675162) (lf 8560181070686570725444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889558125) (lf 131951597060120))) (node (node (node (lf 92919001325701) (lf 8412679151501408124952) (lf 92919001325701) (lf 92919001325701)) (node (lf 16845856923) (lf 87970325725196) (lf 16845856923) (lf 16845856923)) (lf 134706081112293) (lf 3490079)) (node (node (lf 837756402579759250) (lf 1008916278297755678) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55531042021381) (lf 1818718) (lf 55531042021381) (lf 55531042021381)) (lf 16846266603) (lf 878287699444989976)) (node (node (lf 8265006124671624741008) (lf 7084387492795500675124) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8043744303020015894674) (lf 8191237162221244547104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056419) (lf 1026927930309902400)) (node (node (lf 1450033) (lf 1135039062526099552) (lf 1450033) (lf 1450033)) (node (lf 139103322218653) (lf 9445777909713082318918) (lf 139103322218653) (lf 139103322218653)) (lf 1139548161054703836) (lf 1008905282241953844))) (node (node (node (lf 774704907479523460) (lf 6862963500321660567580) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8389140525) (lf 7305703363693911605260) (lf 8389140525) (lf 8389140525)) (lf 13208337187768711561254) (lf 3522871)) (node (node (lf 10478164982626875817996) (lf 8486313014205142695976) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127008023060679) (lf 127556503011396) (lf 127008023060679) (lf 127008023060679)) (lf 139104127639781) (lf 109964250284060)) (node (node (lf 57727649128457) (lf 1135039059573309492) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839052823) (lf 129754184122416) (lf 5839052823) (lf 5839052823)) (lf 16980549861) (lf 1008922877850550356)) (node (node (lf 132503030833321) (lf 120955406614536) (lf 132503030833321) (lf 132503030833321)) (lf 140202833862815) (lf 1153061709118554302) (lf 136352864796792)))) (node (node (node (node (lf 1597603) (lf 9297861658262689251352) (lf 1597603) (lf 1597603)) (node (lf 1515687) (lf 7231916385199915925512) (lf 1515687) (lf 1515687)) (lf 1056865) (lf 141304359002353)) (node (node (lf 1237015) (lf 131954818383900) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 8707863078881247084556) (lf 17114325151) (lf 17114325151)) (lf 128108608659625) (lf 3539315)) (node (node (lf 999887088878043286) (lf 9150593959243499175976) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1679555) (lf 140753461313646) (lf 1679555) (lf 1679555)) (lf 132507192058031) (lf 954870334929666092)) (node (node (lf 128654538801314) (lf 131954818678848) (lf 128654538801314) (lf 128654538801314)) (node (lf 6376104027) (lf 140753327095916) (lf 6376104027) (lf 6376104027)) (lf 17114833147) (lf 1135032463510175844))) (node (node (node (lf 10134560903) (lf 8412553050711841521688) (lf 10134560903) (lf 10134560903)) (node (lf 12953526453) (lf 96766418878476) (lf 12953526453) (lf 12953526453)) (lf 15772475619) (lf 141303956119745)) (node (node (lf 10330428900450345598984) (lf 1080958479172468766) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1153027620231119024) (lf 1310752) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9150666052579048063144) (lf 107215269789760)) (node (node (lf 106113677893785) (lf 1080989266438029356) (lf 106113677893785) (lf 106113677893785)) (node (lf 1062970472097415308) (lf 96767761055776) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 141303419347177) (lf 1116999922052169780)) (node (node (lf 4228259887) (lf 136355549610104) (lf 4228259887) (lf 4228259887)) (node (lf 558499136593936468) (lf 8707854102468317904964) (lf 558499136593936468) (lf 558499136593936468)) (lf 8389501021) (lf 1134992877669023772))) (node (node (node (lf 7379382255801213173892) (lf 1080989265095852056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362559517) (lf 8707583855704349605900) (lf 4362559517) (lf 4362559517)) (lf 9003074085041039229124) (lf 3522857)) (node (node (lf 981886983952621714) (lf 8486511167091189219358) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 450406146856468484) (lf 2097280) (lf 450406146856468484) (lf 450406146856468484)) (lf 1958123) (lf 109964250251288)) (node (node (lf 3154452519) (lf 1080966177230372916) (lf 3154452519) (lf 3154452519)) (node (lf 6241820741) (lf 8707854082677108604960) (lf 6241820741) (lf 6241820741)) (lf 8389599349) (lf 1135014321366990912)) (node (node (lf 26941122248744) (lf 1144050660901109880) (lf 26941122248744) (lf 26941122248744)) (node (lf 9298167940976811344028) (lf 9445804943405474496604) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023726655) (lf 109963646206010))) (node (node (node (lf 918828892453707908) (lf 7084360458003596869660) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8389042205) (lf 8707655913298387664908) (lf 8389042205) (lf 8389042205)) (lf 131407277777095) (lf 3375461)) (node (node (lf 121506840682637) (lf 1080966176425066536) (lf 121506840682637) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 120959567364166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132507057627309) (lf 131954482839580)) (node (node (lf 128104984289447) (lf 1080969476167958586) (lf 128104984289447) (lf 128104984289447)) (node (lf 122060220809366) (lf 122058944790596) (lf 122060220809366) (lf 122060220809366)) (lf 16443547829) (lf 1135023667417153620)) (node (node (lf 106114751733905) (lf 130851011411976) (lf 106114751733905) (lf 106114751733905)) (lf 9371954918371161194654) (lf 2105473) (lf 1035951069262037088))))) (node (node (node (node (node (lf 155655) (lf 139654084034686) (lf 155655) (lf 155655)) (node (lf 8855234388183685070992) (lf 8191047997842755108872) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 70925010329693) (lf 70927023808577)) (node (node (lf 97316510998665) (lf 8486313007608072929308) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228243487) (lf 8560172032700990390284) (lf 4228243487) (lf 4228243487)) (lf 1071984270166999206) (lf 3408231)) (node (node (lf 2214846491) (lf 1026930677478359080) (lf 2214846491) (lf 2214846491)) (node (lf 110514274869385) (lf 122060555403356) (lf 110514274869385) (lf 110514274869385)) (lf 9298240007368015970476) (lf 878307491728326696)) (node (node (lf 128105521160329) (lf 8412724206189379584058) (lf 128105521160329) (lf 128105521160329)) (node (lf 8120885333) (lf 129755660517446) (lf 8120885333) (lf 8120885333)) (lf 141303956283625) (lf 1117010368419266646))) (node (node (node (lf 4630618117) (lf 8486258962213521129496) (lf 4630618117) (lf 4630618117)) (node (lf 104465954029718) (lf 8191345235418162102280) (lf 104465954029718) (lf 104465954029718)) (lf 141302345490593) (lf 141304358904033)) (node (node (lf 10268893319) (lf 1080987066340999196) (lf 10268893319) (lf 10268893319)) (node (lf 70922862534705) (lf 9445795892225754628108) (lf 70922862534705) (lf 70922862534705)) (lf 136904835915945) (lf 3359103)) (node (node (lf 18144022470681) (lf 6862999537914772619308) (lf 18144022470681) (lf 18144022470681)) (node (lf 1925327) (lf 129752707727386) (lf 1925327) (lf 1925327)) (lf 9372026984762366017710) (lf 878307492130979886)) (node (node (lf 3288702989) (lf 1117024661869101120) (lf 3288702989) (lf 3288702989)) (node (lf 16846135515) (lf 8191345257408394657840) (lf 16846135515) (lf 16846135515)) (lf 17114816731) (lf 138554572824700))) (node (node (node (lf 1122313) (lf 1008916277895102488) (lf 1122313) (lf 1122313)) (node (lf 12953526425) (lf 127552744914956) (lf 12953526425) (lf 12953526425)) (lf 59930430971973) (lf 9482770506746634698944)) (node (node (lf 101165338640520) (lf 1080962877219045406) (lf 101165338640520) (lf 101165338640520)) (node (lf 565315) (lf 122056528871456) (lf 565315) (lf 565315)) (lf 7315742819) (lf 125357412974692)) (node (node (lf 123705863905425) (lf 8486313017503677579310) (lf 123705863905425) (lf 123705863905425)) (node (lf 5839167571) (lf 129753110380576) (lf 5839167571) (lf 5839167571)) (lf 1153054011731837104) (lf 1116999922454822970)) (node (node (lf 11879702695) (lf 9150593983432754987092) (lf 11879702695) (lf 11879702695)) (node (lf 139103322218715) (lf 8707854103567829532742) (lf 139103322218715) (lf 139103322218715)) (lf 141304224719069) (lf 810742500590780460))) (node (node (node (lf 1155085) (lf 6641584557038233780252) (lf 1155085) (lf 1155085)) (node (lf 3959791645) (lf 108861046964236) (lf 3959791645) (lf 3959791645)) (lf 1099008067021611204) (lf 3375413)) (node (node (lf 1946378253) (lf 1135039058096914462) (lf 1946378253) (lf 1946378253)) (node (lf 7822338331541218279556) (lf 127555160834096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68726792478765) (lf 1035935126880305176)) (node (node (lf 11745419427) (lf 9298023803242437673012) (lf 11745419427) (lf 11745419427)) (node (lf 134155184283858) (lf 9445732852826087604256) (lf 134155184283858) (lf 134155184283858)) (lf 7852564565) (lf 125357748936804)) (node (node (lf 106114751783081) (lf 8190984947447971807240) (lf 106114751783081) (lf 106114751783081)) (lf 69825364451359) (lf 141304358985951) (lf 1116998270368809024)))) (node (node (node (node (lf 1335429) (lf 5829873772398985314328) (lf 1335429) (lf 1335429)) (node (lf 169332575764533) (lf 96766150443016) (lf 169332575764533) (lf 169332575764533)) (lf 6510338081) (lf 70926889394241)) (node (node (lf 96766755176584) (lf 8264979100320919928860) (lf 96766755176584) (lf 96766755176584)) (node (lf 12953575583) (lf 8560181039900245147660) (lf 12953575583) (lf 12953575583)) (lf 66527500755045) (lf 3391851)) (node (node (lf 6375596059) (lf 7896161319033439420456) (lf 6375596059) (lf 6375596059)) (node (lf 110514207752328) (lf 140752253354076) (lf 110514207752328) (lf 110514207752328)) (lf 69826438324271) (lf 131954482937896)) (node (node (lf 1044936279962468488) (lf 9150611983537613340730) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8120885273) (lf 129757136912476) (lf 8120885273) (lf 8120885273)) (lf 140754200461496) (lf 131956428505155))) (node (node (node (lf 107761535877253) (lf 7896017195049270280216) (lf 107761535877253) (lf 107761535877253)) (node (lf 8120639541) (lf 8560289124092278980616) (lf 8120639541) (lf 8120639541)) (lf 1153045214564941984) (lf 141304224751841)) (node (node (lf 10671546503) (lf 9150611967044938924060) (lf 10671546503) (lf 10671546503)) (node (lf 141300197744817) (lf 107762474844186) (lf 141300197744817) (lf 141300197744817)) (lf 132506789388457) (lf 3473791)) (node (node (lf 88521357631633) (lf 7084387488397454164012) (lf 88521357631633) (lf 88521357631633)) (node (lf 1053962173398220994) (lf 8560081968405024210970) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 9372022478413690945710) (lf 1135014320159031342)) (node (node (lf 11879686285) (lf 1117010368754810966) (lf 11879686285) (lf 11879686285)) (node (lf 14967070875) (lf 8781650074967428808752) (lf 14967070875) (lf 14967070875)) (lf 9372081034554964132026) (lf 1144052856904466556))) (node (node (node (lf 21991843241988) (lf 8265096191712208519192) (lf 21991843241988) (lf 21991843241988)) (node (lf 16711622809) (lf 84671790792716) (lf 16711622809) (lf 16711622809)) (lf 130307766132963) (lf 3375385)) (node (node (lf 405340461017030674) (lf 9150422816960100646942) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 1728707) (lf 1605700) (lf 1728707) (lf 1728707)) (lf 13355992209000642732130) (lf 136352529252472)) (node (node (lf 8264866511433774596240) (lf 131954818531374) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14295916691) (lf 8191147090228696973344) (lf 14295916691) (lf 14295916691)) (lf 2056437) (lf 954870336271843392)) (node (node (lf 16040452263) (lf 1080989269927690336) (lf 16040452263) (lf 16040452263)) (node (lf 139103322218709) (lf 8781650087062056714310) (lf 139103322218709) (lf 139103322218709)) (lf 1153060609606975724) (lf 131953073455150))) (node (node (node (lf 95117487743109) (lf 1080956280014962716) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362510365) (lf 130851279847436) (lf 4362510365) (lf 4362510365)) (lf 57731273252903) (lf 3424567)) (node (node (lf 51129505521677) (lf 8264925063722461151272) (lf 51129505521677) (lf 51129505521677)) (node (lf 1630279) (lf 108864805060676) (lf 1630279) (lf 1630279)) (lf 68177036656684) (lf 878300893853155356)) (node (node (lf 1384489) (lf 9298167918430513791028) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 108863462883376) (lf 1761367) (lf 1761367)) (lf 16712114405) (lf 138551888470140)) (node (node (lf 132503030849681) (lf 96766150443016) (lf 132503030849681) (lf 132503030849681)) (lf 567506335982895134) (lf 140204578824415) (lf 123158725263456)))) (node (node (node (node (lf 1597575) (lf 8264843990133075312664) (lf 1597575) (lf 1597575)) (node (lf 1999029) (lf 129751499767816) (lf 1999029) (lf 1999029)) (lf 8657838173) (lf 581033629217194048)) (node (node (lf 10403111059) (lf 900825489059872796) (lf 10403111059) (lf 10403111059)) (node (lf 17114325179) (lf 8707854071681992327180) (lf 17114325179) (lf 17114325179)) (lf 65977744916520) (lf 3391859)) (node (node (lf 122606352326811) (lf 9150548923247225389096) (lf 122606352326811) (lf 122606352326811)) (node (lf 876635) (lf 130857453863016) (lf 876635) (lf 876635)) (lf 69276682469422) (lf 878304193461829676)) (node (node (lf 12550791341) (lf 9298276008120105762874) (lf 12550791341) (lf 12550791341)) (node (lf 8120967193) (lf 130856782774366) (lf 8120967193) (lf 8120967193)) (lf 8389615723) (lf 1144037463741677664))) (node (node (node (lf 188423) (lf 9150395792063801491480) (lf 188423) (lf 188423)) (node (lf 3825541145) (lf 84671790792716) (lf 3825541145) (lf 3825541145)) (lf 7181492323) (lf 141304224555201)) (node (node (lf 1253401) (lf 1144046257217454108) (lf 1253401) (lf 1253401)) (node (lf 141300197695649) (lf 127553684439066) (lf 141300197695649) (lf 141300197695649)) (lf 136905372803241) (lf 107213927612460)) (node (node (lf 123705863954577) (lf 9298023798844391161900) (lf 123705863954577) (lf 123705863954577)) (node (lf 15906611405) (lf 8781532969282489057306) (lf 15906611405) (lf 15906611405)) (lf 141303419363561) (lf 954870335466537012)) (node (node (lf 129754184654988) (lf 131956697792612) (lf 129754184654988) (lf 129754184654988)) (node (lf 1810525) (lf 8781541999571487998020) (lf 1810525) (lf 1810525)) (lf 70926889492573) (lf 774704907478728732))) (node (node (node (lf 110511187435657) (lf 9150548914451132366872) (lf 110511187435657) (lf 110511187435657)) (node (lf 137451705688218) (lf 6493974566855176880140) (lf 137451705688218) (lf 137451705688218)) (lf 130307766132933) (lf 3375401)) (node (node (lf 981871590655615122) (lf 131954818400286) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 54981219098690) (lf 1900648) (lf 54981219098690) (lf 54981219098690)) (lf 1941739) (lf 878296495538143256)) (node (node (lf 8265006124671490523280) (lf 900822192135553076) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1744981) (lf 8560172043696106668064) (lf 1744981) (lf 1744981)) (lf 2056403) (lf 1035935129564659776)) (node (node (lf 26941189365801) (lf 1144046261780856928) (lf 26941189365801) (lf 26941189365801)) (node (lf 139103053717661) (lf 8560289170271767347292) (lf 139103053717661) (lf 139103053717661)) (lf 1153060609204256988) (lf 131953476108340))) (node (node (node (lf 918820095555379332) (lf 7084324429206577840156) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8389140509) (lf 8117360102938608271372) (lf 8389140509) (lf 8389140509)) (lf 13208364209916567142438) (lf 3375425)) (node (node (lf 88521223397517) (lf 1080962877890134056) (lf 88521223397517) (lf 88521223397517)) (node (lf 127007083520135) (lf 129755526299716) (lf 127007083520135) (lf 127007083520135)) (lf 139104396091621) (lf 954870333855924252)) (node (node (lf 10920940896786848227366) (lf 1144046258828066868) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 122609976631495) (lf 130853695766576) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845) (lf 1026937276360065108)) (node (node (lf 106114751766673) (lf 122054918258696) (lf 106114751766673) (lf 106114751766673)) (lf 140202699612375) (lf 1153061709118423230) (lf 138551888052348)))) (node (node (node (node (lf 873787397950718084) (lf 6641539518842936737816) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1515671) (lf 7305793433487435923464) (lf 1515671) (lf 1515671)) (lf 794657) (lf 141304359002337)) (node (node (lf 2080579607) (lf 1135017067730141212) (lf 2080579607) (lf 2080579607)) (node (lf 1581121) (lf 8781650055176219508748) (lf 1581121) (lf 1581121)) (lf 136905372803303) (lf 3375481)) (node (node (lf 999903581619609754) (lf 1080989266169593896) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1794253) (lf 96767358402586) (lf 1794253) (lf 1794253)) (lf 140203907735759) (lf 963877534184423468)) (node (node (lf 128655344124076) (lf 1117002671636545600) (lf 128655344124076) (lf 128655344124076)) (node (lf 6241869851) (lf 140753461313646) (lf 6241869851) (lf 6241869851)) (lf 16980599019) (lf 131956831969382))) (node (node (node (lf 11208302727) (lf 8486340027006813945880) (lf 11208302727) (lf 11208302727)) (node (lf 12416622761) (lf 107761535320076) (lf 12416622761) (lf 12416622761)) (lf 15504007331) (lf 141303419248833)) (node (node (lf 88520954929289) (lf 6862999530218191224862) (lf 88520954929289) (lf 88520954929289)) (node (lf 1153027620231119008) (lf 96767761055776) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8855486620552901755048) (lf 13423370384)) (node (node (lf 106113677893777) (lf 1080990365949673516) (lf 106113677893777) (lf 106113677893777)) (node (lf 14966972615) (lf 107762877497376) (lf 14966972615) (lf 14966972615)) (lf 132507057856689) (lf 1135014320561684532)) (node (node (lf 7449485359) (lf 138554572865660) (lf 7449485359) (lf 7449485359)) (node (lf 432396697558745116) (lf 8707863109667572662340) (lf 432396697558745116) (lf 432396697558745116)) (lf 141304224768237) (lf 131951999713310))) (node (node (node (lf 7379454313395251101828) (lf 1144046256949018648) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8389140539) (lf 8781370831999322030092) (lf 8389140539) (lf 8389140539)) (lf 1099008067021611234) (lf 3359023)) (node (node (lf 1286173) (lf 1080987066475216926) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 107763951239216) (lf 125908377215173) (lf 125908377215173)) (lf 1925347) (lf 954870333587488792)) (node (node (lf 6912548903) (lf 9150422829054728552500) (lf 6912548903) (lf 6912548903)) (node (lf 121510330785989) (lf 8781641058972081029152) (lf 121510330785989) (lf 121510330785989)) (lf 8121131109) (lf 1144021520621748288)) (node (node (lf 35187660800044) (lf 1144052859924365436) (lf 35187660800044) (lf 35187660800044)) (node (lf 9298167940976811278492) (lf 8707908159957497610334) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023595583) (lf 131953878761530))) (node (node (node (lf 245766) (lf 900818891990007836) (lf 245766) (lf 245766)) (node (lf 8388976669) (lf 9445525676248111906828) (lf 8388976669) (lf 8388976669)) (lf 128108608413863) (lf 3391845)) (node (node (lf 120957017759898) (lf 9150422822457658785832) (lf 120957017759898) (lf 120957017759898)) (node (lf 8486430125394151096454) (lf 122059079008326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127590573) (lf 1116999920441557020)) (node (node (lf 128104447402121) (lf 9298023806540972556346) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211594469526) (lf 129755526299716) (lf 118211594469526) (lf 118211594469526)) (lf 16443416757) (lf 1144030866671910996)) (node (node (lf 132504104607913) (lf 140746616209416) (lf 132504104607913) (lf 132504104607913)) (lf 9371954918371161129118) (lf 70927023841401) (lf 131956428898400))))))
set_option maxRecDepth 524288 in
private def p21136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0423e85289a3700cc03f4d198356325a68bc34105f933f60198048997700cc0404ca580d632460008080990b00ec639c37305e131660878c59000f001c03f4515898a06fc28a418188fa0bfa0bdc17b0302089a611c03b05e1305e1988c6090b7008c67e46a9866e308a1b2c51f06c91a96093885a8d430d0c648469d868632ea34dc57f06d11a661cb8c1685b30b1c16c42dd858e0b7216bc2c705ad0b6e16382da85e70b2417942f185920bc2349c341190919e61a18ca48cbb19e432e46918d421a42337c6a10cdd1a0634986808cf71a9433d46738d4a19ca33fc6a50cfd197e354865e8a9b1a742a646918d321532347c69b0a99133e34884ce8ce71a3c26742198ce60862338c671043119be337821898c300ac1744c4b8c763182622c35318e509361268c4a97d318a46224303859a0c0a17dc2cd05f519de1668be886ab0b3c1aa42e785960b9a180c2cd06010bf616682fc88830b4422042e585960b92176c2cb05d90bae16582ea85d30b2c17444b3896619da48ac2cb122934561ab83da9a2700640cc80da9a230d041974ced874e33b208ac5831005044e0c0817b022a044c1134d0f86360c941ed4d0d88a211642ad4d0b8bb61452680c08906723402159c2b319fd34262d181a099ff00f467f4d07855a07341054d0588d212fa681c089067203f4680c1af00f533e60428cf899ff00fc1134c9981120ce464c4cfd992a012411b8bf8983f0cc40448c1e99f70d0c1d1842507f533e619c80fd19ef00a403b4cf5804601a2679c331183d019607c85d680c7018c005806499e313740e4819c99df16f41e04415817610540964cd5806a3352676c3a50ab5061e0c382268ceb086433c8674997b137c65e4ceb8176030c3da4ce9859e0cba673cbf3034533963a9875f0c0a1d6a671c5a70bed33862de84ee99bf086c0634cdd81da291266cc28f19b2048266dc29504ad336610f82ba99af0a840ef4cd581760122669c4e10ab5328e6528ca28d131a843444cd189ba067a34bc34b0ab519ee34b854c8cab19ec32a4ccf998e156a666c35d03261fea027c2cb066232a2026c04f00020132665c223057513661b0835f09b1332614e85f6998f0b4426f832e998b138426f855a98d30e8c6344cc3865e136626d84d90ab533061508128997f0ebc06c4cbd82b6068a648c427192132ee2f883fe997317a42954cb785a2156a65ac3a3195132ce12382ba9963101c1e04caf89ba06dc0cf4cad89ba14aa655c4dd034600741974ca989ba0cba652c3a30bd23292653c3a3194b108c1ff4ca3884a0ce407e83a307fe0f6c1ef85ef194315dc2e74c9f81e20f0264ec4dd0345326e1d780d6993303f403b4c97804601aa64ac0230095324e29d852a992317a41ff4c8f80560182646c041060e0bfa645c5bd035a13ba644c2b1056e089a643c413083e2d6a642c47d060a0bfa641c64b0a421912640c41d0816104c5ed4c7f801a31f619d807c98230cdc6084c7b80be017412580c498f3057c5f34401866a01f21fec401064a0ff263bc327065a0fea63ac51f0a320cba639c0ad06f931c614b8c3498df168c2e74c6d8482084a635c21f0436048a634c42507bd319e163802705b13196013806a98c70a4415e4c6184921a9e25a85928d3f1a7c3534c5f849e300a62ec2910c520b0a62dc24d0b1931661d0810f019d315e09f82c098ab009c03444bb89760db2629c34b06fd31462518c4f82ca1222626c44f0ab5312e259858c90b70a14066823b013e216a624c5570ba1311e14d8528823f15d408f4c45848a0a440ff82bc97f305dc10c8bf90cad216e088821910b6194a621c59d0be5310611e8579042530fe0878aa88d3f1aa434f465b8d26196a61ec4fb0ba50ee61dc80cd156530ee2ba85d0987312b42a5411f89ee173a08ec11d0446047a61bc1fb0a951a2e349868a8d2b15cc121858c8c9b193434a854c8cd31a943344c358b5217da336c64d0cda0862342c6a90d0930ce20b8ad2986315b42c64c2f8afa0852616c5a90ab530ae2ce85f49853028c06345d78752035a2e9c5d70a9e174a613c0a9184b0d2c1be46778ade2142233c5750baa155422f42ab8aee1752140c281055608645fc867688c305a421f8486858b153c2ab8366819311842a884668187032410f80c285830b1410d82c09847172432583d9184309342b8859093b7269c4ed860313b9307e07e8c1d805a01da60dc57b08b9306631582910bed06461258190856b0ad4157822697e309140c8891d84420af248bc2490b2524560168bf090b71a8433742ff859a0bfa42bc02d066a01e21b6c24d0b250d9628c832f06a20fdc2d3837d044617da0c9c3650aa60db20c6c18d043a064a428c24d0b21213e427885110ae0e1442d4913849e164a488c24f0b21243e4878917123a0e14489490f921e24541c38910921f0e2c1c8890e909f305c4298387109d305e1c58391109930562b7858a98270724294434d869a156a608c4d7065d303e0d98504981b0eac2ad4c0b807630260df8080980f0ebc197416382c6062a602c0350095300e2b6858e9803061402f4bff8496062a5fec24705852fee10c866717f31aa43364bf7807602025fac0bf044d2fce14b85a904ad2fc619a82e897df148c5f6c16b09152fae0b28486830702a41be417d830605f41134be980860c0a5f3c43508e5) (ReplayFast.packedGroup 6 0xdec23e82f51c26233455b414f909e0f74434857b138615fc2b8836102a20ea41d389b505720adc14f832d064a14a40dc81cf029e33e47108189034a12f418a88c702cd053e42783dd10d215ec4e1857106c2054415c82b1056e053a0b3c32d064a14a40dc83a9119a239a0a7c32d064a14a41ee835702a20ea41d389b5029e0e941d181b70342059c1bd808f18422b6449f8e109c3f05d450b493f9c3e250449f848f1279387e0d48acc9c23291c6338af493870cb418f85330a0121a64278e111385204643483971021209e1cb882685bb0b7457a4e118a660cb418f850107ba0e941d38db906d1270e0a882b9065a0c944e18e110c5214bc0dc815107520e9c4da829f029e387c0478e21034a077c65d89ee9c430cb418f807d001e068270fc31f1b2a0cb4676815b036e068270ec15b19d938660ef8ae68087010c17f4e1182a2270c1d483a7136a0ac415b814f065a0c9429481b9039e38440b38e190341386e1d283689c3306940a882b9064a386433b8c889c33054470bc29f03be2fdc5704e158752077c58f4e1187520e9c4da82b9074a0e8c1968329188a0df40598ced02b6068400f8b3180de06da597c32d064a189431d85249387054415b884f07520e9c4da89c319d9273644d88d5019a26024e3c40b1359270e70589c1136f11e42c848e783be2cc2463c3a9118e23340ef8b2e919b260c44e80cd11ad231e1d488c7136e2aba463c3a3118e043c4db8af2918f239c4638265119926de22389b69383148c28e8640909f054419683250792171c31886210c6a14947088699909e1a644e0838d0712271a4e0c9c30726273234cc3950d320e3c4e041678652006400a800f016a059a709c90b136e12544de4e11874a0e8c676848106f5383e1d483a30162048c6a88e0d8532382e65e8cec9c13131418c4e078bd2324a702c10507f5380e1ce83188cbf05dc0e2865f0cad380601d82f287c7216c64b43dd87ba0c7c1f14dff9bf601a26dfc0291b7d37f62ed83ee9acb2fd46b2485b804600cc65d807f192a0124143809f03ae057442d4d65811635926fdc00100fd0bc601a82f09b7f0cec6df4df982be12440bc4df78bf217cc10d850b8a9e163a281c5030642142a2d0c59d07e230620b3c01f02ce089a2cfc59f0b420cba615c48f17cd30861848041030126ee19c80fd07b526e62598c2105d5214632486470ada21424dac28b04ad243630e829b0a4230aa484c51b0bf1241e4da890d1212123c48349b59372125424989b4937326ec24889b89beb13442834df38b3a17da658c39d196137c6044807a9bdf0e8c1a1832e9bdb354464e4deb8bb6275a335c65b0cd537a607c83a907b5379e07780689b2303f46c84de58752036a63bc5e9086631da6adc4571ab5378e2e4842907be0cb428044d389aa134c1b0835f0ab5083615c820c9bc3041c03f4ddb9bb60bca6efc5c907b137761cf83189bb71244602443b859a10ec21c801f06020bfc19f8c449bb3108c1ef4dd7867e309a661c2cd1985375619f82fe9ba7004c0304dd1875e04826e7c0251a593736268852a9ad3168c12b44e1867635a21d6c3ad09c1372e1d683ab1b71372601d807e9b170c2c6c543ed87da0dbc17e4dc786f231ea661c341198537160df80829b5b00a46d64dc3867203ec03b4dc18b520a5c2fa4dbf810e06d403c4dbd86960d9a6ddc3b3076236e6229845b0ab51386270832e9b6f041c68d4db581f636c26d9c0331b3936c60d7807c9b5f00b419a8dad810e06bc03c4dab81620e020c3c17f030d36a62ba845e9b4f0e8c6084da586a60dfa6d1c4091ab136861bb83549ae70b346b94d9f820a01fa6cec10b00fd13b626284ec980f13446034d9b817633f26ccc4dd180d06061a08180880f101c1de4d938676364a6cbc02d036610026cac029010a01da6c9c1b300f9364619d8089036a01ea6c7c47f060136360df8d888883056c2204d758ae635d26c5c33308ae3182109c5730425071e0e3819c9b13043c0414cdb8b46336a6c3c42907bd35e619b8d789b0b15fc10a4d838a8236062e485069aff0bcc0dc84690a5135f62d883bc9af70b2c199832e9af3141428485c90a9135de0d885049aeb090c2c74d7389a234426b8c4d7036206726b7c6870cfe112a674c5cb0b8633b4674855a9adb043c03f4d5389ae06c46a94d6b867600a40428d69836601e26b3c1b1030a14fc1034d35805634d26b2c17b00b5358e2e485009ac302240da8856809700cc02545fb852e16a42fd4c4d88aa3132347c439090d1a0622586810d1d357e34586709abb134429a85049ab7134429885049ab30e741df4bf581822fd26abc44305b50a4e14982569aab0ccc22d85090aee0bb26a9c3330a7e115c2824d35860e010402e46a18a6e1a842f48d349aa316b466d4d4f844e353605580af003d352e1b483e09a9316dc2784d47811206bc6a2800f00e935160d78cf09a8711f417d4c078686301a6a0c2e71a7f15ec22f4d3d8b6e13ba69dcc2705f9328e1a18ca29a73022469c4c1d866a307269cc1af10ad34de0198c089a6b0cb429241558572022c0aa4d338cf61a1a698c08b030a082a697c0271a5b0d7416c4d2b857214ec1054d2989de0c5c1e04d27875e1a82692c56f093610e422f4d23817e05ea690c02b00820c1c02f446d88da0bca68fc16f00950ace15682b29a3b)) (q (ReplayFast.packedGroup 6 0x28c00f4869831a2b342788b151c3e243a057c5c7110a17241d383a9065a0c7c1928869015e0bb2442c32d02c633b2434c5c70b920e9c1d4832d064a003c3238e0b033a2fcc64981b68c8f07240e881b704ae0682057c45f02b610e432385250a522fcc05746478a7618740db852f0342074412b405381560e941d4831f065233e405f802b0136191c17682e700a60c2c00f815b109e17242e3845e909f055c05583a707520f743f8880f027a21263258c830a6632ba323c3a9074a02ac05f809b005603040ab83a707920d843238645136a02ac0c78e0a8c8f0ca42f58e1d19fe007a024c0250091113e67c81b685bb073c0e8822682c711440b1415782ae02ac12785911c3a0e9c1d4832905ba03f467c80c71852088c05280a719da095c00f84791c422cbc037815285bb093c2c885371c3a0ea4196832505ba126c294852503922fcc0d08ced089e06da16ec32d02c633b20b2c5c91385058e23c844082af0ea41d185c70ae215bc1ee89c301be03f40b28163109201b40d58156831f073c0e88bf482cb02ac2e3857107ba04f409d8587049e0cb419281c90a7634ac323852902ca17ac5fa818e815f06840e481b6815702ac06f884f05ba02bc430c1ab00d9211e06f8c54815f213c16e81d5015e02ac0ab8846909f0ea405580fd01be0e8c424ca4518b228da16ec0af065a0ea405580fd079a037c0b182b9039214ec3238bf3033e069416e484781be01b20b1ca3d02c601b2407cbf3136a19123f8c2b90a76192a057c0af01560f341e58533138615bc325813f0f6a1fec1ca88028f83111c16d46998a6637d2057c32d015602bc70e81a1034a03f416ec0df00da28ea14ac44f19d9053e3f887c109261fd2057c3a9074e02ac1e68bf304ae26d43238645043614dc2c840ab8752053c6a880ab015e0e8c1d4814f18d60cb418f81a1033e38840ac815b0392062c29b8ced0b8e161c6fa8c83026a1f2c0a8c15102c706b40abc1a716e9054651e81a914d902ae05783a30752053c6358d5102a202ac2e383dd101e15c40ab8c830c9607cc64e853702c505461d183a9029e02bc6a88c6b063e003c64e81cf0392062c0c48d95036e17244e1844f109e33b2057c14f07520e8c19481510d3202bc14a81991a9a048a057c69902a2053c05585c705ba0f72055c3a907460ca47068123015e02ac7058195003d0b760a781510d320f2440783a907460c9442783610ae2270c322864b0bd614ec29b851b024606dc0588cf90cee0b72407c3a907460c7c194813505620ae403b8123015e02ac00f8195036e382c42789c28d3305440a783a907460cb41928d510342067c00a815b03a2048c0588ced0b8e0f741b08571138219dc641813500b60c3c42241518752053c196800f02a235440d04151801e053c1d48151039237b20a8c69902a2053c1d183a9001e212409180b1063e211c6f181b68d33054434c814f07460ea40078849024602c41928cf900de00b40ab8d51108e18843128c9d138219dc25e82dd862221120a8c1a5029e0e8c1d4800f1092048c058832d064a213c676880f0872054429b844f0a5206e40e481b700de385c0ab4151909e33b421c8325088605441d283a7065a21a429481c910c217246dc83dd06ae008416e48698a6614ec430c86101911a6619683250d32213c67684390a4a14cc29d88610a6e0322430c861005a00ac047486182ae0ae467981b6909f171c2bd83dc8d33053c1d183a9001e212409180b1065a0c7c19288470a56378c0e4884f07922cc40ab86310d31213e19683250a4a0e8c1d48c6b07ba19042b889b719d9212614c82951939211e29b853b0a66003c0a783a907460cb41928d51166232740ab81d10a3a18d431d81230cee11041ee8ced06c20c34422c845109e211c1c58848909f0e3c1c689b2908b26b44228397135d05461d183a9029e31ac1968329064a12340a883dd0b92171c6a88e0f1c1a048c11280af015633b4705815b101e072400f81a10316213c246831300560c32427c48d065a0c94598859102ae188431a85250872384a0a8c14f091a054442788611c350a060ed815d050121861e483a3075231ac1d2832d0652218443485910c8a17ac28d8e0b024630b405780ab02b61104171801e90d3192c32385910bd6087c091486183a2048c10f85911905213e0a883c9029e0e9c1d483a3065a0ca415882b9136a048c05780ab19da056c0d0801f1c3600b417189c3036d203e240867682a30f240a783a907460c942a883610af615c44e18d5102a20adc15882b90246089405880af05ea32bc4e080b1044a123433b830d0316241a17ac48d064a33e40c5831505fa12244834151875235444e1848d0746191432585eb0a36148429d8123195e087c1128cf903160c54483414f874e0ea41d1831f02a20ae44da884f07ba0d5c43483610af615c42bf89c3029e14dc17a880f110a21845794885912222c4442489191622244066899104fa256a458c44715b1224647188cb04ca230a442c8b1110a099444848618816273418a8d95195e06e46c4480f87522ae4557844705ad0bd61d483a316222adc17a810f01ce291c67c840b062a235217ac10f02cf21944308397101d053e42783dd10d215ec4e1857102a20ea41d389b505720ac415b83a5074619040a78523193a32bc00c801502b233e41138189016a) (q (ReplayFast.packedGroup 6 0x376270ac47d060538462de8e0f898a13ba694c1a90b7a03c46944e0d862e382e16b84e5077935be21a8d6f08e5012617883890091381618a87f29bdb009466a4de38bb214ba6efc39f1c11376e37487a51bab0e3c3c24b45888e2d1204bc097003d368e20c8ba699af06a466b4109821233026c7c42d136133060718cc099c306a467040e5873e03941df49278672249a6c2c0fb1aff0ea406c4cdf8672337a6bbc2a5025135461cf80e90781353618f832d0a0d351e19b850309e61422562c0f31589350e26b8d7696cf101420b8b669a5703bc6d1480d863620325edc40f08422f6a693c1a105260672691c583073134562a7855508c534462ed880682f7009c16d40a5811605ea03bc0a500ed1a861a186a0927f109c49f402f885200ba2f1c2830bc521262b0884882c7137c0b14cff822e349a63cc49118f10b7601682dc85030cd4140444189be1102677c0a918a509362b7824c901b0c9c28347eb90161fac306880c99bf0ea40e84cb7867e0b346d34cb5875203e41ef4c95851a074a649c4c50a25143e1ce84050a1e0fba623cc470a49127621c849d17d5320e1d1842507b511e6633847918a91006016840098f70c1c6304c5f8c5e317a024c035009105ee0bd805d1a46017a0bdc03f007a2fd40bd8062980300ac1858c0098db00740ce4c6b867e0cba1e3c3c7065d30a61ce83c0983706ac6324b39859e32da598c5710b152cbe26e853918252ade26b819c939b00ac18382e68a5b06940ce45278a5a0c9c29349c7815203124e1c57f18d9157e2af8495138308e42c2436d896e0db24dbc6310492300a4d9c56d0b1526be14d85f88bc7180c2ca85e2848715cc1214037806e00e433749ad851e0afa121c2430b21084e121821293330b34167819093231b1400f496984921894631495b8ae224424a6c16b03a524fe2f6811907fd24de489836d00c524ce15185bb0c2924be077806c925b077411881de9253069c544492781f601f2487c1a7120b03cc03648e780ba12e402d48e3806605d464a48d997e60ff246ac2cd1969234e195852e919b17042ad424184820842463c04100bd230e1b78302916300ec2364891882e16ec1e047f78b761fda442c01508c20bfa43bc04105fd21d619c80fb19ed21ce11f821090d303c4660484f80560baa424c22f041d203e142867488eb10d423a4681804a376c16d44cd898a133434047f189a20cdc6f78ce3065d1ab635685e28fbb00ec6bf8080819f0e7c07280ce8f7703c4204839d19dd19de01282d88c8f0c2c63043ed873a10246ce810b00620fb22e6c03b184601fc1b78e0489e70cdc19684f307c1148e01a82f28a3b06ac035447981be34521e6c0a918f50f2e2bb836686e702ec02642f58746108c6ef42e3808a363a16ec33505cd0ade0a2805701850a760738c58850300b4176424b83d606720e8c2cd1a21073e1a08d42832b091c15f419181520dfa0c7c2fd067e10c20b2c33105d9055e0fb82c082a30cc40a7c02b05d904ce0878d1a82630cc417240c7867203f403d40c1879e15dc2e640af87ea02ae14e85f8814f0dfc6ea837c814b09cc13c826712a901be037807710e6096443b407780de0974131892880df21d4493826f125d014e0298937125a0964499405380a624bc132892880a7097c1388926805f00bc2e3807700a617241d383a9065a06dc70e806e80ef0ea41968325039214ec7058bf30a5501be323819c80a733e405583a70752014c12b822319bd014e01783cd1a8e33e42e3805302ae02ac1d483a31c42382c0d281b9039e074403b806f0a461474676864908f2120414f8145191202a418880ae80df0e8c1d480ab005e171c70581d100ee0f3471081950372172402983a5065a0ca41928ced0882032429b85250c42054c03780a70136007c018808080ef0294091402f863e00bc42783cb015603040a2807700160e8c613832502ae0ea41d3880f001e32744e083030fe233e40dc8133053e38840d28053061e02be0578e150f7603343ee40c1863e02ac0ab87f1109e0f2c01783a9074e03046c2880f1c4206cc67c83a3184e014c19281250bfa192c3228c830a6e17ac28d8c9d197a06340648015001e056417a830300ee089c18a8131013a02bc58880c706e62534482899912d208ac140402f8182213c0ab805301560e9c1d4880f029e05942bd8e0b1c3a063c16e802f014d053e05581570fe20ea41d3880f1092051419283a3109e309c0298caf039e27040a7818f191219dc18787f2829f14dc0ab83a9074e203c3f88caf138202ac424814505620a7c0298caf039e2fd465781cf03220c540a78caf0372054470c40c182ae1fc405583a70752091c3258c830a6603044078cae81830c7c42783cb074602ac0ab82470c9614dc0608053062a0c941d281830c8a146c17d824b0a66320c44885511836241c1d383a9101e3274007807702622c4405780c706e6271a063c10f167102be46a88d90716234a029c0af00a60b8c0ab83c906c20e9c1d4832d19da11044e0886880a702bc1b083c900a6055c055888519060adc0638e1d014d2216057836102ae0f241d383a910d3203c70540af815e213e1ee80fd109d02be029815701560e941d1831f0b6217241e685c7110a02bc6a3802d00fa0bb40d28443030621a2448c3a9065a0c947058bf30a5d029e19480a3814e) (ReplayFast.packedGroup 6 0x169c6064a7d94fe16dc53e4dd1805231f2176c33305d922ae1c886ce90db1bd400f486b90d63744457486b915621ac247886c9157124c24a88aa91a70c8c4694f0b84722552784c1491c39321e19d8500940b102c64349e5940a039c4f24f0786360c7c1ff4f05863a0ca41ed4e578642395a781c31b05fd2ef671d82fd0682118208dc5bb0b722ef206ac0d502353bf677e87a49e032acc51b80eb14853746459849110e103566e880d49dff00740d14efd892a1c3a4dac5a313693b9e1c286c2925306a44944bad9dce069c0d68bac9dcf29e40d48a9c9d573aac7734efb8002367277cc5b11c1d3b5601d8ed49def162c60a856d0a0135160078d449deb042c6e24ef398e2149a668c1c919a13bc62d285f2908f0cdc1d185c9108d3bbe06f8d929b5710641e24b6989ae067a5abc5ad1a4d268e5b88ee114250be617c8b5692df25bc12c89a287e70fcc6d545598ab215541da4b4585a62d1417c8b68967f153c2aa84648703214410542f9968e111c59f40b3988a007c17c80b307013bb6110821b03113bae20c83c091ab0cfc46a4ee989a20d0c6bd4ebb86662732614c0010f8103760d1801901b925560ae81d702ed089e11f822684d309ec134895493bf0954614496184b609d4136896093b73aec4ed89df13553b9e0208307005634d402f8c27093a38ea75ac02b1d693b9601681b31b26215c07e80929d4b0ccc7524ee380560c1c02080609dc305d456b4ebb8bb23aea6c3c3371b0d2d9e20c8b669db3109476c4cf7810a33da116c56b04593b160138ace9b4b02c476240ad815a369276fc5a5065d3b764a989af13ad3b6e2bd83669803022c6004ed9874626ea76bc03b0bd20d0c76ac52508d20bca067c31900123672001c0cf0006366a703c3431c0d3b4e0d884d7066e360269dcc7b109e0c6c69d4ed18366142202ac02d00a93b3e2a08d4d8b9235346c34181860a0602766c17506e5117e2ac845e9d9714946238ce29d93037c1e24ec7864e1402612c5590aa20d9a021c04318493b161f98c249d8732443e04ec18b0626f214dc521053617d275fc00d0026017a3f6ce730fd939ee73d8a3e9d7b39cc57b4ebb93b63aec4efc60713bd3aee2ff89a893bf18344ef4eb983ce09147104eb783562db275acc7b060e010421d888c9b0f17246c34d59880a35626cac0f71b293ace2788eb188860a026bec2810a020d5c6be4eaf804a366a26fc02b18c20b9c2bd84de9d5b0d0c29785290bd2152a26ac4d5064e01044e68ea506960bf2635c3af059a31aa755c33f1d53010417f849d00bd137e26f845e9d4f045c0324e438686390a69fc079001e349a26cc4d90d3134a620c8d28911b31ec69f89cc85eb0cdc17a443f82d210fc244487d820e372243dc0851839163e124856f0c7a163a116c22d041d01de0d38b6c80df01bc03b888d10f6096c43e488d84da098444647e98bfe1fa2340c0350d013a966dc8c7a8d330b2c1988dee86a70cdc2e4869881370d4c056809a9d4706bc6f84ea18ae2163a74fc34319713a7626883371bdd33de19a80f719ed01561998457060a0ba2028c05500a2007a3edc33308ae14023e9c7d30fb609943f44e9b8372020274cc27104be257274bc1b303413a560118d9a9d270ce46d64e8186660c147404e91866e35ca747c07102053a360048e089cff03c473f4deb886237aa21ec43d090d3a2e6e083fe9d131f04523445581da01b214ac45505293a0e2a08e829d0f16c41e24cd580463352742c42303253a0e2e485029d03115c1724e398b6e38e273fc5bd0789360e193831b1b0539f621889d69cf70d7452140638482018a624c55318912ace07380f3156539ae013806905b60b6406f8e6a9cf303bc5834bdb88322f6a73bc3250636343c65083de9ceb03b44f54dd19ba2036a691c41d1a4539ce1ae8b0a9ce303b45644007820e001c0674e6f9cc62b5a736c2db05b239ae22183571a8d39a610e80c49ccf03b455e4e639cc639960138d2d15a5398e72e853f1c99398619b8d4d108f211c1ef4e4d866e132e0138e4c86b7159c1ad84ca9cbf009c07680689cbb38cc56c4e5b81e62c2a684cd091a4d21fe138887e9cb306c42834cb18b7632c272bc32d07c134162218d049cab05640d14e538b760f12728c48b0979393e18482fc9c9b355c6a14e4b866e350a6fec3a1021e37f215ac10b1b91065615a81949c3311a470c4e49870a308a723c2910a5539161a187dc8397072c7224c1389ba304a722c1cd044d390e2f48cad839232b2720c5b91c1d38fe23e81cf00861494623837d0aae17da71ec5b71c1d38ee02083009c7313142754e37888e2b5a71ac39d077938ce0d68c649c630c5c1de4e2f86ba2bf2669c7c115ad1f1e13887c68303150c1a0847d0302010c669817c8303150c0c04d3386360fea2cdc59b1a65231e1ab82d88b1304140a944c18612231a0c0c34108fa06042608043008a16241138cd3839a17ac2934b2f868211f45974cc9859a07442958def074e3322614c1a3197a334a204c409185138b607c8d7e899b15d423244cb89961332715c37f080538a65fa818700b5389e06488009c4b06a42de84f09c47061c5fa80629c1b0d7420982c71c1a380a710c28d0579387e2dc86149c3b18fc1604e1b852217e270cc1b90a4d012602486768a9b19d41a4854c9c2f373c5854dd98746)))) (q (q (ReplayFast.packedGroup 6 0x22ac4c8480f870e0e54370472d8de61d0c135875c8dcf041465346d98082393a352c02b063e0eac6308edb05cd137e19084de8d0f0ea4748466b87460b2c1b0835f199d19a60788cb087730ee407680f11485193e3188ea08beb104c4d845a5834e2bb22b4c941128a181449d451f811e1fca28ccc09000214720e7c305039d13f620b85b71c6234f2227c59d0ada186c2e74441848a07fc62e43f9892a3c2a1fbc1ed1c410f5e0a28cb287732b1451c42ab8436087410f8d64812f1cbc306872c807b00f404b4285846e05e4335822c849b18cc61e422980e2024210cc3d7055503460688cda841f113c2e941d3857a06c46374167849a140a08fc3a307bd02f608f864f0179047e0b08f10819b05145fe407384060a443148f3702ae25a462b814b028a04d479c80cd0b3a01cc08f816712b2223c13e898c82cf059c1cb881282cf0e5c10c882c823f257c44a827d132d01ce08f80cd0b4e080c14886291e6e2fa462b8157028a04d479c82bd045225a40b381d300e6386a0e9c59d0bde151c2a484e309f212340e9887110ca22bc445881b02be10d42b484410d06112a0e9c26b04c625e20b3c11f04060a443148be91e6e0af410e80cd0b4e16942ce855718ae055c0a281351e72087c0a5820f1c36059c1f2828507f2074c1dc83f704d6098c41c43f7902a0e2c40b43b987720e5c1fb4441813e203a1fbc38f11410ee61dc86a5072e0e3c46d43b982be05841cb88ee850b0fec19782cd06fd083e2d380738a42147c0398caa823f080c1488629057a087406685550b4e16941078c5702ae051409a8f39029625a408f85210a3e01cc142832e823f080c14886291e6e25a45f48c5702ae052c0a28135057a3ce410e80cd0aaa169c2d2820f107e167470d83e503a6047c462883511e90a163d0878d072e1b9a107c51b1212122c166833f065e059e27e8546819b080c14886291e6e2fa462b8157028a04d479c814b12d2033440c411f84c6099445a40cd84060a443148f3717d2315c0ab8145026a3ce414d85f500e617dc15e8229029625a4066816709f2047c61c898512ae083c409821984fa210a107c3971301059e2868167041e22fc46788cb18f21a1c3348848841f057c286820f131e21044a58c79013e0862107c15f0a1a083c04f8397130e252463c8219850e357a107c15f0a1a20f441586d918f20a1c63a868d07ee19d4050883a82cf209447d839711fd033610182910c523cdc5f48c5702ae051409a8f39053617d4039851b0bee0f9415e8229029625a40b38811043213e40668b3918ea110453f40cd8bee3ce414d85f500e613ec634812502ce146465f81a309f213ec0af850d07ca007463a83f7041e0ee40664219840618a41488f3712d22fa462b81570296051414d85f50bee0f9409a8f3902ce20440398218819b0334419421982be143465f834307ca0a4431482bd045204944b48f37197a32bc6558ca307ee29fc2e9820f077203344178831071620da066c285013e086432a8111019a22041c6888287730a141dc809f0432195408880cd04ca22a445c838b11450ee614283b90142086432a8111019a099440e43b990a6215440a857b07722132107c15f18f21a34407809f0142083c417407380e613f4657420f98f21a1c3348569041d204640f881104c621c2408c2631021207e433882311f223b40b086a482cf059c40f88c9072e23020b3c26302cd20662fa851b0bee0f9414d883f10322394410839711b9206640c8919104e248240cc8351032098c4594819910e098c40c4887910e0e5c45248878d4a05741cb8950906b251c4b98887106a0574352483f907e264c1cb89889e7316a46388bf30bea326c1d7801b18ea01cc27e81b69e6f08f415e4f35895a0c320b5c52502d614aa667c3ad199d122621f848905a2007a729c4d10a62149220dc41b1ca53cce4e989d50c1a268221dc331139a0d7c1b08c7b00820c1c01583a70876156a798c51b0c89059660a8b3102c900262628319001230226fac1a51cd5352e29a8df48b5b155c2a785ad1a953cbe10f821b02413cb66e58ee89e57069403545c5804a0b6a2dfc5bf0b8a2ce2794c31709d5101e1ce85b7080d32862cf8ca09e4f0ce403e451182c214445f34f25851e0482791c15d03b605da28bc5db1a16145c18b846907d60dbc71d4f21866a3ad2683c539030a022c683803e9e3f0fbc0dc85d90a55360e020830900c130460d88d8318213aae0158eaa86a30d441fb83b49e3b34242834f1b8c4a17d278cc1750095211e21188468907160c4914045808a120c17f43bf88260efa78bc1b91e2b06cc55b4d818a7a3602789c343182503160438f128147028c0624f1381fe307265cc39f01d2104c164831900da139c6a843d389a210b421983430a6632e21e3c3d3078d3a86124858c935b092431e8ea081b30afc4d6828b01b1353e14c8d4e9d1f05047474eb18696029a746cef11886141a711c185098124b61ab8eb080bb003406b403f80ba00fc01e8e2280bb017402f817f17e91f861e783628923124456b46ad804a012a01bc1bf0a2a302404181df125a16541418e8d07ce00dc35647d98fb209643f044db8d26002c18281cf0642136c17382e9069634324aac0250066020467e804b02ba08dc4aa807f0cae3c46143809f0cd93c3e5a7840516993c362d78b3894ff) (q (ReplayFast.packedGroup 6 0xdaa039c36d00e604f40f887530eb208ac12786a70e9908ae3ac86db04560e4c3a7422b8a5a1d320f8c13d06da01cc2b8809d0ebe21343a888fb0e9e0e2436d413d80e6027409e829105160a243a5857304ca1d0209ec13d00e6092415e41e398ca290a09ec09d115e1ea41568073049204f42858f1a827b0cac45f81e31dfe027445787a900e60ca4165801d0022005c191801b059a2fcc6388dc1022e304c67880d703ee07c409e805b0ed61294188407395ba08ac305809d06da01cc3af8753045a31c41f88751071e23ec36d422d86da01cc56e822b0c161d4c09c81410d7904e61b6872c80e72b74115860b013a007400880170036050c09c88a5106e2644039827f0e4104e656e860b0286037c194801b0272052c06b86d304d62fcc35d4143845a050c0a586b2845b0074008801700361bec09f8990845702741b6875b0f5a0a44115823d057a0db43ad8add045a0fdc41b422b86da1d6c39e822b04fa1bfa115c13f0d9d02761b68add0bb2027445288c9045617fc3ad834707ef052c367434795ba17fc160822d84061b3a115c09d0f5608ac116877d04820b0e1ca86ec845b02741b6875d15ba1764464822d04061b42116c5d915ba02741b6875d045615fc14488a5047a08b4161428986560ca41458f0c850b0b2c167869a845b052c368422b813a2b742ec88c9045608b425c8726845b2b7404e85d9045908ae04e8add0bb208ac116c81b0e4d08ae389809d0f561cfc2b0822f06da1d7456e85d911920b2c166848d04561e7439384a10f460c3c21a80471bf2195c32c86850cfe144463c844b0e5e143427181ed0a8d08ae04e8add0bb2232425687268173052c161409d95ba121404e82890ae21de46ba822b0e7e15ac48b858f091a02e43b7422b95ba027414485710ef2159424289170b1e12343b580b98976129456e87a70bb20c8c19585250b2a1e64387879f086a057c05c89990f0a0d1c326867d0b72112a05cc73b04561ba4116828515b6199c2ee80b90cd90a263d386010f2102762428c4b0ede1d1c3b38485189602740bbc5710ec1027656e8601090a092416782cd0eca245c246849f096e1da4384815f1aea1cd411581770ec60dfc4cc83f3013a1b74381822d05122fea0bbc22b02be2b74300876507ee19741c481770dba075478443f78d1a14441fb8728890b0db43ac88dd0e990db656e836d0bb2180c440883511ba1dba1b6c29f15ba0db43d7849110721eac307879d0a42123424784850ead14861b687af15ba124414f87ab046a183c3ce883d10720b2c166870b0a421bd404b868d0cba0c3425c8f230e211c2e1b687af15ba124443287ab109a1e2416582cf1b821d241c3877d0d36096439f46f590721434290851b012e1d5c0b08be68c1f2b7414f8491107a124456e829f10720b2c1668f3489230db4248876f0962206a248c36d09221e9a2b8c2cb059e15c2248c36d092212d43b7449186da1ebc30787a30ede12ec3ce84910e25183e24f84848a5b12d4598436d84ee14b456e860f0dea221c484836d0e361c2c3a3878a8e372b7448484b50ec91c2e385848509221e3237ac2770e3609d437a474789561e8238dc52d1aea09c439d46f584ee14b446e86f504ee14b446e87470e36233c35f474784ee14b446e81410d7d14b656e860d053e1bfc41c88651102097c3a385a9053614b43928867119e1b3a296c32b003a14b248ec3890ec50dae2bf836a91cb23943ac49198ada2122484c7a70c1e1e423cbc79719c923fe5f988b38652006c06d88b301ad2206440860d0c0e1eba47dc1470d7923e62bb82cb059e0d8a47ac26f0e7923be0f7819c91db1e4430887a48f2f23b43cb86070f2523b630886090f5923963d486090f211d9e3b388dd85960b3425a830c91b70e5436d484d859e0b3442648cf80e207ec048446585a20b2c23248cb87121be22b8c57106d123263d287a90bfe1e9a462c57706d123061958323051a391a45fc01d19e122e618e801100f207e416048b5865631b2445c31d0022222a459c3f518e122be0fc832b003a07b40ce448585a20b3424248ab8e461e6427487a691533bf43cc48a5914a22a43cb85ff0f2922a6302860b0f5d22963d587ad0c021e4a451c2cb059a0c3a450c4b50d7d22563d286e9072a1de2447cf010df9222e03e813f00f1221e44387af0c121e52443c60f0c061e5a432c8650f5618443ca4883870e1e023f0c5770fc122063d686030f5521c602d830e90cf050436748658c1a183c3c94855870e1d42242c51b0909214e10e891c909b0fc41bd48498b3a2ce2421ceb917d2234a420c2cb159d20fe16582cd00b20c4203bc07714c91c9e3b6876f0bfe1dc204bc0970e4d1c4638887128f430b44165856f08c51d5e3ab87a28e231c1c30687108eaf1e843068756907b1d343b6860d0edd20ee3d487a50c0e1d6241cc7a70f4a18343ac48378f221e9c30587a4906b1ea430187a69067169463248318eda20be1c58762905b1b741cb876c90570b3c16686cf072e0e2c35881910d85209e6328a708e331ccc38ac2650e85096e12d871904c21cca12dc25b04b21c52412ce9b0339208e01d8f1701012086788865702ed207e16582cd061e1afa40ec6bf10370b34165830c90331d7439f82590e91205e3b189990db920563ba877b10270b3c166839707161b7c0c887729023) (ReplayFast.packedGroup 6 0x4f42ce8329063a0b2c16785d506d20f6a0f2c13d089e04f422e801700b6079427b80590b3a016c19582d1003a0b342e785d30aee15d425e81b717de01c40d188ff1e09079656e801700b607dc146805b03ca0cac165801d059a0c3c045843307aa12464598ce6827b117418e84910a7e04f46a144f79146005a25dc05b09530b2c166849f80ae0c3a248c5d90b620cac18e82d1064616fc6748add18662b34151861488bb016c195801d08ba1874486819d091f13ec61b445d802e016c41f813d123222a456b43f983ca068a1c8c75d0e6609f437942bd8e3e1b5c1c4871c84870ca41678323059a38aa117c28d0c922b7205cc05b01720db2116c2d1059e0af2109cbef033907fe0f4819c83f30cac00e890d033907b668a853d167d04f62ba8848802f1dac09e801703da07e4311891906d907e600b81f90ec907b63a687650ee207b40fcc76d105a1d9416683910ec233bc41741ed8c122b74316876f04e2084c39a413d802e016c09e817703da0a4431080cd048621220f6c13d002e1d943b8876b0c6a2b7430289b70ed905de0bb805a83cf07ac116417783d605da09ec76f00e604f4314876a82ef08bc02d413d8ede01cc00b8765097620c431d876a802f1dac0bb801703f21dba00bc01d0022005c00d80730c7e1d341388735027a09dc436417782ee1db43b08387072a205a0bbc2cf059a18e40bb80730ede317c60186dd043e0dfc48e405b8d9a079c02d81ed0d7d016e0ff805a83db1b3416582cd061a004400b830f11ce26640f6438d91ea1bfa15ec5790ab508e6136871680bf12ec47c838c80b71b3402f8add00b618b424841ed8d9e1b041c386c280bf017c11c86bd03da1b12146c8ed0eb108e602d856d04721b12122c44b102a26641c88882848715dc2b6844a8473017c35e805b0c12212436941ed8c221b3a0b5cf010ded017e02d805f0c6a1b3202fc05b00be15dc42486d302d607b436241ff80b607e616582cf0fc107b602d82cb059e1f8402fc05f0d81025e2bb884880bf007400880170036017c04b899100b6167416882cf0ab615b4415409780b6017c2d086c30d9a079c1c386ce80bf1b4c366805b05a20b2c02f857509ee117425686be80bf025c0b586c503ce1b3c02f82cb059a1b1c35f849503da1ae40fc8511091e1b220fcc1ed0d72079c367805f0d8e1a3432e83f9072a1adc35881f91e1107b604b81e70d9e07b41468149072a1ac20f3c8dd0d7d05ae56e805b0c0a1b3c36688a107e9025e02d801d0022005c00d86370c62204202fc6b500be1b3402d81ff0c6a1afc25c854880bf1ad402d82d1059a017c62886351085017e35a832b0646025c0b5805f0a49025e4608097048a016c31082bc812f0cac1688323059a07fc0f38529189e017e25486be80b71b4404b849f0022005c40f805b00be1b344cc82390c7218ec25a82430aba3b9c39c82710ea5157624f8011002e207c02d805f0d9a08e425a895b0d8108e611c86ce891f12841864239893e004400b881f00be1b3416582cd1e6a0c3424684a1091e025c2fe86d10aba2704351865b0472207c02386c71bf21b222b0ca350b7a28a2296cc630139123e24f86b4829305245fe4485890a1c4a244c48f103105ae1958011002e0c8c00d82cd02d6122429245218e4609ec39d448f891e1c62127c24f0f0912963cd86e5071e1e0a24fc49f0d99112e40a844b072a0e4c3c9444b8dc6112c375438d871a1b8425286de871b1484252838d0ee914863c083930ee5142e31d862909ab12ec25bc4d5096e1e041cb878689ab1b8c375838b0dc112ee19482cf06460b341bd837f01620ffa25bc38f071a1e4a252c389070a1b8a24fc49f1039124600e8011002e006c248449f89721afa248c82b13210db61b680730eb90276039809d0f5d123e138825f0e61121638282710e0d0a26148828888cb15bc232444b8722204a21ac041177909a613a826887ef0ccc6ad43f58ada193a022c341008901ce2d8807286d7003c2704347867635f2001c10700050a6e1a08cc8848f0d0471f423d86421352115c3371d9d07c619b8d4c812f1b44039c09715ba07c4115883700e6080c11e4073812e01cc160423d803a004400b801b0d9e182c4c8422b847a025c039829b048e08ac16682cb061a0c3c02b88b9091a027442086d318ba0afe7378a3a853708f404b8073013a0afc14d82c0857f08ac11e809700e60b0422082cb0022005c166820310e10a6e10186d2847b08ac16582cd061e08f4374822b00ae1b3211ec23d013a1ea44268dd4849f0e3c374423d83e21e92117c32b003a08b60fb819c84571dac0f8809700e62b7411584410e4d08ae04e8771045a004400b809700e608ac123806101261afa116c8af012d07c604b8073013a09240f888dd0ee208ae62e82030d7d07c604b824900e6027415f82910f5104e60ae815f0e55025e2428add06da01cc3ad860b0ea610c41b68add0eb6182c3a981390e6608bc04e875f07e20fd43a887010e2a02841b6875b15ba20e404e875f05a20b3c2d48c2d1b820a6c286851b012e1d5c14381610ce21a2c61583870eaa15ec3a74139859e0b4404e836d0ebe08ac6168d750eb62b74305875303e204e2115c36d00e635d43ad8add0c161d4c0f88329063a15fc1f0843283e30db404e875f027a1d3c3ad884d10a904f616582cf07a2))) (q (ReplayFast.packedGroup 6 0x25c167801d0c8a10a41e8842301220dec252801101b5017e6ce8de11649004618e801100fa15fc04e805900360db42fe8197090a0e341c8855f046204e4351865b02f10076165805b00b2006c1b6853d0a860cac194831d003a0b3c31383df06d2153c2bf805f0122233c07d8d2680bf006c07c80fd17e6017a04bc073012e12b400b409780e602e404b80cd80b2006c1b680170c961e9425d884d049d02e6039805900360db404b8642813b006c02c848880e70b2c166830d002d006e00d80b900e6005c04e84bb0a15006e02c809d00360ca418e82cb019a0f7c0c940cd863a0cac02c801b029215ec280809d017201cc06686410522016c00e81570496016c09f805b059a0f5c09e8c53096d055e02d81f70519052600d80db85960b3c1b440cd8ae2006a05cc05901721eac3d380590492016c101863b0a5902e602c809d0f2a0b3c16680cd0f12064405c40cd813a01641c5879481730e5c376409d80360a1405c873b00b2006c00b805b0172027406681f70a41033602c801b135a005c166805b013a12ec0a5827d04f604f462980cd00b61bfc1148724819b0b2c0c983d101b61b5204ec2cb059a12ec4d682cf0f561bb41c78789109a0dec742809c8173016c0a582031c39006e02c801b052202e40bb80cd0c56052442680730f121eac1c786ec819b02e42258017056e016a05cc01b00b2016c195801d03ce1894039877d04920a4402d80b9019a055a0a1c1430f55055e37683930f29006e00d8059002e12ec04e863f0c7a22520a1c2c30ef9006e00b805b09520164194831d07b2006c225413d843e332a00dc059013a0b2c16688a3003604f42c3830c827b016404e88a30c7604f41248289057504f602c805b06560c740fb80870a0e11944558e5d14d9006e02d83290036021409f813501ae3c040b5814307261b52068c2cf059a091440a844b0f260e140c88786812f12c400b405f836e07e202cc05b002e025c068805900be2b743cb88e5096a055c34a848f03f1017e0688097002e016c4518057027a172402f413d81a2025c02c813d045e055c0f5832b003a068402d832b003a0fe415f41578b46055a09ec01703d6016c195801d03ca04f40fd807101ee34220f2c01701a2016c02b862d03dd01660f5805b00b2083c31a81e480b307ac02d813f002e01640fe8092841f016c0f5813f041e0754160863101a2025c00b809300b6015c26a420f83d6016c09f80d1012e005c19582d106460b340bb82c10c6216fc049820f057608741ed8b6f11523b547288ad6841f016c02b822f06520b3c19182cd04460a3c1ff8383096d07fe0718ab483f7016c16582cd0622150c04941eb81a20b2c16781eb118a3c120f7c09709a907ae00b805b05960b3424f80d1012e017a09ec05b05960b341888543011d036e1c786f881a303442bc821681ab016c25c883e81a3005c16582cd061e03541ea805b0282005c04b82d105960b3402c830d11f210cc21686330c5e034412185bf044a0f6c25e848b01b61de2068c05b01aa0f540a084331d1e18dc06881f881ab04f406a81eb0b461bbc28886f283d703542d1813d0aba1ccc131874281ab005c16582cd061e04f404b815701aa2b7441d81eb03de13ec0fc41ef82ae03540f580c1027a016c04b8add107607e40f781fb159907be00b805b00ae025c56e883b06560c8c0ea854b0a8e128429781b9041e07bc154874f11b61d6a0f7c2cd17ee2b0a06ac1eb027a025c31980d5167215dc2e3844f01b70cac19182cd1daa38ba06ac1eb002e0b2c16681ef044a088459c85c7061e18cc06d8097003607fc06a8243085907fe02d8085111d07be16882cd0916055c0f78575167107be31981ef002d07ae06d8097002e0cac1688323059a055c0f58add0c660a4c295825704422ce4245857503df016c16582cd061a0c3c02c84bc83d7055c09e809700b60cac00e883b03d607ec47741eb812e055c09e883b0bfa036c00b81eb052622d20f5c05b032e13ec11c40db827a025c00b805b0652006c06d80d70b4604dc0ab81eb032e084c0f781b3045a07fc56e883b0473123c2a384a111a508b600d801700b60ca406b8137012e04f406d85a303d6084c0ab809300ae093416683f31bb5084e0ab805b063a00440fd8db110762b7437e83b903ff171c59c41eb8652006c06d85a302ae016c06b813706560c74168801d00220b3403e81eb0c6607fc59c85750b8e067467883b903d22fb443584bd15ad07fe18e801100fa07be048805a83d704f404b8add0652006c06d85a302ae20ec02d80d7026e0c74008807d00b60cac00e819d03de02420abc56d167104f602d832b003a052c31b8157033a07ac16040978022025c2ce822d002e04f402d8059063a07fc04780931dda01f407b888b1ad207e20ffc05b065600740ff41f984b61d0c11c8730827b246404b813d07b607e422e832b05a20074166821309790f6e16882cb099907e604b81f883cb080c62b4097827a016c1958329063a00740f2861d121a07ec04b82bf0ba612441ed42bf80b60a3603881b683cb1174246805b051a01c40f282bf011d079602d828d027a167410c81e50c36187c2b28016851b079430d861f002e016c16582cd051a15dc187856580ae112a2aec5110dde0974398451184de0964378438d871a1d6a227c7370e8a09643a7428d8c3e) (q (ReplayFast.packedGroup 6 0x27ec1cf8457082630244fe84d10a620d1a1c8cad307220e5e55e800715550e4656983911556083e1cf820e87232b4c6e789ed1ad62b621c6cb7304622dda1c5c1b309ae0dac78e437b959e373c4f641e388320dea072c0e506ae078a1c4c41915b2111c19442d7888e0b5a1c2cc8517290c5e18b838486db105c1b6438588260d7470542cd859a2dea1c1c38306ae16f4759438388260dfe2de8e3119c10c76268831c86f70ca44968e7e86db16dc30a42d786ba0b5a194c5bd1e520ca215ac3310699013651d804d056a0da61918365990a2b521b1c4d11ac50d361d18256865f081c777812886470ce4125c4dd04950ad60268abd056a2b6c567802d0076302443e82b786722b346da8aaa856b0ce456d8c0b159a0ad40b0cc0b004a058215acdad13d9081e15082a515d901f6210840f17310136026807d1475074e15b840280fb2af40e9807d15b2081c20c8ad706160b741ab8e7e840f2b5c56c8abd00fa074c195832316da081c15a8b7c840f00ec6f08b21075e021c6d681af0636081a191c41906450cae6948abc86470d7473f407d83a62af403e8ad685530d0c12b8245069901f6585807d0551081e0c2803b040d0aa601d8b71010e06146ce8b8d1b5a06bc18d831f040f02040dc85cd040e150c219407d807636740ea8b8d00fa0d0c04081b909ba38043ee84690a6e14bc5c985d90552108470f41d395ae2af41918ad303a610645088a170b7a0cbc50c84c506550cbe01d8de114020cd41278c851429074e20c8ad9159e074c26285bd065739fc49684ea83a700ec5fb8d1b020a36746db832b065e2b6c5668ad50a720ebc1a182b703a50cbe178836f163e2ca459285390686074c63b87dc865707540498c1d01be0dcc0ed8414865316f464f4323957a37b44f64161807602040b08dc8859b0124509404d809a0b3c16642d1801a374a167cdbf14750b3656b804d059a0b3c1688322859731cc16543239aa62992168c04d0a7e0b3416782d3061e0b444f142cf95ae06d455e853f06462b3c016845708020bb428180df06ae0b3a191c53f05a60c3c4f682d1806a009468f82d0859b01341668dbf14850b4616d8d0505e50b360268b09059a354c5bd42cd957a37b44fa42c38686093416840f188860c42026cabd05860134166832314ca2b5c26885310fb616c420c80f1078210241cd8ee914d50c8e56b8abd09a214c4567802d08ae1f6c17685b106ae03c46d5404d85862b4c51d804d0646362c5738c0b1b162c5a191cadf18162be2026cad7157a2b3c016845705da0d5c4f684190176148c026839908d205bc2c084bd0a7a2b74078841a86230cec26b8c0e85870c4426882cd058634b40008c7315ae29ac18ec5311c890b0e56b8abd083213442988d2d06ba0b5c07882c2859b0c445218abd059a2af429884d1007636743ee834317190c4656682d598162b6a168c343181a08fa167c5b11b550b3619d803b1b3a21f45eb828516750b2e3ee834314d50b0e22182d51d0e321a15fc40f02122c8a15ec34304890aee0d88352856f17a421985cc85270d0c12b403d837e3292008c01100790a3e0088cce851b0044650428b80220f1a144c0111a9d028e00880a280a3004402840b3802202ca142c011180d09ee0088da684b700443f84257802232a2127c0111b310936008859e849700446f7424580220eb2121c01106c908fe008832e803f004400f423986ae0bb211acb6716c1018e43980628463004474e422f8a76390a116c36108b20a02114c5b909e107ee26881fa8427111c278420f81d616f40fec3c31c920f020fdc5331dad07e649c8071113907be5ab81a083d70e7420283c083cf135c78e41e5806a367c33c4169802205a46cc8bf283c70c4c16e41d3806a020470c852282c3148c0b08c0519fa08dc410419190b601aa0bcc2db05b2159c6b741778046069c035416d80220cd40b18ca9074e0e946768d0d06c20a020b5c1b307ed05a61a18cac82af15fc11f82148293004460841438b9239840d28c64827b350463041398af61a5a06dc357109d0356571835d15bd03463018607101103360088dc11d3a31c2058c631049215b414581d2813b00440b4816d003d025e0088ce31dbe17da039cab300d9016e1d186a480b33cc4325405782ea2dca01bc0371c1d006e0768017835a01b2008c84109ee004402d8057002d004602c82cf059a01cc00d836d012e02741bf858716720dec2f38323059602c4653836300221de41ae8ad2813b0044374805900e6006c1b680970b0e0b2c167878507120da43bc40978022016400d836d019a190a008c073002212d400b401185960b3400b830d00b6005c02c801b06da0ca418e82cf059a150c29e8011013a034425d837b012e024421683e100e20af406a80db0efa09d43a740db901e0e243c34097802e12ec02c801b06da016c0a08429012e035636f86eb070e1b8204bc09711961bda04bc05902860b2c00b82cd061e025c252805b010a03543bd838f0ee5035673983bb09d2078a068c01101a102e60128cfc813b004406883e50022016400d836d0a8614dc2468627084602741ae809700b2006c1b685fd0efa1d3c3bb877b0efe158c11a85850d3e178a04ec2cd15fa01f65868c0b15c500766fd82d880230b2c0c982cb002e0b3402d830f008e12ec02c801b06da150c250848d01aa) (ReplayFast.packedGroup 6 0xab415c8c130a4e0d0c61a404d806a013451d40738392359a026c0731cde0132039c07319aa2b5c567824f003601ce56783e315ae093c0268ad7157a054c4f681ad190a2b540c2830b01163afc039806d022e037c64d415395ae093c0268abd15ae06b46428ad5084a01ac036802113da037c185808b18020294159811902a505e60158d06809b013456640d581aa319a026c04918160134013851d17ee38040dd8178809b2b3402682d4849f27b4125cd8b15b10136026824b051a0134127824b1d6e3b14035424b990a0cc41258ad4851b2dfc642823116f9093e18b804d066200d4642824b14d50136569804d159908e60798cb0809b2b5c642804d051a08e41278b7d063a2dfa127c03509c60cf45be8cb9049e2c8211ccd8b01822b62086c4dd1d3d03060d58904809b0a3401d803505de01340868a7314f629dc6c5802b0616321453c8343082602046e48e010372041423486a114fa2bb426e852f018217c42f7803f06d2051c2e640c19c0211a4611836f06860c2c6c587dd0a5e17642f7861306d20e3c2e682d10182212a086c03514860a34286803505920d1c1aa8aa3150e0ccc0158c8515360a14529839f08260c6408685971e5a08e41de4355806a32141aa8a89063a2a121aac0351b16292206dcd4909fa110c06d434795ae38042348dc9020a308c01d808105de013401a8c85068d0b46185884f1a1a12bc168835486d30c7c1d58d0d0c8d0d1e20981b914d613741a186a10a5e29c42ec85b70c2618541c381d909f90a3614689ec8597037c67a428d87c60a3456b803b006a29b4268853105950c5e01a8a64851b27b402480230a3a2b32024ca3b006b0a341778067006a012402682cd807611b456d40759a8a36c201ac07501f600d2024c0491a0201d2024c049006a01d401d82cc85e3024c03d42cd81f606cc63f8d9f0bad0126024807519f20bbc033804d00762af46ce846d006a0ce456a824f15b50126166804913d90b3656c828d00ea00d407d8c1d012610040d2833906ca31a42d882d51c1e2baa146c36900e905861ef835f119901d603382ef00ea01340b08abd007611b401d8d9d006a2b6419d81e283cb2dd41428b7283c72b6c56c828515a9058603382ef00ea013455e816115a6138c1c48ace82c30cd403382ef00ea013401d846d016a2e4403a803b157a367401a824f171902d60f18abc80eb02d401a803b01ee02240d78df100ea0c840078824816b2b340f280b502c20a345694161808e058416641e5959a0b5401a81e519ee0cd405a828d049e3214513428d806a03dc20081a50705079656980b5159e039618b8ce0816b039401a80f7016a07946cb8ae883cb0a3417840b5816a07940b08ae285e3302c58c41e5981602d402380e506f62e42072c03501ee03940f282f1005a364c56c42f18d022b3a0f2c03503ca33dc4fd828d806a03dc6cb41e581ca13740f2848d006a03dc01d83471b2a02145fb82f3063606e423487dd0a5e37242a586290c4e16220f2c03501ee364c007882281cb00d407b80e5066a00b41278d930709039605a803501ee03945858dcf15ed03960238d9300422b5c1bd853101ca2dea0b0c04706f502d601a80b519ee00b407b8d9313f502d605a833b15b102d601a8d95016903966ab8310816b0dec4fa4035955621f405a8abd007600d42368dc918460414087836f06d900d605a8abd01fa0ce4751803b016a2af407e8cf901ca00d419c89ef03ca2bac0b08adf1ada100457281fd834a3be463441e5957a02d467c803513de03f407284e3067204cc5728ed9068607941468c6881cb21f405a8abd01ca307c67c80351dca2ba2072cabd006a02d40fe80b501fa00d419c80e51d462ba20fecaf71b222b7a01ac035157a21f45554035955607f4178836f006a02d46048dc9026604141b6cadb19f62b520fec0b519f20db401d8c091b92308c504810506de33ec0fe436d99f200ec6048dc9184635b4082836f13fa33ec4fb404980922b3a1a3caf70d02285a154c357005e26ea072c0b51b26003c01081b309ae342473640b5816a2b4a062c34304ae13740f740b5955602d4154834705de2af4033804d091a106406280e4868f0aa469c80b485530e44567420f8afa0a020fecc85140d04365fb8e01037610dc2398689099d02d61cb810d016905ae26e8ead15a90436086803b05e611a404081b91b92138c236848d05922aac0878ddd15aa130c7568ada821b00ec236848d0592308c5fb82f306de06e42348dc9020a2aac6ee8d6d09862b540868ead163104360d98f15033e003c1b58d930282236205ac03b07220b24086816b068e308c1b78e0108d22fdc0dc8dc9020a05ac271808500520b240fe820f1576137405a420f805202142718ddd09862b6c05acead068614bc5f985f10346395400c801517ea02d471441fd9b9207f41078ab483fb0e740878aaf10f616f406f81fc82d700ec1548c0902d62ba2154c03b1ad62bdc55c8b1516320cd46b6830b0c8e058c58982dd08b20aa20b5cadf1b162b9a086c03b059205ac4f6810d068f377c04081bf1559043601d82c9159a2aac56b8adb0102148c6ee81bd037611a421b84c91b9204cc2398105021a2b54346868b0d4219d43578add054e17941b6416b87220d1c56c816b1a6e2b320b5cacf15ae05ac56d4347807627c44fc89ef13d2))))) (q (q (q (ReplayFast.packedGroup 6 0xcec0d981ef1a7e003c04980fd1b25031619d8d73068208c42688535036a352c1a98ce909023b2a03ac03515a22b4c04b833b1ae601d41d582bd050a0e6c1a081b3018a003c63e80df01d60bcc56740f7804a3c62075c02d1b72071203ac05f13da025c03a81e5052901d604b833b0682134403a802d034e071420080df01d62e340e48c59164503ae03a8097034e215c268802d1aaa100402f80f7031a0a3404980eb042e050409f8ee103a6101456a41d391e6240413688e881ef025c2008341005a071419d84d11ac2072407f40eb96e603ac58f4075812e01d456b8acf004a3c645664075867635cc1cd81b500ea35746a580df0886074c2d880f7057617145bd42bb9dd62af2157c357009909763e288eb11fa01c4437826304ba09ac47b89031882249214ac33b1ae60d04268847d052a394c00a8bf31d2d079619d8d7307620ecc29881e4852b0d0423e8e530606169c1a8428d90ae100407b8092834f06cc04b4075867601d2065c5fd0855025e01a8ad114760d0415d84d1012e017c4f68ad705761a1c06581a704620aba0d3cad711c604cc58f4169834e2dca065c341192e069429a833719a205a4065425b821603b414640978a6211f47298c4709a20cdc11f825b052a025a15dc05f13da2b4c0f1c1e314750abe4718b7283c703cc67a41d99a5e2882070cf1f0105032e15d82ee80e73084157405f85a201cc16180cb0d0e0384118811d062236fc02f800105b6110c04b8207058201f40ec810702162c920ecc43111a1032e16880e11b7e143406581d907ca2b4c19d84e3000e078a0ecc2d503b20afc5c641d98832001c0ec8b2485ab2dc40038b1e81970b4416184d101c20cec0e880291b7e0d0414280cb171a103c16a40cb81c20cec06584e30a1a078c168841901c20cec16184d103a200a46df834105ab0e6c085808307de06e42ec8dcd0a660cba070c33d04620d54161833d0d0e0b541b1810701c10d8e59280ed021637fa16ac35505aa0b0c19e868700e62aa40738c5486ab0cf4118807305860cf43438a5514d6293c0718c5885ab0cf411882c3067a0d5416882d50d0e2df4590810b01c303846ff42d585860b5419e4355867a08c4161833d05a21a1c1aa82d501c629421aac68705aa294462c8a8485a301cc55e41cd9922379a0aacefb05b501ce6b5807305a22b3c51d812398ca069c566407380e60cf4118868718420d041778535012e10a42e482b90246192c10f856f0b21048e0458535012e10a42e482b9039a192c091856f122205521a3c1b9020a020a19eca3b1cca0c4218ec0f300d10c5e0d38b7086230b4456742f386ba0efa177c535036233446388cac80e700d403982d114822de401a8c6502a7069c5b740738116054c045807285a30b4416182d588763a42168c33305860c1c02089cd18f6345c22d8dbc859b309c164cee30316087c1be42c3806a2b42157c3071a6a34840228bfe81d703ac62c41cd839a17ac1578380856709c44df414f8666085c2bf845b029d0a9e19d81b3054e03dc03d42a786760e2a146c4111aed082619b82170afe172c1f041fb821630fa08cc1190d3907966268310838b0ccc2688d550a0a142429981c483b3042c43441d39a2a15641da855308c507266dd823e838b09342e8416b81e627d2088c9e901d22792066c1a708a902860d38c64812f0cdc2998362809b101471a4049800234b201ac035009100ee62380970a4900d61b280350076072429a84d11c8900ee02680cd1c0211bc2358bf71b920a1c20988b1006a075416481c50cc2199432a803b197237746a885970ce500ee0668bf71b920a1c61180a1082600ec64281c9076e0b24088812501de24bc0b5839b075e0c641e084e7164d05ae611836f1b9204141a181d28077321402688b10076033401a81d5172a32e46e4808118460bcc050828708de0714332865502d50726166804c819b321401a804d091a0bbc0ec80cd0a6a07240d881e5156e2e3421f8f1283cb0cdc2688535039206c46a18ab71a960d4c2ba843f02b60822066c04d1162138c5c88b97066e0e8c0d8814917ee308c0dc836f16d23724066810507fa109455e887d03c50766642804d116200ec01a81d503b207945c68b8f068613740e48dc90102381c61182f3050e2e4c1b8846908d611bc20e85830a5e07142ec86630c2616cc2da869083cb321472e81d915aa137434c8ace83b301344588c85006a00ec0ea8b91173637240408c2305e60414050828706de11bc0e286650caa05ac6f0836d157905ae00d8110806b0134146816b09c600d46978b6d066622c46428b7716e607940fd8b1f15da03a41cf8890806b05ac14683b7009a00d44588bf71846372470082b3037206ec0de80a108d2321456d84d1082634bc56a81fb06861f7429785d9054e0494497809107a6075c0ec87c308821f8a153c111159e194c1998285165619bc2c182a70c2d0ace07481a700d90a360b58c85009a22c4146838d16e10a362718c85009a22c401d8bf718460bcc0dc81bb037a0dd4234846b051a2e445c684d103f60d0c5c9852f083a160c2ec86130c2e076415381db18ca19d424b86830ac61132146c04d190a22c456d823115a905ae02688b1190a2b6c01d82f308d22fdc0dc848d02d5078e0f18aaa8413072466882c31de5054e29a81c9036233c46688209087e) (q (ReplayFast.packedGroup 6 0x168c12c898a8253017c06c80e9081a17f421885fd02f6077c2ec8275049207fc09440e981b2354c0b485db081a03a20dac0d9066617f402f8b31182a3bdc2c9858b02ca05441b682e5043e08742a9800b06260df421e830282f717f44eb8e1b188606d2074c5fd00be03a40bd8c43100e051c42f80cb042b172c1e7858b13920e544ee417b80be03a406c83330bfa086c12d817b0429096e1b88b311dee201c0a08e568437017c06580e8842b201c0a589da81d317f4074831d03fd077e2fe81de83ff17f43ff81f703bf0a140dac3711e6504a67508c3108b6140a06cc25b01b217f4025842103bd01de06c8077009617f4160820701221f9203bc04b01b201dc52d8b4f01422d5206cc21b042a06d403b804b0bfa096c09483a901f631fc2eb8f2f1c9630bc06c82a5113224d413c8964825336fc15281ff084204a41308107140d09866db8ab484b701dc0258ac6843701dc10d8cdd00ee2bcc62a8a448437085403b804b14b639345aa421580ee012c2fe80c5085e08546df821b036a0cec2fe82a51342096c4ea85bb160d096e49d8c4104c2168c61d8d428437012c03b8b5b16aa373c506421580ee291403b821515e6009c73c8068842b012c03b8a5b16b634bc5aa416781f60cdc6e882f081d317f410d89d7053e310c4d78f3302ce081203bc07701d20754206804b0bfa077e218823881e317f4217823881d303a42ed804b00ee10342fe805f086217f40df8edc81d3012c02f8aca80ef012c2fe805f01d201dc02f8aea80ef176c218807681d3077c19b840d009617f402f80e9036a3a346f58dbf042a2b2a074c1df01d2012c0784077881a17f403b40f1836217f4206805f1496176c19b80f083bf03a402585fd00be10bc0ef42398582081c4d041df881a17f40ef85db00ed077e5758b4903be36fc10acdb313f9077e3348a9881e33a3473e40e98096096c55e409781d22e3203bc21b13ae0a7c6218df71e6501d607981ea809708e402f807700962e5c6b58d3713ed012e03b816904da012c67c80fd037e34dc6e28d89020a0a8c0ef8a01034a025a025c04b00ee09b410a8cf9141e00940788074842b012c2fe807704da33e407e81690bb6103419d805f143a04cc59681b3054e085463f8317826e0192136c16900ee08e42ed840d037e34dc6c4833b12662c8c6ca8a128473012c566416980be2b6a03bc07714d6012c03b8b7d02d2319210dc9d71c36268210ac9d7188632d203bc05f0096085410d8acd14760cdc0df8c09194a342c00081a5098614146ab807684372ddc53780a11701085611c8215043629aa10ac04b047208542ed840d04da30240008317126629a218bc06b1a5e0c5a136cb711a5e298a10ac05f0113082c537404b80960224153404b809628ea0bdc1b11d19012e02f804b066e132c5be821502f62e0210acb7d1702176c2068a11004601a4035827f04e618520bdc5db011605ec403404b8096017c10a826c863b310c4eb426d82f629ac0458d1114dd0856025805f02f608545be821b804e0c745c64215811634445c0820b9a5e2e420bdc08b0bfa386c2f98c43135e34c42a7823518b6082a025c04b091a017c11c82c702f639bc4f18a6b14d2009470182d906b60b6a0bdce6f14dd012e10a829f00be0e1c11c8ad702f6278c5378a6b14d2009402582db0bb616ec24a861282f7319462a817b034a110c28185b10c2a03cc5c685db172108562fe805f070a08541368234842b0e142fe838700be0dd42fc85fb0be6310c10d854f1e6608540a081c486eb0e142fe837484732df45bd823914c90e1602f85fd06e20e1c4d985fd07090e265e08a2302662cda1c3c40d082e2e320c5c33300be08d44ed808f0bf23bc42f98221043614042ab85a70d1e062c6bd8345060e3b8c0c18e3a870b10ac142438393ae237c1f489ca8703134c1e483451af509864c5826112d9099e13388791256098c4984267870209e4133895c8703224c130888884db310c136437b851603ae075837b0c2218244ee437b81d626ac30289a686eb320421580ea84d71f143f281db0f9d07160e2826a84cb1f7c40282650fad0ace4ce82b312d509c6138880486e317e42f9821b0a9e16321b6c31b1d8d09c63f282710fad0a461488df28223019c08841e7866e079a1b4cee114310d962ab89de857f17f415f4179861605e2196c3371b0107be19681ee86c70eac6d04355888e25521a9c3310cd50d4602f8d7885bf0b7c75542f9968a0be211ec30704790cf62a885550ba10cbe1ea842e862302443ff426b93522264135897c85e72a3c7378bb4827f04fc0a583de85df230c1f540c5857e031216ac1fb16aa041c59a42d1808201145fa806084eb274c13a89d4857f10845b3840d16b50aee787840f1b450a5640188070bfe2012142c9d713aa180c4d042758bfe275a136c7e51006181c40342698f921f1c3e6425f8f721ef413a87b6846b2014401860d0fc9026e04d801e846331945dd41e5913e21fc44b40d18fd603443f487e683a70a8c4d041c9839225bc4c641c9839209c4132897a8393256412f8962838b3a644ba82591329069e3e987d904be09c43e840eb93ae274c30389a080a703ac029826912ce09844bf40eb853e258402940c597b608d204bcc7f00c9017e02f82c280eb0b6c5b6405f89a2025c03a80c500be0cec6b98cdf074e) (ReplayFast.packedGroup 6 0x4dc0a5840110de20a445d8903034a08cc0ee8a13026606ec07a8f110ca1055e712892d06fd01b6036816b02ae058a0b5c1a902d502c675480b082d70c1c0ec4157806a2b4404e80959842146456d406d82ae01b44f08a39012a33aa036c1571a3206ac73a806c82c3136c123415782ae29340ab8d1913fd055e0ab8035042a05845204163806a29020b0c0351a3227ca0abc02f02ae10a4205816082af00bc0ab8a4302ae27840ab808f148e05d40d481e10f8a21cc2de87d704de07aa0b0c08f0ffd057e20589b082af06ac64b815182d601b2093c041069e0d2c21a801e81ef0c6c4e640e991ee21bc13e84f081a70214062409d860e01040158eb506360bf46468c45013a03a41a580d3109d03a60c182c881a7154c22f40c5866a273463d807305bd02ce06287fe812f0c2c0308ee3012e309c36c8e3b0636126c323409780562734175831b1a4a3232030c041061612cc2538f030c8d015e4e1815700c100be572802f012e02cc02b8bdf177e03dc51840578166025c0178ad700ae049a059cb130166025c017818d15ae015c4858313121600b419a81a904ba23ac0cd8197033223c406681bf172d03361a081d10a5614a45f982f701a6007a059c097005e2c440478162812f0334017809701662c4c042812916f902ce58980e9012f00bc0af802f172a00ac0ef8041060e3ad418d831f191a0bf40598a6b0356218449c80df1a262c941988096819b2c4c0668b42824f03240c6817b123d03360668151005e0584064841f02f620044e78431035224f403888ad0542269466c863711c22764093827d10ba09044b8417b888e2df20b0c02f16210546066802f02c205420b1c18d00ae1f120b0cac702be00b4049817b1b8604743df81071d9a281a02bc0571429057e19a8eb503bd05460668035005e2f2c7908a2f16c63b841b940cd9626033407441299c6e389a074ca4518362bca066c0e9005e04a40668b6311c62832094ca5b15363b344f340e98252077c183809101d20cc40b18c16825302440ef802b00820c1c69a83cd1a2d02c6613884e805f2b94017815f03ee02c45f18bbf085204a467c8a311a6e19dc1548be082532a740138bad00d502c60af81f7016233e40ef8129142a051669b8b9682530ce41a08075173102c6017815f03ee02c4047816115422a144f38429017200943ff839305b102c60a88c21148a06ac6328519178100be589803502be07dc09480fd045a33cc20081a5005e0c1448a82dd03f22e6422883050852085c4b5827d04c609bc4df8983133a1704058814502722112017ccf917a228940198c09005e2f3a0ecc1b71271057e58981ff03b207dc0af8b8d142a373c5be421b800230220afc08502be00d45e28ccd176507fe0ec81df060a2e3448a84431c49010e182847d0682010c0e741d983fe076454e8bd91462008c10d8d2d177d086e01a8215179907660ff812903b22a545428dcf13cd07660d58231192e0762094c12903fe0856182851e825307fc01a812883ff2e540ef8c2114d614645cb41f795ca2c4c56381df03ee024c06187b5017627da0fbc1a9184200dc5cb41df806a2bfa0e9c049181107160df8c92836b024c0bdc42d140a1ffa0b6c6471842058e16f89cc82c306ac6328c971441057e18487f282a300d45d98c1b151904a65468d19144903a62168a05062100be07e8429045a0cc40b1816d005e058468740cb910a02ca05ec34100eb00bc12b40558bfa04a402a843100be310c03a85db100e05040a588b71356032c2e5821704de25da03ac03501b204a402a80bd00be01d41e78e81171101d62fe842b00ab10343ff805f0bfa04a462180d9017a115c074807502a201541c0828082a3362c0474075806a10344eb85db08ae16c402f807500aa0a041578bc880eb017c20689d70bb600d42d885fd189205445498075179105461e58e80826b0ccc63d82df1d7502f609480d90bfa02f409a815109fe215c2008141065d054601682ed079e10aa09ac0bd0bfa10c405e805f0bfa04a462181350bb6201c0a3885f042a10aa09ac0bd006a017c2fe812901b204d40a880cb0b960f3c2c58ebb022a2f4a0a8c135017a017c2fe812901d2032c2e5858b022a06345d883690f8904d605e805f0bfa04a462180d9029604d40af85cb079e162c0a88ebb09ea0d141bd415f8bfa10ac05e413581d2023a05ec05f081a05ec2ed85fd01d202f411c82c103a62d4a05ec05f081a05ec2ed87ff0bfa04a462180bd0b96162c07581350706237c622810f00ca2aea05ec05f081a03a409485fd188600d43ff817b0bb604942ef833d02be011c4d989d301d604d40a28853192a237c42c848712a6027c11d80bd13a1057e2fe89b313a603ac09a814510a62fc446f8859090e246c04f823b13a2124c0af8d5f08ed04a606c8129081a17f402f81df0862017c06c840d03be17f40da802d019633cc07e8165029607dc2fd85f30a9e085c0e241b580be036420680e903be17f406581b503ee386c0c541f793b6052c14a41df8bfa27540bd81df0bfe245c4e9412989ae1f6a074c0d91aa603a420685fd00be04a42ed843102f504a607485fd00be04a46218431081a07dc0ff89d30b062b5a0ffc5cb0bfa162a0fbc40d0ffe16c42fe81ff01d607dc49d8c4112da2e4413c81ea83ff0cf462486950ada0fd42ad896d1342))) (q (ReplayFast.packedGroup 6 0x4dc58d833f060e323402d8119127e253410a8b18807b0434058803d02c6293419f830700b624fc08c80c1067e32344a68307042a0cfc0f58a98807b043401e80b081830c1c21385f4807b00f4071833f060e016c06081f90a322c720fcc04f161d00f601e80c103f1061e23f818717ea3b8a0fcc33f060e00ac08c851903fe2c3201ec035018206ac57e833103f200f458141f9868601d2086c10d1492028457b410d821a293460d8afa821b02c4109821f021a07e45414215837e253a0fcc03515020cfc10a8a8b0a2a37142ec86e6821b290c1d18163067e24fc0b1833f008204347618a47061230840fc82fe821b06e40df810d1495087e60d8ace842b0d0c2f4867909ba0d1c29542138162084c58d83b71d7a064c213821e8427084c5268d2f15f5084e05882150182084a10fc4131389084e19f842704260ebc08b8cff07fe176428a8a4a84270edc0808f010425085601a80c11481084e20988a683ef104c3ff409b85fa221404d403f8612130401f88770bda0ac425386488233109c18381f7008a2fd402d811883ff0cc41a982e683f325344a741f7984217a40208427060e3b8c68b804510a20de464441eb86620d4c4e6406180c226e20e8c3a3022e3a9c65a80ad1a6502c603680b1034702141534197826a065c0b640b1816201b40d183330056017c1618307139a010409a8057032e2e6420589b102960f3c15941a380da02c401a816d15a1065e21d83331b1610a42e48d87027e04ec3548ee282db0ccc0158d8b060e273463d845b024e0d9a0b5c225059902c60588a3d016228fc058806d00be29c40b58a6b0b920cdc2148cb51496363451b416b80da02c402f8a4b02bf074c5214143806a34b45d240e3806a2c12058c06d0162038c5be8b83066e10a42e48cb5053a2c82077c4290285038e0368c65034a39ac2e485a4816300bc732890f15e101ee0798af080db0024566400581de24bc03481eb09ce001201dcd3500820c1c0158c2102da0c6c05882fc805f2b7c6978ae2802300d4570400980da004457b8011001201b4071803b005e01ea08ec93b00e21ffa03dc09300f6057a017c06d00222e0c0b5806d01c600440178009007600d419c811d032e34dc1c44197817a2de208ec429006a287c50180bd07420474511416b80da00445c1800900760ce42148cb50b6201b40718011006a06a40b5817b017a05d669b8b8082d7287c70780bd14450476205878f1c11038e01a8009007633e419c801100da00bc0d4816b023a0b540af88bd00e2218c071817519f2102c6e28b5919822cda0bac4dd18420d040e880c90736238417c840f01c1038e55e80e3166505ae01d8009002201b4017803502d603a45c0416b89ba337c577403b80220024036802f0076065a0afc11d05aa1efa090c1ab14c900ee0db81a9081624ec2148b82803f04cc593401195b200240ba802f0022048401a8339003e057c5c5803b143634dc5cf403b868211f426e803a82bf38dc2e28a1a8243024c090816a803f00bc036800902ea0044214801f067202f44f680999a6e2b6a00fc30f02bd0046036800902ea0ce401a8011005e33e45a5810b1dea367400087c1010606e400f82c318422c7200fc0c91c6e2f545f288e109ba0a6a008c02f001205d400f8d9d0002334c00f810b03ee33e416183090022047446b401f99f22af2008c309008200a467c83a901f6249c689801f0022311404c86d905c638ec193847b03f236140d18f2f051107e6610825504a217ec2ad81870b0e171c6c183d70c8507de67c887502d505d60ba81978122060a0c4c213148d05d601781750011060e0db81a90f9505d60db81a9104e06a4214840b12750486049807b8672370c07d800d00f637942eb8f2f024208940c48cd902e904860908f251dda0a641354175832e09aa004c00915b1013618481930fd90026036818316f60cac0178035030601b40ba804d16f200bc1ce800900da07dc5c0839d080a137468e847d068206e429280810bb200c417741f7873a0024202818d1702032426e817b068228447708033123e246c3868081063206e4272852b1706187c492404d873a02143658319001201340bd8c2115f1013626384c9080a1ffc064880109ca201402685d30c3e18dc2b388070fca0a0c1ac85e10cf61aaa0eec3411c2907666148d9c8307060c56941b58ba620120bdc03515dd05d60bd8a4302ea060e706802e82f7306c0bac06d159d03a60748008826f00d4580406d80da2b62066c4290ffd0316202840f16b901b616180cd00da0cd401780c518f6273404284430af605d421d835f013a308420581371dea00b466b810903722aec68680fb124e344c1b24137826e2b2a0bac06d019a03140428307005e363c202840f1681033606682c281eb00d45c24005800a380a066c0cd01ea01b4017802d0126370c0b5c1fb023a1efa066c06d01ea03f420081a5019a0c1448a82dd0886010c0a3c4ed15b5033603680f5066a00bc0c6840b019a3b8450d8429017a1e3c1b48e0901d314541f38dc4819b03f420081a5005a0cd448d886f03c2077421481b904ba03a413b819b033203347078b9e81d303f420081a5122a0b742218361042e03a207ac1b500da00bc07a8305122a0b7422180430816055c5c88137835213b207ac12500ce063420581571346246c3e28141028e) (q (ReplayFast.packedGroup 6 0x346c0408e09046e13bc143809f038216642a6400b86621a4c182800b05ce13640214003959a000c4f640f78816289a079c21706c2083a076c0351b6e2ac2011c1a509d9000e0118003159e2b4c076802d1b6e0ada076c02d19322af2009c2dd066a03ec6c2811f1bb237946d28013031d039e5228133146d039652981331535038e19888d4811317242a080a680472b3c16180030046022451d8ad3196e3a545a38331067e0d4c1658c82801b0c14198833f06a609141738131001a0d8c68640db867e09ec52440238006008c044c0891475035652280331b3a28e2046ce6719e901f60fd8d1a804701f451d802300d2039c555407d81aa023451d80db00fa39c467a407d940a0ea40a4807d169610345a140db804601a47388c97004601a406d83a90292037c218820904f21f5206dc0ed1681034e13980d281ab2b646a981b115a603e41158a3b004601a464b8ad704e609fc069c0ad15b9033e05d8abe8007000c56640b590ae10040a0812f058a0d9c09c83ab07f502c6202839d016102ce3f783f10a5d02c604083eb0372378a03fc03513e5000e00189ec802f03cc00b406f821601fc03740a789ae396203fc50f0105000e56782c303c6000c69c80b4800734e456c8335035e135c0018c6b157a36cc56a40038066027403f81fb1686000c592409d805a135c6aa8335067e35ec12283ab03de056c2ad4095866a093410c8467050102260d68c96810b021429c8343060a073c23e837906ee136c2928c470bde05f468684be810b14e4182818102c101ee2dd82a5015901e6182891508a20b7419a81cf00860af409c406f873a033a030c4d718d5016e0d88b6880a700f421780b2809b17f429b806c80230b0c029802f058601340b6802f060e00ac00885450a8e014477180bf00b212640c38c7b05d60c6c18f86d9127e309a02cc3070082323471d8eb101ed013601782c30022017c6108341007a323428d8341191a120402083071a2e011461080d3005602740db888d084e33fc02d83791e0e040449f8c8905a2089c026806f19b6016202ac33f0489014e017830700820044198843b182e27341b0835f00aa0b7c030803d0a8a10a42e48d8709f2114c0a7813f0276014c6478c2d009a1912030c331139a0d7c1838c170082014424c8ee31c7602fc0534055805e0cc44e6835f06c210ec6614051894612bc646831b18f500be5668acf005e048c025ccf9147500be025808500521384567804b00aa01040428029002200bc61083090982239c2a3817f094602fc43b8e3b06360cfc0538079188a32242a9855710e601442ea8199034d00be569802f15b101560bd804b010a00a427080f5006a0394580404b959e2b4c6978a3a807b152c02f8548805f38dc7124011805e17f401e801100c2012c0158d8b06663aec1838c7b08b6022421d816506be01ec02a8ec117550226058804b802200f4017804b067e09ec01e81a300c2298c0308adf01aa0186008803d01b632dc01785fd0112004401e8d8b01b6018475d835f0876017c09a80d3012a170c75240db811202c6008816d0079025619985fd027e062a044c011007a00bc025833f04f600f40d1803d00be022404a815f147d02567328ace811302245c04011802200f402f80350346299c01a8b89037e054c652407b867e0a3a01ec03d15b101861838913009a3b8a01ec02f01622b3401e802f00f601840d4833118f6110c114406180c2058a03dc061005e00f453485b702c60c1c04a8c2114de01ec0e2833f08d221da04ac5fd15ae160c4de89b3137d018601e806106620b0c04a8eb480c300bc01e81ab058601041838061083a32940dc81bf1722345c610834109ba14ac04e83f11361018601e82c3060e00bc0d580da809b00ac030403d805e00f40718117005e00f467c80850bfa04dc0268b8f06ba1fec56b8b310229045e01e80b1005d038e67c80850bfa046c0da40b199f202142fe85d30b72201201ecacd007a2bdc01e80a1149101ee5358a6f081a00fe0df8516807b01ec01f8929007901ee01f892900f600ba056c41d0b06186203dc5b90546107427881e10c32125457a403f80f606a401ec02f0b7202b42dc82a30bfa06dc0c1803f128624d401e89b70522052c2b440ad805e17f42e981b7128501ee01781a918ca16e40c4403f836e060c4a18935188226d462b8266807b10941d480f9022e35fc01e8c21067e3a2a01ec0f9022e35fc75383a9084a074405685a31cee0fea017c02f007a034c07180b1005e00f40698035084e021442b81a510f633e408e8413170900f6017803d010a0a9c67c8085161e174c58d85bd100900f60178085054e02c4213802f010a00a401e833f007e02c40178cf9084e021403d81f716f501ee0178cf9032602143fd81291ce500f60178cf9010a064c01a8aef006a38bc3fd402f816200f4017807b066600d45c5833f18f6372c11e8d7a80f7293402f807b067e09ec5768119037e1694652411997ba34bc5e1407b806a20cc5dc402f807a017c017819700f60042017c07b007a02c408c833f147a09ec0174119806a29d45d08027108e050a03dc03d00be01ec0cb82c2818300d4581407b816200f402f807b147e292c060810d84360b62060c35705ea39ea03dc03d00be028457c81bf1812329400081a500d2037c0f8807a807b2b34058810d007a) (ReplayFast.packedGroup 6 0x245416e844300ca010c01880fd080206940a38014806300c4007800303aa005404980c310ae30740d283d1081613b401987b280cb0c1416e80230086013e07b807d172100c600781450005008e0118065009e003403c804f004601940e78693006211f4007800303aa023c19f830500d213745348081082606e40594079804601a407b8a6e804701e401183a3009e0cfc19c823f09ba026203cc04f001a008e027802300f2007a011c0230133003c0ba80028047013c19f802d066a0c1417382e908a2116404c8443002a01f45c8802301690266016804f060a0cd41748451067e0b9c007800303aa024c02a805d82720bec24c87f2809f01a40078003006a013c08e800f006a2de402e8339009e0054060809901fa07f42004099801e000c01681d5157a024c6e180ec80bb013c0078003006a017401a807d1709013e04c83a3068602740278064813b0c8c04cc069006a2904007803501ea2de403ec41300ef00540078157000501a600a800f1a32000a032c00f000600540908c9714c9005601a8065002a27ca032c015026e005407b811a80bb34dc5db4015802a27b2019c0bb1595009605e803c802b2b6400a800f000607540d9805f003e0a3404e8ad5006604cc6048b28803f003c567401983aa3b840c687c4802b005400780031476238c56b4015801e000c0ea808f00322bdc0198177002a2a7469b8aa5068211f426e800b039e2a5c1b780b0802b05dc182800d152e34dc552847d09ba00542e987f7154d006602f8098802b0d0c06d400f93da01a4007801903aa00540498077003e019468d810500ba01f40128d9b1685017607d83a900ba370a032c3a30672019200fc0d901aa036401286770066045404086ad0172076c68d8105023e19e46cd8393072a007c5304077802a00946968116802b006433b80251e3200cc00781d500d201dc356808103b6046404f8015017200d456d80d195ae2e1c0268393072a2e2c00fc5b90c31005601980810372009416d8adb003e0d0419c84dd017a38dc68e847d0a5e31c41218c9d002a077200fc4dd172a337c00f409f82320064007807701b201a40b180d903aa292c1a0812f08fa013468d8105006602040dc84dd0a5e31c471680e680ef006433b8357004a0b6c78c803303aa00d403482d301a2147404084450d5a02e40dd81bd02e6346c082809f0232109476c808f02c6292c33c807701de357c23840d1803219dc1ab800f006a00940688d2d178e3b6406c8a9081a3006433b802505b6159c1ab8f1903aa01a400782d301a2109476c808f01ca1ab405c81711ade346c08280ef0cf201da077c47d07261ff2072c0d9154903460078e16818f0ce412b406980d200e400780f713f500e60df8ec3006a0b1c6048e091926000401c82db05b21454224844508ea0d242cd400f806a003c07289f2801f017c00780e513f9003e0988129001e01a40ea809301ca017c16984d7196e06cc091836b02ce06840f38d271a1217ec68a81ed09560b040688a1a801f04a409880fd06760b4c26b81b31b26031c63f8021001e04ec46380ee827706846938d090b5904c603480e503a627d2094c0e513c20284034411d9a6e2a4a08dc03500be2c0a072c0e5023600640ea8025023a024c16d844302470cdc26b81b306d6048c0b38d088247135c768411d81ca046c01282d906ae03f419b84d70366364c06381291cd9039607b80e50245046e07b8dcf00be2e4207bcd370031039600c80d9992e1ab40eb8cba819f104c07b408d883239fa034c9ed0033000c00c8069004a2ba43e08033023a1ab405c8d1b0102057411b82870cbd01de01e8e0480d3046c03480190006023407280cf004a0b4c57680d905b20d5c2e28443066e03f4279807709f6031c793812998fe003c68480ef862e37a203bc0fd00ed0396034800302360394067c019000600940678cfc81cb172401280fd0852039203bc1b31a8d01a600c805f011a046c00182d300d204c40948aed00ee152424680ee826329e46d98a56825317240128df500d501a602f82d300d22bb403b8549091a28f4077c0250321039646383dc80d3009446385c908520f7406f802500d228f2046c08d0006006408d80ef0126033c0618abd01ca0b0410387b081cb039417a40ef9db203961ab8676811b039408d8019196e00d40468a7481cb046c21283a3066e00d400c8003196e11e453a40db8bd214dc29240198006046c00c8d031d5e2af2032c293004a366c56540198236000c0328018815b09cc05640898a8203ba032ce6f1cba12341698315192e0694246802505b6110c3568e831cd605bc24a8c551366384c3fa82730406267a00cc0db01aa036c08d8003025204c401982d3062a022435685c502de110c68d8081020a06e419b805f0362135c6b88509003211844d98065120e0392044c337011104c6169853f00ee293429f8ed28253000c094812f804a3a245244129800604a40b18b2f149504a608e8a4881b7046c00180db011a397419b83a3084a11e208acd9b14b9036e08a80db0235048e02f8a4a81b700d406d8a66823f00946cd8a5e822b000c01287c1022a2b5c01a8e3314de2cbc533411d804a1f0401986ad0172020468d809f046e070c0e08bf88237000c08ccdcf15a5045e6cd8b40822b000c262802505b6111422482d9058e00cc35680b906aa)))) (q (q (ReplayFast.packedGroup 6 0x10c407585fb188626bc1ef8071033d006e000801101210016568800100060cc44e68c7b00620b7c0458005159200041988c7b088600cc52a40058002000c0028008803322146eb843480130cc475a4005800a0004023801b049d001600080030062292420f8001030a3b8c05b8331139a0c1c63d8443098a13b40d284eb001a309c71d84690932324c0dc8205053e09fc09640038586009401e802d000a000400180670012024409a40098006019c002802d004202440114003800200640018135000a00b4048802b1dde00640018001000a3aec01083571ab22d0a001c005005a00840018001060e2d9452e8b5116d6031400f803f0011006601d8001060e0ccc630845b08a60014020802b1d76362c09a802d0122049c2ad802100320c940218357047a10646c980df078a013c2d885491b26015c07f8255039218a42d7404f878a229c2d880711019010e0108005085900ee0108005083200b40118091003e03c40364019860e0b7448a8041191a0bf424e8018805b0004010802d007600f60028003161500ee0108001000a000c01d803d008600b45b54043800200b41838be11a560d5c4e6831b07d900f60008021007a00b6183833318c2116c22981351d76010411e8d8b005606c4093802d0ab638ec6138c8f03d2080402d85a3014d00f601e800500062b2201ec03b004200f40008ebb06ae34ac56a403d80420014001806f172900ee0008031000a000c524802582da0002010c001060e010419f82fd06f2323400280030042127464780251cd21a3a012c24b000100861838c6106662b6200ac68f043a028a002c001060e010401580111802022c0528d210446088402c868f17d6309442740038006005427180050576008c048801f00da00842fe8ba9174e2d3421785db0216237c05589d68043138c00f806d00020c1c16e83570042101c5d74023804a0002010c4e300020c1c48a801f088638e4036400595a6000c0108023159600145cb4023800200c454f87bb14bd0086000800309c6008c0108001060e01040c28c8f001e110c019c1ad09d900c61838087122a0b7c16e40238006138c00080230042000401d808714a9008e00184e30002008c010402d88c2071c347402180820c1c01580211d69008e20c800100820c1c0c28c8f001e110c19440218636323406582fc801f01041838d3a80072b6c56984c5191600040018a55001e38440d284c500020cfc64684690a2606e4010830700820cfc17e837706f2323424e8439191e008c4e68321033a067c0ac84610932343410282530329008e1708055027100860008307109e0d5c046400f801e000200ac4e30002075400a802d03aa008c00a84e300020c1c48a82dd003e110c1ab806d057e00845c68ef51681008e00a81d509c60004011802d8122009601d854500a617f40364023802a07542718001060e245416e844306ae007c03685fd057e10bc010823916bd00866a485b7034a3b24200401f80020c1c16e8915008215140288499191e309c71d4019984e323a00ac00103aa003e0018091000200ac183833f0082371c17e400b8826107c52c4003860e010419f82fd06ee323419a891505ba10e42bd82450ab500060078001003227c2000c019006a27cc012800f0006075400a84e3068200840008023066200b420e800b003e01b2016c03300470004010802500460064067802d082610745168cff0221008601283410046019c007800303aa023c00a84e30a3a0084000803106620ad4005807509ba095c01e8165074e01b43ff828b052a306411a4031802a003c0018019004606ac0a84001801e000c00a80230a3a000400c80310066282c00c8d9d13ed00ce07180248063008c00c89f5001e000c00a81ab003224bc4f5402d8046003c0018861002900960078003004600540d5801900d6000460489fc8047008c00c807e804700b400c89e100620cd4007800303aa005427180330016010c011841d004a01b2021c0310066002c19a8019142a0d0412b83a90736137400c800f00060754500810f021203840128a0a806700640078003002a00cc07489fc8067006400a800f000628cc0d48036806300640678019006100b6016801913c100b60168335067e0d34019403180ee284a016c335067e00540168031074603f4634823f080216c426181a509dd00c600c80430032005400780030062110c140835703520dfc51580379c8200da021c413142500c600c8015001e000c0d48e2509da28aa016c33f002a003c00181d509c6024c016800d0a8a0cd41d1823f10ae03cc1a98cc703360a046d48264805b0054271800f00060754016848d0a8a024c42b81a5031a1f144d183691c7a00da016c00f000607540498c1d066a0cfc00c801509c6015401685450ac20254402402d860a245416e845100b9008e00c840b083e283200cc00f0006010c4718a3b00320b0a00fc0750079006600f802d00660cd400c8023001e000c00a81d509c6063477080430062346c0828abd194602f40b2803d090601b2019c07d15a5006607b8019001e2e0200cc033067200542718023001e000c0ea8545031a3b8400c870d012603f420081a515b63824276839b08860a0470781e10b6231a41ef806d08522cc430689228087008c56b4033809e0262018c00f1d9a000a011c0691476007c1618023060a) (q (ReplayFast.packedGroup 5 0x4c0088abd002a042c002840f006a002c007848d00322e2402682070256034400e4019806a03a45b7400f8002003c610800315f2000c0748ade802b0014009800b14760054000801918422dcc01c8b96803300140ef4015800200440018ba316aa34a401a8bbb176601046108309178206fc0e2808308d2041416a8301075203ec62280d6802728ec00580350002021c0148e2315a1002e002800d14762b5c0058ad503b22af2005cad5000233e47068ad2800b00140098d290026002c00a800101ea010419f8c2106120bfc23481c51619004e0098acc800b00040098004802f000c5604015801a002c56982d715ad004e0008a3b010e00a40098e230585004e0068a3b00162b4c00180c91c6e0004043819306ba1fe2007c00302f500360018ace80170e8c0058343018e28ea005c00b001e2b6c0068039159900360008015001a0cfc184887708d20714009400d806a003401a8003006e2e8200ac013035200540df8cd6802b000c17c84ec8027000c5b6400f80023a4c51d400b80960002004c011157d000e00182c2800b004455e4003800600041a08c8d0902308418380050022017c0158073027a0cd4048400580020b0c1838003000a0024005805f00020d046108b4707da2c5402f807b172a08bc5ce4005800a00241db800b00ce0004001805f005605e404582c3060e01041a08d211a6a029415582ad0422396c00781a704a20a5c0808cad03ea097a004c00b0006017c00082c318420024585400b800a005c00082c30006017c6108009000a06b400584551681002e6108009060e00ac04580a51a6a34841568063001e09c40fa8268800b00040018daf000a02140b140058006017c00280130002002c54b8aa314ba00d403d8a91154e0c1c1a0822f07da2a72005c003000a004c0008163060e29a42de800b0772040c02f889f1136174c117842c8027000c02f80010116004c0bc8341191a1204446831f1a6a0c1c020804517ea0ab401582ab017e072c790824109be3484002800f002a040478081e4802b044c12880dc801f119c2e9822f001d004e0008daf02c50016001805f000200146108008800b0cc400080351b5a299a001cadb006a001456880011b16000c198802b060e010421d89cd18f604d4269835f08a63a942e180190022024400980151dc6127471d816b00b1006663d8453026a27346c5808b002a3b8c10081f30a0d0056183802b003200544e380a9043a121c02c4015802a38ea006c1a916dd0016002800d15a1004e198833f049a026c11f85ab00250036000800300120cc44e68c7b05be0d7c1b080110876006c0068cc5012e007c03685fd0582) (ReplayFast.packedGroup 4 0x2400284d703660d44221815515a900460048a631dea29aa005c00b0585003e0068009006a00140018b7916da3bd465b8b7c801b00340078e5f0011003e00082cf000900260048011001e004c0508b3c802700440048e63001e0024008802700d6004c6978b408027001456b8c55034a009c16d84431cd63a0c2d880ad1695004600b800f800600040178009001e1234737800c801f0024002805f001e004c10580108027000c0028001005e0044013801505b239bc16d8c5518ca0d5c22180df034a00646a340118006001402f8b80801f0024007801100260054013800515ae315403581a51cd600662d880d2802b000c000802f01120012009c005066e000c000802f0116017c5be8ad70816004c5c185db0b0637f43098617164216c414f83a901f232d41f083571662348c40580b7015e0532009c5410199003e004800f00233994006400f801200141d18425001e32dc002833700060004017808b006a019c186893708f21fd417985831771003e21280050746000c000802f0116150415c86a91d8a3cac106400980122af2005ccb700090026002800100060b3c017400595b2001472e800c800b0004005800518422b6c0098009002a3bd456640098002002c0028c21002600445a4800b0026005400780390002004c00440058002))) (q (ReplayFast.packedGroup 2 0x2c0af833b09ae00040048035021a0d745c28dc518d6041c591400b801a2b32003c001001a002401a8005000629945bc8b7b16da0cec0038ef5164201845be40018012000472f800e8003003400480010586004c184800b0022001409284d703660cb420f82c1040e10c44cd4013801e00340058011001a) (q (ReplayFast.packedGroup 1 0x600380090006009c6f3800115a5000e0038001001a00240018b7b16da06fc0e640078012001c000800f00163bd460480491719003e0038001000a) (ReplayFast.packedGroup 0 0x81690009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21136 : (runProg 6 (evenMask 217) (s21136,get4 s21136 0) p21136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h18 h36 h38 h44 h56 h71 h74 h82 h85 h94 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6177 u10 10) u18 18) u74 74) u82 82)
  have u89 := (R (R (R (R Z6178 u10 10) u18 18) u74 74) u82 82)
  have u59 := (R (R (R (R Z6179 u10 10) u18 18) u74 74) u82 82)
  have u123 := (R (R (R (R Z6180 u10 10) u18 18) u74 74) u82 82)
  have u30 := (R (R (R (R (R Z7204 u10 10) u18 18) u74 74) u82 82) u94 94)
  have u40 := (R (R (R (R (R Z7207 u10 10) u18 18) u74 74) u82 82) u104 104)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u39 := (R u40 (R u37 (R u7 Z1962 7) 37) 40)
  have u168 := (R (R u40 (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) 40) u56 56)
  have u194 := (R u168 Z3689 168)
  have u196 := (R u168 Z3690 168)
  have u198 := (R u168 Z3691 168)
  have u199 := (R u168 Z3692 168)
  have u201 := (R u168 Z3694 168)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u195 := (R u196 Z3868 196)
  have u192 := (R Z3890 u200 200)
  have u132 := (R Z3353 u197 197)
  have u134 := (R Z3373 u195 195)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3472 u200 200)
  have u152 := (R Z3550 u202 202)
  have u162 := (R Z3633 u195 195)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u172 := (R Z3727 u197 197)
  have u174 := (R Z3743 u195 195)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s21136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4890 u8 8) u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1246,(R (R Z6765 u18 18) u82 82),Z1246,Z1246⟩,Z2433,Z3267⟩,⟨⟨(R (R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39) u135 135),Z5119,(R (R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39) u135 135),(R (R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39) u135 135)⟩,⟨(R u27 Z1558 27),Z6992,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2632,Z3780⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z5366,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1815,(R (R Z7262 u10 10) u74 74),Z1815,Z1815⟩,Z2800,Z4212⟩,⟨⟨Z1032,(R Z5665 u36 36),Z1032,Z1032⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7529 u18 18) u82 82),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3052,Z4624⟩⟩,⟨⟨⟨Z35,Z4932,Z35,Z35⟩,⟨(R u91 Z1387 91),Z6843,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u40 Z2455 40),Z3294⟩,⟨⟨(R u27 Z531 27),Z5165,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u30 Z1620 30),Z7030,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2679,Z3861⟩,⟨⟨(R Z775 u71 71),Z5409,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u101 Z1892 101),(R (R Z7310 u18 18) u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2841,Z4344⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z5734 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z2291 37),Z7643,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3137 121),Z4700⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4999,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1423 91),(R (R Z6908 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2537,Z3311⟩,⟨⟨Z608,Z5240,Z608,Z608⟩,⟨(R Z1656 u94 94),(R (R Z7192 u10 10) u74 74),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2698,(R Z4016 u8 8)⟩,⟨⟨Z818,(R Z5503 u56 56),Z818,Z818⟩,⟨(R u101 Z1996 101),(R (R Z7405 u18 18) u82 82),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2900,Z4468⟩,⟨⟨(R u7 Z1167 7),Z5789,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7761,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3187,(R (R Z4789 u8 8) u36 36)⟩⟩,⟨⟨⟨Z191,Z5066,Z191,Z191⟩,⟨(R u30 Z1505 30),Z6945,(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R Z2590 u82 82),Z3538⟩,⟨⟨Z673,(R Z5299 u56 56),Z673,Z673⟩,⟨Z1755,(R (R Z7229 u10 10) u74 74),Z1755,Z1755⟩,(R u101 (R u85 Z2746 85) 101),Z4092⟩,⟨⟨(R u27 Z954 27),Z5596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2160,Z7478,Z2160,Z2160⟩,(R u57 Z2950 57),(R Z4556 u36 36)⟩,⟨⟨(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R Z6714 u10 10) u74 74),(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,⟨Z2380,Z7846,Z2380,Z2380⟩,(R Z3233 u59 59),(R Z4847 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4901 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1251,Z6777,Z1251,Z1251⟩,Z2439,Z3274⟩,⟨⟨Z393,(R Z5123 u56 56),Z393,Z393⟩,⟨(R u27 Z1572 27),Z6998,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2644 u123 123),Z3787⟩,⟨⟨Z728,(R Z5377 u36 36),Z728,Z728⟩,⟨Z1854,(R (R Z7279 u10 10) u74 74),Z1854,Z1854⟩,Z2804,(R Z4276 u36 36)⟩,⟨⟨(R Z1036 u82 82),Z5688,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u44 Z2227 44),(R (R Z7537 u18 18) u82 82),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3096,Z4644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4948 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1394,Z6870,Z1394,Z1394⟩,Z2477,Z3299⟩,⟨⟨(R u91 Z548 91),Z5176,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1626,(R (R Z7173 u10 10) u74 74),Z1626,Z1626⟩,Z2683,Z3881⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z5432,(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u101 Z1898 101),(R (R Z7318 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2855,(R Z4384 u36 36)⟩,⟨⟨(R u30 Z1110 30),(R Z5748 u56 56),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z2311 101),Z7676,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3144 121),(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u36 36) u132 132),(R Z5018 u36 36),(R (R (R Z163 u8 8) u36 36) u132 132),(R (R (R Z163 u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1427 91),(R (R Z6914 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2558,Z3315⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5244,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7199 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 Z2708 37),(R Z4032 u8 8)⟩,⟨⟨Z822,Z5525,Z822,Z822⟩,⟨(R u57 Z2070 57),(R (R Z7409 u18 18) u82 82),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z2910 u104 104),Z4508⟩,⟨⟨(R u85 Z1178 85),(R Z5813 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2361,Z7785,Z2361,Z2361⟩,Z3198,(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134),Z5081,(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u30 Z1509 30),(R (R Z6953 u18 18) u82 82),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2594,Z3564⟩,⟨⟨Z680,Z5320,Z680,Z680⟩,⟨Z1761,(R (R Z7235 u10 10) u74 74),Z1761,Z1761⟩,Z2771,(R Z4108 u56 56)⟩,⟨⟨(R u91 Z977 91),(R Z5609 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2167 u74 74) u108 108),Z7483,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u57 Z2955 57),(R Z4572 u36 36)⟩,⟨⟨Z1233,(R (R Z6748 u10 10) u74 74),Z1233,Z1233⟩,Z2401,Z3245,(R Z4857 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4905,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1354 u74 74) u82 82) u89 89) u94 94),(R (R Z6796 u18 18) u82 82),(R (R (R (R Z1354 u74 74) u82 82) u89 89) u94 94),(R (R (R (R Z1354 u74 74) u82 82) u89 89) u94 94)⟩,Z2445,Z3283⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z5132,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1586 91),Z7006,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2651,Z3805⟩,⟨⟨Z747,Z5383,Z747,Z747⟩,⟨(R Z1867 u104 104),(R (R Z7283 u10 10) u74 74),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2824,Z4304⟩,⟨⟨Z1040,Z5696,Z1040,Z1040⟩,⟨(R u44 Z2235 44),(R (R Z7555 u18 18) u82 82),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R (R Z3102 u108 108) u123 123),(R Z4660 u56 56)⟩⟩,⟨⟨⟨Z88,Z4984,Z88,Z88⟩,⟨(R u27 Z1399 27),Z6875,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2486 u104 104) u108 108),Z3303⟩,⟨⟨(R u91 Z557 91),Z5181,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1642,(R (R Z7179 u10 10) u74 74),Z1642,Z1642⟩,Z2687,(R Z3976 u8 8)⟩,⟨⟨Z808,(R Z5450 u56 56),Z808,Z808⟩,⟨(R u101 Z1936 101),Z7340,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2886,Z4424⟩,⟨⟨(R u85 Z1125 85),(R (R Z5770 u36 36) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z2320 101),Z7683,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3158,(R Z4740 u8 8)⟩⟩,⟨⟨⟨Z175,Z5026,Z175,Z175⟩,⟨(R u85 Z1487 85),Z6922,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2570,Z3451⟩,⟨⟨Z647,Z5261,Z647,Z647⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z7206 u10 10) u18 18) u74 74) u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 Z2729 101),(R Z4044 u8 8)⟩,⟨⟨Z826,Z5567,Z826,Z826⟩,⟨(R u121 Z2102 121),Z7431,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2932 121),Z4524⟩,⟨⟨(R u85 Z1189 85),(R Z5843 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2368,Z7790,Z2368,Z2368⟩,(R Z3207 u94 94),(R Z4826 u8 8)⟩⟩,⟨⟨⟨Z287,Z5085,Z287,Z287⟩,⟨(R u30 Z1513 30),(R (R Z6958 u18 18) u82 82),(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R Z2615 u59 59),Z3577⟩,⟨⟨(R u30 Z687 30),(R Z5336 u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R (R (R Z1787 u36 36) u39 39) u163 163),(R (R Z7251 u10 10) u74 74),(R (R (R Z1787 u36 36) u39 39) u163 163),(R (R (R Z1787 u36 36) u39 39) u163 163)⟩,(R (R (R Z2779 u38 38) u56 56) u182 182),Z4144⟩,⟨⟨Z995,(R Z5639 u56 56),Z995,Z995⟩,⟨(R u44 Z2172 44),(R (R Z7506 u18 18) u82 82),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2975 121),(R Z4588 u36 36)⟩,⟨⟨Z1238,(R (R Z6754 u10 10) u74 74),Z1238,Z1238⟩,Z2414,Z3257,(R (R Z4863 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4916,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6804 u18 18) u82 82),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u40 Z2450 40),(R (R Z3290 u56 56) u192 192)⟩,⟨⟨(R u65 Z450 65),(R Z5144 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1596 91),Z7025,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2674,Z3837⟩,⟨⟨Z760,Z5398,Z760,Z760⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R (R Z7290 u10 10) u74 74),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165)⟩,Z2834,Z4328⟩,⟨⟨(R u85 Z1073 85),(R Z5709 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u172 172),(R (R Z7560 u18 18) u82 82),(R (R u44 (R Z2249 u36 36) 44) u172 172),(R (R u44 (R Z2249 u36 36) 44) u172 172)⟩,(R u57 Z3111 57),(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4989,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z1403 27),(R (R Z6902 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2516 121),Z3307⟩,⟨⟨(R u44 Z574 44),Z5190,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1652,(R (R Z7185 u10 10) u74 74),Z1652,Z1652⟩,Z2692,(R Z3996 u8 8)⟩,⟨⟨Z813,(R (R Z5469 u36 36) u56 56),Z813,Z813⟩,⟨(R u101 Z1940 101),Z7366,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2892,Z4444⟩,⟨⟨Z1148,(R Z5776 u36 36),Z1148,Z1148⟩,⟨Z2342,Z7740,Z2342,Z2342⟩,(R u30 Z3173 30),(R Z4757 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z5038 u56 56),Z186,Z186⟩,⟨(R u30 Z1501 30),Z6940,(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2581,Z3509⟩,⟨⟨(R Z668 u69 69),(R Z5274 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u162 162),(R (R (R (R Z7212 u10 10) u18 18) u74 74) u82 82),(R (R (R Z1734 u36 36) u38 38) u162 162),(R (R (R Z1734 u36 36) u38 38) u162 162)⟩,(R u101 Z2738 101),Z4076⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5591,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u44 Z2118 44),Z7451,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2942 121),(R Z4540 u56 56)⟩,⟨⟨Z1203,(R Z5858 u56 56),Z1203,Z1203⟩,⟨Z2376,Z7834,Z2376,Z2376⟩,Z3211,(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5098 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u30 Z1517 30),Z6977,(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2621,Z3620⟩,⟨⟨Z701,Z5349,Z701,Z701⟩,⟨Z1811,(R (R Z7255 u10 10) u74 74),Z1811,Z1811⟩,Z2792,Z4160⟩,⟨⟨(R Z1013 u18 18),Z5650,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z2214,(R (R Z7522 u18 18) u82 82),Z2214,Z2214⟩,(R u121 Z2979 121),(R Z4608 u56 56)⟩,⟨⟨Z1242,(R (R Z6760 u10 10) u74 74),Z1242,Z1242⟩,Z2425,(R Z3262 u123 123),(R Z4870 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4898 u8 8) u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1247,Z6769,Z1247,Z1247⟩,Z2434,Z3268⟩,⟨⟨(R (R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39) u135 135),Z5120,(R (R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39) u135 135),(R (R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39) u135 135)⟩,⟨(R u27 Z1560 27),Z6995,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2639,Z3783⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z5369 u56 56),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1817,(R (R Z7263 u10 10) u74 74),Z1817,Z1817⟩,Z2801,(R Z4216 u36 36)⟩,⟨⟨Z1033,(R (R Z5668 u36 36) u56 56),Z1033,Z1033⟩,⟨(R Z2222 u123 123),(R (R Z7530 u18 18) u82 82),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u44 Z3069 44),Z4628⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4939,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1388 91),Z6846,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2464,Z3295⟩,⟨⟨(R u91 Z541 91),Z5170,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u30 Z1621 30),Z7031,(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2680,Z3862⟩,⟨⟨(R Z776 u71 71),(R Z5412 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u101 Z1894 101),(R (R Z7314 u18 18) u82 82),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2850,(R Z4356 u56 56)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5736,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z2304 101),Z7647,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3138 121),Z4704⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5000,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1424 91),(R (R Z6911 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2541,Z3312⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5241,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1657,(R (R Z7193 u10 10) u74 74),Z1657,Z1657⟩,Z2700,(R Z4020 u8 8)⟩,⟨⟨Z819,(R Z5504 u56 56),Z819,Z819⟩,⟨(R u101 Z1998 101),(R (R Z7406 u18 18) u82 82),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2903,Z4472⟩,⟨⟨(R u7 Z1168 7),Z5793,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R (R Z2354 u38 38) u174 174),Z7768,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,Z3192,(R Z4792 u8 8)⟩⟩,⟨⟨⟨Z192,(R Z5069 u56 56),Z192,Z192⟩,⟨(R u30 Z1506 30),(R (R Z6947 u18 18) u82 82),(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R Z2591 u82 82),Z3539⟩,⟨⟨(R u30 Z674 30),Z5301,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1758,(R (R Z7232 u10 10) u74 74),Z1758,Z1758⟩,Z2753,Z4096⟩,⟨⟨(R u91 Z964 91),Z5601,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2164 u108 108),Z7479,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2951 57),(R Z4560 u36 36)⟩,⟨⟨Z1229,(R (R Z6717 u18 18) u82 82),Z1229,Z1229⟩,⟨Z2381,Z7847,Z2381,Z2381⟩,(R Z3234 u59 59),(R Z4852 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4902 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1252,(R (R Z6779 u18 18) u82 82),Z1252,Z1252⟩,(R u44 (R u40 Z2440 40) 44),Z3276⟩,⟨⟨Z396,Z5124,Z396,Z396⟩,⟨(R u91 Z1580 91),Z6999,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2646 u123 123),Z3789⟩,⟨⟨(R u7 Z733 7),(R (R Z5378 u36 36) u56 56),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1860,(R (R Z7280 u10 10) u74 74),Z1860,Z1860⟩,Z2805,Z4288⟩,⟨⟨(R Z1037 u82 82),(R Z5689 u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u44 Z2229 44),(R (R Z7538 u18 18) u82 82),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R Z3099 u108 108) u123 123),Z4652⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4967,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1396 27),Z6872,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2482 u104 104) u108 108),Z3300⟩,⟨⟨(R u91 Z550 91),Z5178,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1631,(R (R (R (R Z7174 u10 10) u18 18) u74 74) u82 82),Z1631,Z1631⟩,Z2684,Z3882⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R Z5439 u56 56),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R u101 Z1899 101),(R (R Z7319 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2856,Z4404⟩,⟨⟨Z1111,(R Z5749 u56 56),Z1111,Z1111⟩,⟨(R u101 Z2313 101),Z7678,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3149 121),Z4724⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u36 36) u132 132),(R Z5019 u36 36),(R (R (R Z164 u8 8) u36 36) u132 132),(R (R (R Z164 u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1428 91),(R (R Z6915 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2563 u18 18),Z3316⟩,⟨⟨Z618,Z5252,Z618,Z618⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7200 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u37 Z2712 37),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z823,Z5529,Z823,Z823⟩,⟨(R u121 Z2093 121),(R (R Z7410 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2911 u104 104),Z4512⟩,⟨⟨Z1181,(R Z5819 u56 56),Z1181,Z1181⟩,⟨Z2362,Z7787,Z2362,Z2362⟩,Z3201,(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134),Z5082,(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u30 Z1510 30),(R (R Z6954 u18 18) u82 82),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2597,Z3568⟩,⟨⟨(R u30 Z681 30),(R Z5323 u56 56),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨Z1762,(R (R Z7236 u10 10) u74 74),Z1762,Z1762⟩,(R (R (R Z2774 u38 38) u56 56) u182 182),Z4112⟩,⟨⟨(R u91 Z980 91),(R (R Z5613 u36 36) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2168 u74 74),Z7486,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u57 Z2956 57),(R (R Z4576 u36 36) u56 56)⟩,⟨⟨Z1235,(R (R Z6749 u10 10) u74 74),Z1235,Z1235⟩,(R (R Z2403 u39 39) u175 175),Z3246,(R Z4858 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4909,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u94 94),(R (R Z6800 u18 18) u82 82),(R (R (R Z1356 u74 74) u89 89) u94 94),(R (R (R Z1356 u74 74) u89 89) u94 94)⟩,(R u44 (R u40 Z2446 40) 44),(R (R Z3285 u56 56) u192 192)⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z5134 u56 56),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1590 91),Z7007,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2656,Z3830⟩,⟨⟨Z751,Z5387,Z751,Z751⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7284 u10 10) u74 74),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R (R Z2829 u39 39) u56 56) u183 183),Z4308⟩,⟨⟨(R Z1041 u82 82),Z5699,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u44 Z2236 44),(R (R Z7556 u18 18) u82 82),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R (R Z3103 u108 108) u123 123),Z4664⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4985,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z1400 27),Z6876,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2487 u104 104) u108 108),Z3304⟩,⟨⟨(R u91 Z558 91),Z5184,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1649,(R (R Z7182 u10 10) u74 74),Z1649,Z1649⟩,Z2688,(R Z3980 u8 8)⟩,⟨⟨Z809,Z5452,Z809,Z809⟩,⟨(R u101 Z1937 101),Z7353,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2887,Z4428⟩,⟨⟨(R u85 Z1131 85),(R Z5771 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2322 101),Z7736,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3160,(R Z4744 u8 8)⟩⟩,⟨⟨⟨Z176,Z5029,Z176,Z176⟩,⟨(R u85 Z1488 85),Z6928,(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2573,Z3463⟩,⟨⟨Z663,(R Z5269 u36 36),Z663,Z663⟩,⟨Z1712,(R (R (R (R Z7209 u10 10) u18 18) u74 74) u82 82),Z1712,Z1712⟩,(R u101 Z2732 101),(R Z4048 u8 8)⟩,⟨⟨Z827,(R Z5568 u56 56),Z827,Z827⟩,⟨(R u121 Z2106 121),Z7432,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2933 121),Z4528⟩,⟨⟨(R Z1199 u71 71),(R Z5847 u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2369,Z7792,Z2369,Z2369⟩,(R Z3208 u94 94),(R Z4827 u8 8)⟩⟩,⟨⟨⟨Z289,Z5089,Z289,Z289⟩,⟨(R u30 Z1514 30),Z6972,(R u30 Z1514 30),(R u30 Z1514 30)⟩,(R Z2616 u59 59),Z3578⟩,⟨⟨(R u30 Z691 30),Z5345,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R (R Z1788 u36 36) u39 39) u163 163),(R (R Z7252 u10 10) u74 74),(R (R (R Z1788 u36 36) u39 39) u163 163),(R (R (R Z1788 u36 36) u39 39) u163 163)⟩,Z2781,Z4148⟩,⟨⟨Z1006,Z5644,Z1006,Z1006⟩,⟨(R u44 Z2175 44),(R (R Z7507 u18 18) u82 82),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2976 121),Z4592⟩,⟨⟨Z1239,(R (R Z6755 u10 10) u74 74),Z1239,Z1239⟩,Z2415,(R Z3258 u123 123),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4918,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1379 91),(R (R Z6805 u18 18) u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2451,Z3291⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5150 u36 36),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1597 91),Z7027,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2675,Z3839⟩,⟨⟨(R Z771 u71 71),(R Z5399 u56 56),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u101 Z1889 101),(R (R Z7291 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2837,(R Z4332 u36 36)⟩,⟨⟨(R u85 Z1077 85),(R Z5710 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2276,(R (R Z7564 u18 18) u82 82),Z2276,Z2276⟩,(R u57 Z3117 57),Z4684⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4994,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z1404 27),(R (R (R (R Z6903 u10 10) u18 18) u74 74) u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2523 121),Z3308⟩,⟨⟨(R u44 Z583 44),(R Z5204 u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1653 u94 94),(R (R Z7186 u10 10) u74 74),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2693,(R Z4004 u8 8)⟩,⟨⟨Z814,(R Z5490 u56 56),Z814,Z814⟩,⟨(R u101 Z1941 101),Z7384,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2894,(R Z4456 u56 56)⟩,⟨⟨(R u7 Z1154 7),(R Z5780 u36 36),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨Z2348,Z7754,Z2348,Z2348⟩,(R u30 Z3174 30),(R (R Z4758 u8 8) u36 36)⟩⟩,⟨⟨⟨Z188,Z5039,Z188,Z188⟩,⟨(R u30 Z1502 30),Z6941,(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2584,Z3512⟩,⟨⟨(R Z669 u69 69),Z5285,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u162 162),(R (R (R (R Z7213 u10 10) u18 18) u74 74) u82 82),(R (R (R Z1735 u36 36) u38 38) u162 162),(R (R (R Z1735 u36 36) u38 38) u162 162)⟩,(R u101 Z2740 101),Z4080⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5592,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z2122,Z7474,Z2122,Z2122⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4544⟩,⟨⟨Z1206,(R Z5869 u56 56),Z1206,Z1206⟩,⟨Z2377,Z7836,Z2377,Z2377⟩,Z3219,(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5115,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u30 Z1518 30),Z6978,(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2623,Z3763⟩,⟨⟨Z706,Z5356,Z706,Z706⟩,⟨Z1812,(R (R Z7256 u10 10) u74 74),Z1812,Z1812⟩,Z2794,Z4164⟩,⟨⟨Z1021,Z5656,Z1021,Z1021⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7525 u18 18) u82 82),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2980 121),Z4612⟩,⟨⟨Z1243,(R (R Z6761 u10 10) u74 74),Z1243,Z1243⟩,Z2430,(R Z3263 u123 123),(R (R Z4872 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4899 u8 8) u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1249,Z6773,Z1249,Z1249⟩,(R u40 Z2437 40),Z3270⟩,⟨⟨Z390,Z5121,Z390,Z390⟩,⟨(R u27 Z1565 27),Z6996,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2641 u123 123),Z3784⟩,⟨⟨Z724,(R Z5374 u36 36),Z724,Z724⟩,⟨Z1847,(R (R Z7264 u10 10) u74 74),Z1847,Z1847⟩,Z2802,Z4264⟩,⟨⟨Z1034,(R Z5669 u36 36),Z1034,Z1034⟩,⟨(R u44 Z2224 44),(R (R Z7533 u18 18) u82 82),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R Z3074 u59 59),(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4940,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1390 91),Z6851,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2465,Z3297⟩,⟨⟨(R u91 Z544 91),Z5173,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u30 Z1622 30),Z7034,(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2681,Z3875⟩,⟨⟨Z777,(R Z5413 u56 56),Z777,Z777⟩,⟨(R u101 Z1895 101),(R (R Z7315 u18 18) u82 82),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2853,Z4360⟩,⟨⟨Z1095,(R Z5739 u56 56),Z1095,Z1095⟩,⟨(R u101 Z2307 101),Z7654,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3142 121),(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5013 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1425 91),(R (R Z6912 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2547,Z3313⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5242,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1658 u94 94),(R (R Z7196 u10 10) u74 74),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u37 Z2703 37),(R Z4024 u8 8)⟩,⟨⟨Z820,(R Z5505 u56 56),Z820,Z820⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z7407 u18 18) u82 82),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R Z2908 u104 104),Z4480⟩,⟨⟨(R Z1170 u21 21),(R Z5798 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2355 u38 38) u174 174),Z7782,(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,Z3195,(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨Z193,Z5070,Z193,Z193⟩,⟨(R u30 Z1507 30),(R (R Z6949 u18 18) u82 82),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R Z2592 u82 82),Z3542⟩,⟨⟨Z675,Z5304,Z675,Z675⟩,⟨Z1759,(R (R Z7233 u10 10) u74 74),Z1759,Z1759⟩,Z2758,Z4100⟩,⟨⟨(R u91 Z971 91),(R Z5604 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2165 u74 74) u108 108),Z7480,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u57 Z2952 57),(R Z4564 u36 36)⟩,⟨⟨Z1230,Z6725,Z1230,Z1230⟩,⟨Z2382,Z7851,Z2382,Z2382⟩,(R Z3237 u59 59),(R (R Z4855 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4903 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1253,Z6788,Z1253,Z1253⟩,(R u40 Z2443 40),Z3277⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z5127,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1584 91),Z7004,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2647,Z3792⟩,⟨⟨(R u7 Z735 7),(R Z5379 u36 36),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7281 u10 10) u74 74),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2806,(R Z4299 u56 56)⟩,⟨⟨(R Z1038 u82 82),Z5691,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u44 Z2230 44),(R (R Z7552 u18 18) u82 82),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3100 u123 123),Z4656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4979,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z1397 27),Z6873,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R Z2483 u104 104) u108 108),Z3301⟩,⟨⟨(R u91 Z554 91),(R Z5179 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1640,(R (R Z7176 u10 10) u74 74),Z1640,Z1640⟩,Z2685,Z3883⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z5441,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u101 Z1901 101),Z7333,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2857,Z4412⟩,⟨⟨(R u30 Z1115 30),(R Z5761 u36 36),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u101 Z2316 101),Z7679,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3150 121),Z4728⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),Z5021,(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1429 91),(R (R Z6916 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2566 u18 18),Z3341⟩,⟨⟨Z621,(R Z5254 u56 56),Z621,Z621⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z7203 u10 10) u18 18) u74 74) u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u37 Z2714 37),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z824,(R Z5543 u36 36),Z824,Z824⟩,⟨(R u121 Z2096 121),Z7428,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4516 u36 36)⟩,⟨⟨Z1183,Z5820,Z1183,Z1183⟩,⟨Z2365,Z7788,Z2365,Z2365⟩,Z3205,(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),Z5083,(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u30 Z1511 30),(R (R Z6956 u18 18) u82 82),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2600,Z3572⟩,⟨⟨(R u30 Z685 30),Z5327,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1763,(R (R Z7237 u10 10) u74 74),Z1763,Z1763⟩,(R (R (R Z2776 u38 38) u56 56) u182 182),Z4116⟩,⟨⟨(R u91 Z982 91),(R Z5634 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7502 u18 18) u82 82),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2973 121),(R Z4580 u36 36)⟩,⟨⟨Z1236,(R (R (R (R Z6750 u10 10) u18 18) u74 74) u82 82),Z1236,Z1236⟩,(R (R Z2404 u39 39) u175 175),Z3247,(R (R Z4859 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4913,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6801 u18 18) u82 82),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R u44 Z2448 44),(R (R Z3288 u56 56) u192 192)⟩,⟨⟨(R Z405 u104 104),Z5135,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1591 91),Z7022,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2662,Z3833⟩,⟨⟨Z753,Z5390,Z753,Z753⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7287 u10 10) u74 74),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R (R Z2830 u39 39) u56 56) u183 183),Z4320⟩,⟨⟨(R u85 Z1069 85),(R Z5703 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u44 Z2239 44),(R (R Z7558 u18 18) u82 82),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3106 57),Z4668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4986,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1401 27),Z6878,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u57 Z2490 57),Z3305⟩,⟨⟨Z560,Z5185,Z560,Z560⟩,⟨Z1650,(R (R Z7183 u10 10) u74 74),Z1650,Z1650⟩,Z2690,(R Z3988 u8 8)⟩,⟨⟨Z811,(R Z5460 u56 56),Z811,Z811⟩,⟨(R u101 Z1938 101),Z7357,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2889,(R Z4432 u36 36)⟩,⟨⟨Z1137,(R Z5774 u36 36),Z1137,Z1137⟩,⟨Z2325,Z7737,Z2325,Z2325⟩,Z3169,(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨Z181,Z5030,Z181,Z181⟩,⟨(R u85 Z1493 85),(R (R Z6932 u18 18) u82 82),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2578,Z3465⟩,⟨⟨(R Z665 u69 69),(R Z5270 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1732,(R (R (R (R Z7210 u10 10) u18 18) u74 74) u82 82),Z1732,Z1732⟩,(R u101 Z2734 101),Z4052⟩,⟨⟨Z828,Z5587,Z828,Z828⟩,⟨Z2112,Z7448,Z2112,Z2112⟩,(R u121 Z2939 121),Z4532⟩,⟨⟨Z1201,(R Z5848 u56 56),Z1201,Z1201⟩,⟨Z2371,Z7793,Z2371,Z2371⟩,(R Z3209 u94 94),(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5090,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u30 Z1515 30),Z6973,(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R Z2618 u59 59),Z3579⟩,⟨⟨(R Z693 u10 10),Z5347,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1799,(R (R Z7253 u10 10) u74 74),Z1799,Z1799⟩,Z2784,(R Z4152 u36 36)⟩,⟨⟨Z1008,(R Z5648 u56 56),Z1008,Z1008⟩,⟨(R u44 Z2179 44),(R (R Z7509 u18 18) u82 82),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2977 121),Z4596⟩,⟨⟨Z1240,(R (R Z6758 u10 10) u74 74),Z1240,Z1240⟩,Z2418,(R Z3259 u123 123),(R (R Z4865 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4919,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1380 91),Z6819,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 (R u40 Z2452 40) 44),Z3292⟩,⟨⟨Z512,(R (R Z5153 u36 36) u56 56),Z512,Z512⟩,⟨(R u91 Z1598 91),Z7028,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2677,Z3841⟩,⟨⟨(R Z772 u71 71),Z5400,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u101 Z1890 101),(R (R Z7292 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2839,Z4336⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5713 u36 36) u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z2278 37),(R (R Z7565 u18 18) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3132 121),Z4688⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4996,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1421 91),(R (R Z6905 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2525 121),Z3309⟩,⟨⟨(R Z586 u10 10),(R Z5218 u56 56),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1654 u94 94),(R (R (R (R Z7188 u10 10) u18 18) u74 74) u82 82),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2695,(R Z4008 u8 8)⟩,⟨⟨Z815,(R Z5495 u56 56),Z815,Z815⟩,⟨(R Z1957 u104 104),(R (R Z7399 u18 18) u82 82),(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2896,Z4460⟩,⟨⟨(R u7 Z1156 7),(R (R Z5783 u36 36) u56 56),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R (R Z2350 u38 38) u174 174),Z7756,(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,(R u30 Z3178 30),(R Z4766 u8 8)⟩⟩,⟨⟨⟨Z189,(R Z5043 u56 56),Z189,Z189⟩,⟨(R u30 Z1503 30),Z6943,(R u30 Z1503 30),(R u30 Z1503 30)⟩,Z2588,Z3515⟩,⟨⟨(R Z670 u69 69),Z5293,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1737 u38 38) u162 162),(R (R (R (R Z7214 u10 10) u18 18) u74 74) u82 82),(R (R Z1737 u38 38) u162 162),(R (R Z1737 u38 38) u162 162)⟩,(R u101 (R u85 Z2742 85) 101),(R Z4084 u36 36)⟩,⟨⟨(R u27 Z941 27),(R Z5594 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2128 44),Z7476,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2947 57),Z4548⟩,⟨⟨(R (R (R Z1224 u8 8) u56 56) u152 152),(R Z5870 u56 56),(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,⟨Z2378,Z7842,Z2378,Z2378⟩,Z3220,(R (R Z4839 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5116,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u30 Z1519 30),Z6979,(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2626,Z3775⟩,⟨⟨Z712,(R Z5359 u56 56),Z712,Z712⟩,⟨Z1813,(R (R Z7259 u10 10) u74 74),Z1813,Z1813⟩,Z2795,(R Z4176 u56 56)⟩,⟨⟨Z1022,(R Z5659 u56 56),Z1022,Z1022⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7526 u18 18) u82 82),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2981 121),Z4616⟩,⟨⟨Z1244,(R (R Z6762 u10 10) u74 74),Z1244,Z1244⟩,Z2431,Z3264,(R Z4884 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4900 u8 8) u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1250,Z6774,Z1250,Z1250⟩,Z2438,Z3271⟩,⟨⟨Z391,Z5122,Z391,Z391⟩,⟨(R u27 Z1570 27),Z6997,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2642 u123 123),Z3786⟩,⟨⟨(R u7 Z726 7),(R Z5376 u36 36),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1848,(R (R Z7278 u10 10) u74 74),Z1848,Z1848⟩,Z2803,Z4272⟩,⟨⟨Z1035,Z5687,Z1035,Z1035⟩,⟨(R u44 Z2226 44),(R (R Z7536 u18 18) u82 82),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3089,Z4640⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4947,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6869,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2471,Z3298⟩,⟨⟨(R u91 Z546 91),(R Z5174 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1624,Z7035,Z1624,Z1624⟩,Z2682,Z3880⟩,⟨⟨Z778,Z5431,Z778,Z778⟩,⟨(R u101 Z1896 101),(R (R Z7317 u18 18) u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2854,Z4380⟩,⟨⟨(R u30 Z1109 30),(R Z5747 u56 56),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z2310 101),Z7673,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3143 121),(R Z4716 u56 56)⟩⟩,⟨⟨⟨Z141,(R Z5014 u36 36),Z141,Z141⟩,⟨(R u91 Z1426 91),(R (R Z6913 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2553,Z3314⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5243 u56 56),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7197 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2706 37),(R Z4028 u8 8)⟩,⟨⟨Z821,Z5516,Z821,Z821⟩,⟨(R u57 Z2067 57),(R (R Z7408 u18 18) u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2909 u104 104),Z4504⟩,⟨⟨(R u85 Z1175 85),Z5799,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2358,Z7784,Z2358,Z2358⟩,Z3196,(R Z4800 u8 8)⟩⟩,⟨⟨⟨Z247,Z5075,Z247,Z247⟩,⟨(R u30 Z1508 30),(R (R Z6950 u18 18) u82 82),(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R Z2593 u82 82),Z3563⟩,⟨⟨(R u30 Z679 30),(R Z5308 u56 56),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1760,(R (R Z7234 u10 10) u74 74),Z1760,Z1760⟩,Z2762,Z4104⟩,⟨⟨(R u91 Z973 91),Z5606,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7482,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z2954 57),(R Z4568 u36 36)⟩,⟨⟨Z1232,Z6726,Z1232,Z1232⟩,Z2398,Z3240,(R Z4856 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4904,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R Z6794 u18 18) u82 82),(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,(R u40 Z2444 40),Z3280⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z5131,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1585 91),Z7005,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2649,Z3803⟩,⟨⟨(R u7 Z739 7),Z5382,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7282 u10 10) u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2821,(R Z4300 u56 56)⟩,⟨⟨(R Z1039 u82 82),Z5695,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u44 Z2233 44),(R (R Z7554 u18 18) u82 82),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R (R Z3101 u108 108) u123 123),(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4983,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u27 Z1398 27),Z6874,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2485 u104 104),Z3302⟩,⟨⟨(R u91 Z555 91),Z5180,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1641,(R (R Z7178 u10 10) u74 74),Z1641,Z1641⟩,Z2686,Z3884⟩,⟨⟨Z805,Z5443,Z805,Z805⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7339,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2858,Z4416⟩,⟨⟨(R u85 Z1124 85),(R Z5765 u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z2317 101),Z7680,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3155,Z4732⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u36 36) u132 132),Z5022,(R (R (R Z167 u8 8) u36 36) u132 132),(R (R (R Z167 u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1430 91),(R (R Z6918 u18 18) u82 82),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2568,Z3432⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z5255,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z7205 u10 10) u18 18) u74 74) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2722 u21 21),(R Z4040 u8 8)⟩,⟨⟨Z825,(R (R Z5547 u36 36) u56 56),Z825,Z825⟩,⟨(R u121 Z2100 121),Z7429,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2931 121),Z4520⟩,⟨⟨(R u85 Z1187 85),(R Z5839 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2367,Z7789,Z2367,Z2367⟩,(R Z3206 u94 94),(R (R Z4822 u8 8) u56 56)⟩⟩,⟨⟨⟨Z285,(R Z5084 u56 56),Z285,Z285⟩,⟨(R u30 Z1512 30),(R (R Z6957 u18 18) u82 82),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2604,Z3575⟩,⟨⟨Z686,Z5333,Z686,Z686⟩,⟨Z1765,(R (R Z7248 u10 10) u74 74),Z1765,Z1765⟩,(R (R (R Z2777 u38 38) u56 56) u182 182),Z4140⟩,⟨⟨Z989,Z5636,Z989,Z989⟩,⟨Z2170,(R (R Z7503 u18 18) u82 82),Z2170,Z2170⟩,(R u121 Z2974 121),(R Z4584 u36 36)⟩,⟨⟨Z1237,(R (R Z6752 u10 10) u74 74),Z1237,Z1237⟩,(R (R Z2406 u39 39) u175 175),Z3251,(R (R Z4861 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4914,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u94 94),(R (R Z6803 u18 18) u82 82),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u94 94),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u94 94)⟩,(R u40 Z2449 40),(R (R Z3289 u56 56) u192 192)⟩,⟨⟨(R u65 Z443 65),(R Z5138 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1592 91),Z7024,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R (R Z2673 u36 36) u56 56) u180 180),Z3835⟩,⟨⟨Z754,Z5394,Z754,Z754⟩,⟨(R u37 Z1885 37),(R (R Z7288 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R (R Z2831 u39 39) u56 56) u183 183),Z4324⟩,⟨⟨(R u85 Z1070 85),Z5705,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u44 Z2242 44),(R (R Z7559 u18 18) u82 82),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3110 57),Z4672⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4988,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z1402 27),(R (R Z6901 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u57 Z2499 57),Z3306⟩,⟨⟨Z565,(R Z5189 u56 56),Z565,Z565⟩,⟨Z1651,(R (R Z7184 u10 10) u74 74),Z1651,Z1651⟩,Z2691,(R Z3992 u8 8)⟩,⟨⟨Z812,Z5462,Z812,Z812⟩,⟨(R u101 Z1939 101),Z7360,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2890,Z4436⟩,⟨⟨(R (R Z1147 u82 82) u94 94),(R (R Z5775 u36 36) u56 56),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨Z2329,Z7739,Z2329,Z2329⟩,Z3172,(R Z4753 u8 8)⟩⟩,⟨⟨⟨Z185,Z5033,Z185,Z185⟩,⟨(R (R Z1496 u89 89) u94 94),Z6934,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2579,Z3508⟩,⟨⟨(R Z666 u69 69),(R (R Z5273 u36 36) u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R (R Z7211 u10 10) u18 18) u74 74) u82 82),(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R Z1733 u36 36) u38 38) u162 162)⟩,(R u101 (R u85 Z2736 85) 101),Z4064⟩,⟨⟨Z829,(R Z5588 u36 36),Z829,Z829⟩,⟨Z2117,Z7449,Z2117,Z2117⟩,(R u121 Z2940 121),Z4536⟩,⟨⟨Z1202,(R Z5849 u56 56),Z1202,Z1202⟩,⟨Z2374,Z7833,Z2374,Z2374⟩,(R Z3210 u94 94),(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5091,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u30 Z1516 30),Z6976,(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R Z2619 u59 59),Z3614⟩,⟨⟨Z699,(R Z5348 u56 56),Z699,Z699⟩,⟨Z1801,(R (R Z7254 u10 10) u74 74),Z1801,Z1801⟩,Z2790,Z4156⟩,⟨⟨(R Z1011 u18 18),(R Z5649 u56 56),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2207,(R (R Z7510 u18 18) u82 82),Z2207,Z2207⟩,(R u121 Z2978 121),Z4600⟩,⟨⟨Z1241,(R (R Z6759 u10 10) u74 74),Z1241,Z1241⟩,Z2420,(R Z3260 u123 123),(R (R Z4866 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z1381 91),Z6839,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 (R u40 Z2453 40) 44),Z3293⟩,⟨⟨(R u27 Z518 27),(R Z5155 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1606,Z7029,Z1606,Z1606⟩,Z2678,Z3858⟩,⟨⟨(R Z774 u71 71),(R Z5404 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u101 Z1891 101),(R (R Z7308 u18 18) u82 82),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2840,Z4340⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z5714 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z2285 37),(R (R Z7566 u18 18) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3136 121),(R Z4696 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4997,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1422 91),(R (R Z6907 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2529 121),Z3310⟩,⟨⟨Z596,Z5235,Z596,Z596⟩,⟨(R Z1655 u94 94),(R (R Z7190 u10 10) u74 74),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2696,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z817,(R Z5499 u56 56),Z817,Z817⟩,⟨(R u101 Z1995 101),(R (R Z7401 u18 18) u82 82),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2898,Z4464⟩,⟨⟨(R u7 Z1158 7),(R (R Z5784 u36 36) u56 56),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R (R Z2351 u38 38) u174 174),Z7760,(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,Z3186,(R (R Z4780 u8 8) u56 56)⟩⟩,⟨⟨⟨Z190,(R Z5053 u56 56),Z190,Z190⟩,⟨(R u30 Z1504 30),Z6944,(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R Z2589 u82 82),Z3536⟩,⟨⟨Z671,(R Z5294 u56 56),Z671,Z671⟩,⟨Z1752,(R (R Z7228 u10 10) u74 74),Z1752,Z1752⟩,(R u101 (R u85 Z2745 85) 101),Z4088⟩,⟨⟨(R u27 Z945 27),Z5595,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2148,Z7477,Z2148,Z2148⟩,(R u57 Z2948 57),Z4552⟩,⟨⟨(R (R (R Z1225 u8 8) u56 56) u152 152),(R Z5871 u56 56),(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,⟨Z2379,Z7843,Z2379,Z2379⟩,Z3221,(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39) u135 135),(R Z5117 u36 36),(R (R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39) u135 135),(R (R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39) u135 135)⟩,⟨(R u30 Z1520 30),Z6981,(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2630,Z3776⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5360,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1814,(R (R Z7260 u10 10) u74 74),Z1814,Z1814⟩,Z2797,Z4180⟩,⟨⟨Z1025,Z5661,Z1025,Z1025⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7528 u18 18) u82 82),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2982 121),Z4620⟩,⟨⟨Z1245,(R (R Z6763 u10 10) u74 74),Z1245,Z1245⟩,Z2432,Z3265,(R (R Z4885 u8 8) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21136 ok21136)
