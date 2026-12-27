import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s39132 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211529) (lf 8191075029336124031002) (lf 155655)) (node (lf 106113677910169) (lf 1008922877850550356) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933327044768) (lf 1112516660705427468) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1925227) (lf 8191047997842755108872) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 3506491) (lf 8560280130087163756576) (lf 95118293049477)) (node (lf 7315267629) (lf 125356405981236) (lf 7315267629) (lf 7315267629)) (node (lf 8043744303020015894674) (lf 98416626106394) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946225) (lf 8707502790911056789516) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671562903) (lf 3162479) (lf 8781695123058330501190) (lf 10671562903)) (node (lf 483379) (lf 8264898036627138740254) (lf 483379) (lf 483379)) (node (lf 9298167940976811344076) (lf 13288529990) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2040055) (lf 8707854071681992327180) (lf 2040055) (lf 2040055))) (node (node (lf 10537361549) (lf 16644137080) (lf 10537361549) (lf 10537361549)) (node (lf 16980074677) (lf 135800021213210) (lf 16980074677) (lf 16980074677)) (node (lf 7315693667) (lf 1071977665580089436) (lf 7315693667) (lf 7315693667)) (node (lf 141304358985967) (lf 8560289127390813863950) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9463472261) (lf 3490067) (lf 10335420442) (lf 9463472261)) (node (lf 160532187676712) (lf 126456924340326) (lf 160532187676712) (lf 160532187676712)) (node (lf 8486466157489704943750) (lf 720654009127665678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722712165) (lf 96766150443016) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 7600842271574514024582) (lf 3293511) (lf 8117459201921619902512) (lf 7600842271574514024582)) (node (lf 26941189316623) (lf 17047289982) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 1112485875721568288) (lf 52232641372183) (lf 52232641372183)) (node (lf 111225898279995991999184976) (lf 84671790792716) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10330428900450345598984) (lf 3408249) (lf 1071978764487606352) (lf 10330428900450345598984)) (node (lf 93696104730989123072213014) (lf 8265006130714777223212) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12913153249393756520478) (lf 120952453726259) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 2056315) (lf 81373390077966) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165851) (lf 1008913529384468508) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135012671697289372) (lf 1112473779482869768) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1892455) (lf 1153049059969204328) (lf 1892455) (lf 1892455)) (node (lf 70927023841377) (lf 720657309608706068) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 8781641055673546145818) (lf 13355786375)) (node (lf 26940786663433) (lf 126454038577176) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925327) (lf 806232304161914900) (lf 1925327) (lf 1925327)) (node (lf 1135037413930598572) (lf 1062924286098538504) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15944596496403) (lf 3359063) (lf 8191345257408394657840) (lf 15944596496403)) (node (lf 131403384938639) (lf 139654889193596) (lf 131403384938639) (lf 131403384938639)) (node (lf 8255135771) (lf 1071944679626792992) (lf 8255135771) (lf 8255135771)) (node (lf 2056419) (lf 9445453618654073847820) (lf 2056419) (lf 2056419))) (node (node (lf 50029859659795) (lf 3539327) (lf 140752387571806) (lf 50029859659795)) (node (lf 1515577) (lf 8412670159695316156468) (lf 1515577) (lf 1515577)) (node (lf 9371954918370892693662) (lf 140746078945331) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9372081034554964132026) (lf 8781370833098833657870) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357582479) (lf 1144021519011135528) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 1044933528968298504) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 8781280757807751200776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 70926620958785) (lf 108861583835156) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110512261111941) (lf 3178801) (lf 108862389141536) (lf 110512261111941)) (node (lf 828759099802173576) (lf 123156577386536) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16040714383) (lf 1062930883168067604) (lf 16040714383) (lf 16040714383)) (node (lf 13503584177088541573222) (lf 8781650052977196253192) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 117108525703317) (lf 3342687) (lf 120959567364166) (lf 117108525703317)) (node (lf 62126769446953) (lf 774704905331245084) (lf 62126769446953) (lf 62126769446953)) (node (lf 51133398294557) (lf 1112510066051481648) (lf 51133398294557) (lf 51133398294557)) (node (lf 7852564533) (lf 9445624755439914237964) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236557) (lf 12483387450) (lf 8707908159957497610334) (lf 18143888236557)) (node (lf 16711688377) (lf 126457259884646) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212065) (lf 16577822828) (lf 123710025212065) (lf 123710025212065)) (node (lf 17249050869) (lf 999877188910710798) (lf 17249050869) (lf 17249050869))) (node (node (lf 1318945) (lf 1144021519816441908) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268019740704) (lf 891789700019830796) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835916005) (lf 5903624711100845686792) (lf 136904835916005) (lf 136904835916005)) (node (lf 1157564759124410560) (lf 129752305074196) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 792718202181648410) (lf 1204357)) (node (lf 123708011454617) (lf 117660831318102) (lf 123708011454617) (lf 123708011454617)) (node (lf 21744091220) (lf 1112518859728715788) (lf 21744091220) (lf 21744091220)) (node (lf 893035) (lf 9445426594857286320136) (lf 893035) (lf 893035))) (node (node (lf 918828892453707914) (lf 3440961) (lf 8560289137286418513952) (lf 918828892453707914)) (node (lf 3288702989) (lf 12483166266) (lf 3288702989) (lf 3288702989)) (node (lf 7852499029) (lf 990890334647713818) (lf 7852499029) (lf 7852499029)) (node (lf 70926084202577) (lf 5903624713299868942348) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14429642899) (lf 3309935) (lf 14898937936) (lf 14429642899)) (node (lf 1466531) (lf 1008916278968844328) (lf 1466531) (lf 1466531)) (node (lf 9298154428528259072156) (lf 1112510067527876678) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2039929) (lf 8707863078881247084556) (lf 2039929) (lf 2039929))) (node (node (lf 10805813397) (lf 17046790270) (lf 10805813397) (lf 10805813397)) (node (lf 12953493677) (lf 135804450734131) (lf 12953493677) (lf 12953493677)) (node (lf 7315726437) (lf 1044957171353976926) (lf 7315726437) (lf 7315726437)) (node (lf 141304358887615) (lf 8781695092272004923406) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1062934181703188506) (lf 1105927)) (node (lf 3154452519) (lf 139651063988336) (lf 3154452519) (lf 3154452519)) (node (lf 127556839325832) (lf 990869989521514510) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129722662957) (lf 8707655911099364409352) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5570207763) (lf 3244363) (lf 11811815472) (lf 5570207763)) (node (lf 7449468967) (lf 14362214486) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951430) (lf 10737836064) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007715) (lf 8707556834106585333772) (lf 1007715) (lf 1007715))) (node (node (lf 88520954912905) (lf 3506553) (lf 1153049056546455632) (lf 88520954912905)) (node (lf 1515671) (lf 109962706419756) (lf 1515671) (lf 1515671)) (node (lf 140202833862875) (lf 122057803939920) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389615675) (lf 9445399576558056931342) (lf 8389615675) (lf 8389615675))) (node (node (lf 52231030448159) (lf 878300893987373086) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362592315) (lf 891811141637423112) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798918) (lf 1153057310131617900) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 70927023808577) (lf 8560009907512451268628) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355901063) (lf 3326241) (lf 8781650062872800903194) (lf 13355901063)) (node (lf 3825541129) (lf 95667980976156) (lf 3825541129) (lf 3825541129)) (node (lf 1925339) (lf 81369229582356) (lf 1925339) (lf 1925339)) (node (lf 1135037413527748780) (lf 122054918258696) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 29139004497941) (lf 3490135) (lf 8560289146082511536176) (lf 29139004497941)) (node (lf 1071953480082833550) (lf 8264898033328603856920) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16846135515) (lf 1153057305031344160) (lf 16846135515) (lf 16846135515)) (node (lf 1859763) (lf 8117360102938608271372) (lf 1859763) (lf 1859763))) (node (node (lf 10404368998033204142098) (lf 10470121500) (lf 130857722298476) (lf 10404368998033204142098)) (node (lf 4362543145) (lf 9150593972437638709312) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329693) (lf 16577691740) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419804) (lf 96766553096206) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122608365609119) (lf 1026927928967725100) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 1062924286836965384) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 5903597689503081414664) (lf 1908841) (lf 1908841)) (node (lf 116061638501487749844697152) (lf 8707754996888236507156) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 900812293645844612) (lf 3375413) (lf 999887084515360800) (lf 900812293645844612)) (node (lf 8560118009301034123400) (lf 98967589650476) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 184725470445649) (lf 1071938082557026324) (lf 184725470445649) (lf 184725470445649)) (node (lf 131407411994799) (lf 9445777875628221857800) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230220957885309074) (lf 3359079) (lf 130855172161606) (lf 7822230220957885309074)) (node (lf 11216124835161333661736) (lf 864776897878818844) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 68725718556701) (lf 1112511165563125808) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114389) (lf 1044912086343876620) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237069837) (lf 1638539) (lf 9445804944504986124382) (lf 51129237069837)) (node (lf 1531963) (lf 139651399532656) (lf 1531963) (lf 1531963)) (node (lf 123709958095008) (lf 16577839214) (lf 123709958095008) (lf 123709958095008)) (node (lf 139104664527069) (lf 1152999578523009038) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342749209) (lf 963877535526600768) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 76973800554508) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835915945) (lf 81372987424776) (lf 136904835915945) (lf 136904835915945)) (node (lf 1157563659344150720) (lf 8560280123490093989908) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 8560081968405024210970) (lf 1204359)) (node (lf 1008911880453079196) (lf 1117015865977405536) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 1112519959240359948) (lf 1630279) (lf 1630279)) (node (lf 876643) (lf 8117288043145546956808) (lf 876643) (lf 876643))) (node (node (lf 148436083138566) (lf 3195205) (lf 8707908125872637149216) (lf 148436083138566)) (node (lf 11879686285) (lf 12885819456) (lf 11879686285) (lf 11879686285)) (node (lf 121510330785941) (lf 1044933530176258074) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129722695729) (lf 8117234002149041668108) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 3482023) (lf 17180917840) (lf 1253401)) (node (lf 11363716797751741530132) (lf 1117002670025932840) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332690034719) (lf 1071965574978715718) (lf 53332690034719) (lf 53332690034719)) (node (lf 13872496543863466164280) (lf 8781695091172493295628) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832378013) (lf 878307490654584856) (lf 14832378013) (lf 14832378013)) (node (lf 16980123821) (lf 1112466082901360648) (lf 16980123821) (lf 16980123821)) (node (lf 958565) (lf 1071978764487606323) (lf 958565) (lf 958565)) (node (lf 9445881521099734106334) (lf 7305604288900155785236) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3473689) (lf 122056126218266) (lf 4764803079)) (node (lf 15503532199) (lf 1144052853146370172) (lf 15503532199) (lf 15503532199)) (node (lf 22146793562) (lf 1044913185855266830) (lf 22146793562) (lf 22146793562)) (node (lf 13429788193594314407980) (lf 8191246156226359771144) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10134659219) (lf 3178833) (lf 1062946276331094064) (lf 10134659219)) (node (lf 61026049777679) (lf 139653010145376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794139) (lf 1112510064977739808) (lf 1794139) (lf 1794139)) (node (lf 2056437) (lf 7305631306099873546252) (lf 2056437) (lf 2056437))) (node (node (lf 6789122479188201341064) (lf 3391869) (lf 122060555403356) (lf 6789122479188201341064)) (node (lf 1466519) (lf 1008900882047959084) (lf 1466519) (lf 1466519)) (node (lf 140202833862815) (lf 129749620490291) (lf 140202833862815) (lf 140202833862815)) (node (lf 8255135803) (lf 8117261024846317568014) (lf 8255135803) (lf 8255135803))) (node (node (lf 52228882882575) (lf 1134993976845107230) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341807) (lf 9127223304) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777123) (lf 6493884492663606050824) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889590897) (lf 7305703368091958116372) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1188972293469052934) (lf 3326245) (lf 792721500716531744) (lf 1188972293469052934)) (node (lf 89464347826477860678582280) (lf 123155906297886) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15906611405) (lf 12013699092) (lf 15906611405) (lf 15906611405)) (node (lf 62129856929839) (lf 140746616209416) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10182836931263069331474) (lf 3195229) (lf 8781695110963702595632) (lf 10182836931263069331474)) (node (lf 1450033) (lf 9371900836136794882072) (lf 1450033) (lf 1450033)) (node (lf 14967070875) (lf 1112497971423395888) (lf 14967070875) (lf 14967070875)) (node (lf 8389599349) (lf 8781442889593360089100) (lf 8389599349) (lf 8389599349))) (node (node (lf 120407194837147) (lf 11275427880) (lf 8707863122861712195676) (lf 120407194837147)) (node (lf 8120639529) (lf 9298276011418640646208) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329633) (lf 16577708126) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768237) (lf 8707655914397899292686) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606218043535) (lf 878307492533633076) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 806222408020246540) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 78074452492296) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358969569) (lf 999880487445594132) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1155211) (lf 3522869) (lf 1153009474127659040) (lf 1155211)) (node (lf 163831125229612) (lf 123156845821996) (lf 163831125229612) (lf 163831125229612)) (node (lf 5704933395) (lf 1153019920830693396) (lf 5704933395) (lf 5704933395)) (node (lf 1144045712696983758) (lf 5903597691702104670220) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 3506535) (lf 8707854103567829532742) (lf 1237015)) (node (lf 864788446912544936) (lf 1117002669220626460) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492372788973043740) (lf 1062947930162167856) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549813) (lf 120955675049996) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 14362894422) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325083) (lf 9298276029010826690656) (lf 12819325083) (lf 12819325083)) (node (lf 6913040483) (lf 999920069864292403) (lf 6913040483) (lf 6913040483)) (node (lf 2089087) (lf 129751902421006) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293661) (lf 1116999922857476160) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953526433) (lf 9396215820) (lf 12953526433) (lf 12953526433)) (node (lf 128108474212521) (lf 8707529810309797806088) (lf 128108474212521) (lf 128108474212521)) (node (lf 3252619) (lf 8781650059574266019860) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 3260687) (lf 108861986488346) (lf 1597579)) (node (lf 3557138473) (lf 125357412712548) (lf 3557138473) (lf 3557138473)) (node (lf 8486466157489772093634) (lf 806225706689396750) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 8781370829800298774536) (lf 16846266603) (lf 16846266603))) (node (node (lf 783713206178758790) (lf 3342661) (lf 9445795903220870905888) (lf 783713206178758790)) (node (lf 129754184654988) (lf 14228717652) (lf 129754184654988) (lf 129754184654988)) (node (lf 134154714497172) (lf 1071955127940530202) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084153425) (lf 5903651734897633214476) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 31337759285257) (lf 3506547) (lf 1071977664975962192) (lf 31337759285257)) (node (lf 516153) (lf 1008898683024703528) (lf 516153) (lf 516153)) (node (lf 52232909938719) (lf 655411) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445854497302812360888) (lf 9445804899425009385484) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14832345229) (lf 878288799225069596) (lf 14832345229) (lf 14832345229)) (node (lf 16979959965) (lf 666607519627640840) (lf 16979959965) (lf 16979959965)) (node (lf 129757943210210) (lf 1071984262045827123) (lf 129757943210210) (lf 129757943210210)) (node (lf 9408965512754617893054) (lf 8559982885914686996500) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764917767) (lf 3195163) (lf 140747824168986) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 13423018008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925325) (lf 1153019920428040206) (lf 1925325) (lf 1925325)) (node (lf 139104127639725) (lf 9127460872) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161207443) (lf 3293521) (lf 127555160834096) (lf 14161207443)) (node (lf 131403519221927) (lf 16912449648) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241869851) (lf 1062937480237834272) (lf 6241869851) (lf 6241869851)) (node (lf 2056439) (lf 8191075021639542636556) (lf 2056439) (lf 2056439))) (node (node (lf 828750302635262088) (lf 3359103) (lf 140752253354076) (lf 828750302635262088)) (node (lf 1368215) (lf 9371810776238875213870) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 130849266335795) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980598971) (lf 720654011073822734) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357615255) (lf 1026927928699289640) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341871) (lf 990890333439754248) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 8117197971152999383048) (lf 128108608413863) (lf 128108608413863)) (node (lf 70926889525313) (lf 8191147083631627206676) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 145138219417609) (lf 3244331) (lf 8560081971703559094304) (lf 145138219417609)) (node (lf 101716705222793) (lf 94569274638376) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040714439) (lf 1112510064172433428) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 8781641045777941495816) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108257235091) (lf 3162463) (lf 999907975236288582) (lf 117108257235091)) (node (lf 62125695688745) (lf 900812294920142876) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810525) (lf 16577331248) (lf 1810525) (lf 1810525)) (node (lf 8389566565) (lf 8191246158425383026700) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618171440365453450) (lf 11678081070) (lf 8781695135152958406748) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 1026943873765376096) (lf 12416622745) (lf 12416622745)) (node (lf 70925010214945) (lf 16577790056) (lf 70925010214945) (lf 70925010214945)) (node (lf 16980599021) (lf 8191246159524894654478) (lf 16980599021) (lf 16980599021))) (node (node (lf 8191210140627843104918) (lf 1035935128759353396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862469153) (lf 720652914179440652) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129454227497) (lf 8707502788712033533960) (lf 62129454227497) (lf 62129454227497)) (node (lf 141304224751809) (lf 1153002877057892372) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 17985404941) (lf 3473719) (lf 129753110380576) (lf 17985404941)) (node (lf 163834346553390) (lf 105564793733166) (lf 163834346553390) (lf 163834346553390)) (node (lf 14430150867) (lf 792718200235491354) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712428351662) (lf 78074720927756) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5838659603) (lf 3195245) (lf 8707863110767084290118) (lf 5838659603)) (node (lf 105564995961000) (lf 1008892085954936860) (lf 105564995961000) (lf 105564995961000)) (node (lf 123709890928797) (lf 1112519961656279088) (lf 123709890928797) (lf 123709890928797)) (node (lf 991351) (lf 130851279847436) (lf 991351) (lf 991351))) (node (node (lf 121506840682651) (lf 15436177510) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953542829) (lf 1135043453861691504) (lf 12953542829) (lf 12953542829)) (node (lf 15369789603) (lf 1062970470351863900) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 8560280120191559106574) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625756967207516225560) (lf 123158725681248) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115288670369) (lf 999876089398845452) (lf 106115288670369) (lf 106115288670369)) (node (lf 1049465172316979368) (lf 7305604282303086018568) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3514795) (lf 9445795896623801139220) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 17314234374) (lf 3227913) (lf 8560009910810986151962) (lf 17314234374)) (node (lf 123705863954585) (lf 1035944475614822484) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 1062926485121556492) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 8559982879317617229832) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 3350935) (lf 8707854082677108604960) (lf 774704907278172292)) (node (lf 368653) (lf 12080513076) (lf 368653) (lf 368653)) (node (lf 1744981) (lf 10335182874) (lf 1744981) (lf 1744981)) (node (lf 70926084202601) (lf 8781289767206029213708) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268893319) (lf 3211631) (lf 9445777909713082318918) (lf 10268893319)) (node (lf 417811) (lf 900814494748737576) (lf 417811) (lf 417811)) (node (lf 8265136760400524181660) (lf 16577511494) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089207) (lf 8781641047976964751372) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230797) (lf 16644595832) (lf 121506572230797) (lf 121506572230797)) (node (lf 12550774941) (lf 135800423866400) (lf 12550774941) (lf 12550774941)) (node (lf 7315693667) (lf 1153042459476590643) (lf 7315693667) (lf 7315693667)) (node (lf 141304358985951) (lf 8781650056275731136526) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 10000343173) (lf 3522835) (lf 990876586591518746) (lf 10000343173)) (node (lf 160535408902184) (lf 1117019164512288870) (lf 160535408902184) (lf 160535408902184)) (node (lf 128106595147913) (lf 1112485874513608718) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 8117360100739585015816) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1204243) (lf 3342663) (lf 8191246178216592326704) (lf 1204243)) (node (lf 34637904994319) (lf 123159530176596) (lf 34637904994319) (lf 34637904994319)) (node (lf 12618104422856248672278) (lf 87966299349024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 111225898279995991999184944) (lf 8117261023746805940236) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 88520954929301) (lf 3424633) (lf 1153043558988234832) (lf 88520954929301)) (node (lf 1515699) (lf 864785693971841068) (lf 1515699) (lf 1515699)) (node (lf 12913288357932669026334) (lf 120954265763920) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 8523849851) (lf 8117234003248553295886) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022421519) (lf 107212853608476) (lf 18144022421519) (lf 18144022421519)) (node (lf 1135009372759752860) (lf 720650710592782344) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 61029942616135) (lf 1071986465699643500) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023841345) (lf 87970862596116) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 9445723842328297963546) (lf 10134610055)) (node (lf 3825606697) (lf 10201464856) (lf 3825606697) (lf 3825606697)) (node (lf 1695883) (lf 1112477078823108628) (lf 1695883) (lf 1695883)) (node (lf 1067481769849749676) (lf 1071931485487497224) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29138736029715) (lf 3408215) (lf 8560280138883256778800) (lf 29138736029715)) (node (lf 131404458745999) (lf 7084252369413516525592) (lf 131404458745999) (lf 131404458745999)) (node (lf 104576584825608357357961242) (lf 1112519960582537248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056403) (lf 7305703363693911605260) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 3309953) (lf 129757942218856) (lf 50031738740763)) (node (lf 4362543157) (lf 1008905280094470196) (lf 4362543157) (lf 4362543157)) (node (lf 9371950412022486253726) (lf 14764703795) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2072701) (lf 9445453619753585475598) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326807) (lf 878300894926897196) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114341567) (lf 1112516660436992008) (lf 17114341567) (lf 17114341567)) (node (lf 9076843046387410583718) (lf 9445363544462503018504) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 70926084087873) (lf 8117459186528457113620) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 110512261243017) (lf 3211569) (lf 8707755003485306273824) (lf 110512261243017)) (node (lf 1044936280432255142) (lf 125355600674856) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 184725470445649) (lf 1062947928283119636) (lf 184725470445649) (lf 184725470445649)) (node (lf 13503521126143666995246) (lf 9445732839631948070920) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117110136316053) (lf 3440993) (lf 122059079008326) (lf 117110136316053)) (node (lf 11215908654132681343016) (lf 810733702350274588) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725987057749) (lf 999895880608145456) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852433461) (lf 9395896332) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521691) (lf 13087752250) (lf 8781695136252470034526) (lf 51129505521691)) (node (lf 12416524441) (lf 1117019164847833190) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490593) (lf 15972810803) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224653533) (lf 1044913185855504398) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18144022470681) (lf 107214866874426) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664302850080) (lf 1112497969007476748) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 128108608659657) (lf 6493920521460625080328) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770506747171569856) (lf 130851816718356) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 96767358402586) (lf 1335429)) (node (lf 864779649745649816) (lf 1026943873429831776) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 2654292) (lf 1071933684510515212) (lf 2654292) (lf 2654292)) (node (lf 7449960547) (lf 7305631303900850290696) (lf 7449960547) (lf 7449960547))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 8707863089876363362336) (lf 7527046286980775231620)) (node (lf 7315267629) (lf 13423345728) (lf 7315267629) (lf 7315267629)) (node (lf 6241820693) (lf 1112510064575086618) (lf 6241820693) (lf 6241820693)) (node (lf 70926084202545) (lf 7305577262904345001996) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546503) (lf 3342703) (lf 15570108496) (lf 10671546503)) (node (lf 1466515) (lf 1026930677478359080) (lf 1466515) (lf 1466515)) (node (lf 9298167940976408625308) (lf 999907980940656710) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 13872528070710259515496) (lf 8781650055176219508748) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506840682645) (lf 17047249022) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953493661) (lf 129754385539180) (lf 12953493661) (lf 12953493661)) (node (lf 860261) (lf 1112516666208354398) (lf 860261) (lf 860261)) (node (lf 141304358756543) (lf 9445777878926756741134) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 1071941381092147226) (lf 1006706695)) (node (lf 6912548903) (lf 1135043454868357240) (lf 6912548903) (lf 6912548903)) (node (lf 127556839325832) (lf 990890333842407438) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930605) (lf 8781442887394336833544) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1812127763) (lf 3260747) (lf 990888681219424304) (lf 1812127763)) (node (lf 4228243471) (lf 125359358771296) (lf 4228243471) (lf 4228243471)) (node (lf 1108007568553951382) (lf 12013797408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 811091) (lf 8781343810401557757964) (lf 811091) (lf 811091))) (node (node (lf 101715631349909) (lf 3187075) (lf 1071986461069115472) (lf 101715631349909)) (node (lf 2023609) (lf 1117002670294368300) (lf 2023609) (lf 2023609)) (node (lf 140202833862871) (lf 122053777408080) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833435) (lf 6493947546356924235790) (lf 8523833435) (lf 8523833435))) (node (node (lf 17044242358287) (lf 954870333990141982) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362592303) (lf 74772159815688) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563847118798886) (lf 1153052358504087662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70927023743073) (lf 8707583860102396117012) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 8707908122574102265882) (lf 13356032135)) (node (lf 7046766601) (lf 116558702215196) (lf 7046766601) (lf 7046766601)) (node (lf 1794187) (lf 98416223453204) (lf 1794187) (lf 1794187)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 3539287) (lf 8707863098672456384560) (lf 46731190542357)) (node (lf 1071961176731410574) (lf 8265006119719660945432) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832853147) (lf 891809487940640816) (lf 14832853147) (lf 14832853147)) (node (lf 1728691) (lf 8191147079233580695564) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426366930962) (lf 13087506460) (lf 140753327095916) (lf 10404369013426366930962)) (node (lf 4362543129) (lf 9298167925027583557696) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051105) (lf 14898937907) (lf 53332690051105) (lf 53332690051105)) (node (lf 14020102025499227619436) (lf 8117360104038119899150) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 87421577519247) (lf 107213927350316) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 1071931485487259656) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243941) (lf 6493893499862860808200) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304359002361) (lf 8781541973183208931348) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 7379454317793297612932) (lf 3391797) (lf 1044923081460154400) (lf 7379454317793297612932)) (node (lf 1044936280432255112) (lf 102266124582956) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 184725470445649) (lf 1071955127537877012) (lf 184725470445649) (lf 184725470445649)) (node (lf 140203773485231) (lf 8781713103371979554824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230218758660702340) (lf 3408231) (lf 140750776959046) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 954873082634993692) (lf 97318524526761) (lf 97318524526761)) (node (lf 12839492374438441861204) (lf 1044931877552939056) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114357) (lf 1062926485121794060) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888187405) (lf 1638595) (lf 8781713156148537688168) (lf 18143888187405)) (node (lf 4228341787) (lf 1117015860944175200) (lf 4228341787) (lf 4228341787)) (node (lf 1153045214564941984) (lf 17181335680) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16980549869) (lf 120955809267726) (lf 16980549869) (lf 16980549869))) (node (node (lf 53328528793625) (lf 1008911878976176192) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744817) (lf 135799081926668) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608430249) (lf 8117233999950018412552) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162371) (lf 8707854076080038838292) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 8707655920994969059354) (lf 1597575)) (node (lf 1008911880453079192) (lf 1135030264486920288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 179227241136199) (lf 1153019920293822476) (lf 179227241136199) (lf 179227241136199)) (node (lf 1007723) (lf 8191075019440519381000) (lf 1007723) (lf 1007723))) (node (node (lf 148437156880390) (lf 3227973) (lf 8781695102167609573408) (lf 148437156880390)) (node (lf 15906250925) (lf 136352327729216) (lf 15906250925) (lf 15906250925)) (node (lf 134705007206549) (lf 1112516661644951578) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084186193) (lf 8559955859918876213260) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13745439023113) (lf 3359091) (lf 999920069864292432) (lf 13745439023113)) (node (lf 12416622741) (lf 8412670153098246389800) (lf 12416622741) (lf 12416622741)) (node (lf 69825498701911) (lf 1112519963132674118) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956283625) (lf 9445777877827245113356) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312397) (lf 954870333587488792) (lf 10537312397) (lf 10537312397)) (node (lf 16980123805) (lf 806222407751811080) (lf 16980123805) (lf 16980123805)) (node (lf 130307766132963) (lf 1071978769118249054) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881521099734106302) (lf 693635711844433940) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543626759) (lf 3490073) (lf 127553684439066) (lf 1543626759)) (node (lf 11745419427) (lf 1144052856904466556) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 1044933529370951694) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845590572) (lf 8707754990291166740488) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403094675) (lf 3211601) (lf 1071953475720052784) (lf 10403094675)) (node (lf 61027123585039) (lf 15301738596) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376104027) (lf 999887084515123232) (lf 6376104027) (lf 6376104027)) (node (lf 2007267) (lf 720652911562194956) (lf 2007267) (lf 2007267))) (node (node (lf 720660063086346376) (lf 3416479) (lf 127558113624156) (lf 720660063086346376)) (node (lf 1564839) (lf 9371954890327439704108) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 129754385449040) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114833147) (lf 8559982882616152113166) (lf 17114833147) (lf 17114833147))) (node (node (lf 52231030431759) (lf 1144001176099864606) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228341791) (lf 12013600776) (lf 4228341791) (lf 4228341791)) (node (lf 128108608643271) (lf 7305541231908302716936) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889590881) (lf 792714903646765076) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 145137145552902) (lf 3457321) (lf 96767761055776) (lf 145137145552902)) (node (lf 97318121824393) (lf 125354929586206) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 990873288056397844) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574823) (lf 8191345235418162102280) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182981046451145187346) (lf 3244381) (lf 8781713125362212110384) (lf 10182981046451145187346)) (node (lf 26941189365801) (lf 7895918118056491204636) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569883) (lf 11811577904) (lf 14698569883) (lf 14698569883)) (node (lf 8121131109) (lf 891789697402585100) (lf 8121131109) (lf 8121131109))) (node (node (lf 6862900449933387776138) (lf 13087604776) (lf 8781650099156684619868) (lf 6862900449933387776138)) (node (lf 8120639513) (lf 1008922878186094676) (lf 8120639513) (lf 8120639513)) (node (lf 70925010313297) (lf 15570108467) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768221) (lf 8781442890692871716878) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122608365592719) (lf 954870335466537012) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356162593) (lf 806225706555179020) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243881) (lf 8117206978352254140424) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304358969537) (lf 1044916484390387732) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1171595) (lf 3359031) (lf 120957017227296) (lf 1171595)) (node (lf 163834346455084) (lf 125355869110316) (lf 163834346455084) (lf 163834346455084)) (node (lf 6107619411) (lf 720660606197432346) (lf 6107619411) (lf 6107619411)) (node (lf 1144045712696983726) (lf 6493893502061884063756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677910035) (lf 3539303) (lf 8781641079862801956934) (lf 1677910035)) (node (lf 864788446912544936) (lf 8265096193911231774748) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441811996) (lf 1062946277069520944) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443547861) (lf 122055186694156) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521223397525) (lf 15033524320) (lf 88521223397525) (lf 88521223397525)) (node (lf 16845856923) (lf 9372063005305799114848) (lf 16845856923) (lf 16845856923)) (node (lf 7181475939) (lf 999920075568562268) (lf 7181475939) (lf 7181475939)) (node (lf 70927023726687) (lf 130851414065166) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53330676293657) (lf 1135012668542779456) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953460897) (lf 16577036300) (lf 12953460897) (lf 12953460897)) (node (lf 136904835670185) (lf 8781316786604770230280) (lf 136904835670185) (lf 136904835670185)) (node (lf 3318163) (lf 8707908119275567382548) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 8117459189826991996954) (lf 1597587)) (node (lf 6778363945) (lf 1117018065000661092) (lf 6778363945) (lf 6778363945)) (node (lf 7896134315035445444742) (lf 1112470481350590478) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 9445453616455050592264) (lf 16040943843) (lf 16040943843))) (node (node (lf 927828394254614662) (lf 3162439) (lf 9445804910420125663264) (lf 927828394254614662)) (node (lf 1433647) (lf 15034024032) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 1112519960179884058) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084153393) (lf 6493947545257412608012) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 31338296188937) (lf 3539315) (lf 1153042459476590672) (lf 31338296188937)) (node (lf 516135) (lf 8264925065921484406828) (lf 516135) (lf 516135)) (node (lf 69825364451359) (lf 1466448) (lf 69825364451359) (lf 69825364451359)) (node (lf 1153058410315284664) (lf 5682263785514463297550) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117288054694580748428) (lf 878300893853155356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 864793395117523100) (lf 1112470480947937288) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 134155989721314) (lf 1071984266676387944) (lf 134155989721314) (lf 134155989721314)) (node (lf 2105473) (lf 8707556838504631844884) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3244315) (lf 8191345245313766752282) (lf 9597689991)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (node (lf 1679499) (lf 806229005626982420) (lf 1679499) (lf 1679499)) (node (lf 130307497500845) (lf 990866690986868744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161240211) (lf 3342673) (lf 129754184122416) (lf 14161240211)) (node (lf 105015240155279) (lf 17046683760) (lf 105015240155279) (lf 105015240155279)) (node (lf 8255168603) (lf 1062947929088426016) (lf 8255168603) (lf 8255168603)) (node (lf 2023651) (lf 8560009903114404757516) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 3383707) (lf 127558247841886) (lf 1269787)) (node (lf 2023591) (lf 954858786031042606) (lf 2023591) (lf 2023591)) (node (lf 8265145767599913156766) (lf 130853897093200) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816747) (lf 87970459942926) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 107213658914856) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 1112510063367127048) (lf 8523341855) (lf 8523341855)) (node (lf 131407143526599) (lf 8190984947447971807240) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926889394241) (lf 8560081965106489327636) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 92919001325703) (lf 3309867) (lf 8707655924293503942688) (lf 92919001325703)) (node (lf 128105521225897) (lf 95668786282536) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165199) (lf 999897533499818004) (lf 13893165199) (lf 13893165199)) (node (lf 61030076833839) (lf 9445723832432693313544) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117108525670547) (lf 3211615) (lf 1044943972181082182) (lf 117108525670547)) (node (lf 62126769446959) (lf 7084324429206577840156) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332555817045) (lf 990888681219186736) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389566549) (lf 8560181039900245147660) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618172539877081226) (lf 13087653934) (lf 9445777921807710224476) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 1035953272043389028) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976450695248) (lf 15838576691) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16980599005) (lf 9445624756539425865742) (lf 16980599005) (lf 16980599005))) (node (node (lf 8191210140627843104910) (lf 107214464221236) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11806492703664705568816) (lf 806241099718197260) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500738601) (lf 8781289765007005958152) (lf 66527500738601) (lf 66527500738601)) (node (lf 141304224555201) (lf 120956211920916) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 17985536013) (lf 3522871) (lf 130852622024736) (lf 17985536013)) (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 792718204798894106) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 8117206980551277395980) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838725143) (lf 3244397) (lf 8781650087062056714310) (lf 5838725143)) (node (lf 105564995944616) (lf 9150593952646429409308) (lf 105564995944616) (lf 105564995944616)) (node (lf 139103322218653) (lf 1153019922709741616) (lf 139103322218653) (lf 139103322218653)) (node (lf 1040503) (lf 140746884644876) (lf 1040503) (lf 1040503))) (node (node (lf 86322065875085) (lf 15436636262) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953542813) (lf 1144050653250650224) (lf 12953542813) (lf 12953542813)) (node (lf 15772475619) (lf 1112518865097424988) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634616894) (lf 8707854072781503954958) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756967207516209176) (lf 13423370352) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197695665) (lf 999897532962947084) (lf 141300197695665) (lf 141300197695665)) (node (lf 9150634525732254580904) (lf 693629114774667272) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 720660608143589402) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3326217) (lf 8707583863400931000346) (lf 1106053)) (node (lf 123708011454623) (lf 116561319690324) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 1062947927746248716) (lf 1728707) (lf 1728707)) (node (lf 7315742819) (lf 8707556831907562078216) (lf 7315742819) (lf 7315742819))) (node (node (lf 918820095354028164) (lf 3375425) (lf 8781641058972081029152) (lf 918820095354028164)) (node (lf 892973) (lf 136351522422836) (lf 892973) (lf 892973)) (node (lf 6241820755) (lf 12013748250) (lf 6241820755) (lf 6241820755)) (node (lf 62129856913489) (lf 9445372553860781031436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429659287) (lf 3260783) (lf 8781713137456840015942) (lf 14429659287)) (node (lf 1482931) (lf 8264916056523206393896) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344028) (lf 990900775847247923) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023655) (lf 9445723834631716569100) (lf 2023655) (lf 2023655))) (node (node (lf 14832345243) (lf 16912572540) (lf 14832345243) (lf 14832345243)) (node (lf 16980074669) (lf 2023475) (lf 16980074669) (lf 16980074669)) (node (lf 827491) (lf 1153042462899437660) (lf 827491) (lf 827491)) (node (lf 141304358985919) (lf 9445732842930482954254) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 999883785980477466) (lf 10000375941)) (node (lf 160535408967724) (lf 136352529055856) (lf 160535408967724) (lf 160535408967724)) (node (lf 15570903238) (lf 9529876494) (lf 15570903238) (lf 15570903238)) (node (lf 68726792478821) (lf 8191147077034557440008) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1543675923) (lf 3162443) (lf 8560181059691454447664) (lf 1543675923)) (node (lf 61026184060943) (lf 125358553464916) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 87968916832288) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007733) (lf 8191048000041778364428) (lf 1007733) (lf 1007733))) (node (node (lf 84122774184073) (lf 3449251) (lf 1062977062656868432) (lf 84122774184073)) (node (lf 1564857) (lf 1026930677746794540) (lf 1564857) (lf 1564857)) (node (lf 12913288357932668993566) (lf 135804450734160) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 8389615723) (lf 8559955861018387841038) (lf 8389615723) (lf 8389615723))) (node (node (lf 34636831121423) (lf 1116999920441557020) (lf 34636831121423) (lf 34636831121423)) (node (lf 1135012671294636188) (lf 792708304630841352) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 61029808365639) (lf 1112519965682810988) (lf 61029808365639) (lf 61029808365639)) (node (lf 70927023808625) (lf 8117288049742616723476) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11208351879) (lf 3178785) (lf 8560289133987883630618) (lf 11208351879)) (node (lf 3288670217) (lf 139648178307096) (lf 3288670217) (lf 3288670217)) (node (lf 1794243) (lf 792714901700608020) (lf 1794243) (lf 1794243)) (node (lf 1135037413930401964) (lf 1152996279988125704) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46730922074131) (lf 3424599) (lf 8707854091473201627184) (lf 46730922074131)) (node (lf 855780697969049742) (lf 7822122132363240767512) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967087323) (lf 1153009474127421472) (lf 14967087323) (lf 14967087323)) (node (lf 2056371) (lf 792710505600253964) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707987) (lf 10201686040) (lf 130857453863016) (lf 50031738707987)) (node (lf 3825639449) (lf 109964048597056) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 14765416540) (lf 1843297) (lf 1843297)) (node (lf 70926889607277) (lf 7305703364793423233038) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 105014166282383) (lf 109964250415148) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 1062924286098300936) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266164902) (lf 5460875831733246869512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 116061638510497148659695712) (lf 8191246162823429537812) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 756688309476966532) (lf 3309873) (lf 10738073632) (lf 756688309476966532)) (node (lf 1044931881915957384) (lf 11275206696) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 22549364817) (lf 1062930883906732052) (lf 22549364817) (lf 22549364817)) (node (lf 13503584177088541573166) (lf 8707908112678497615880) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 127556637229126) (lf 6641530511650192507012)) (node (lf 11216124826914795126824) (lf 837755300114546716) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332555767837) (lf 999897535378866224) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980582645) (lf 990868890010124300) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 12886040640) (lf 9445777922907221852254) (lf 15944730714125)) (node (lf 16711622825) (lf 136352864600176) (lf 16711622825) (lf 16711622825)) (node (lf 141302345474209) (lf 15973376110) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050861) (lf 1062927584633421838) (lf 17249050861) (lf 17249050861))) (node (node (lf 35736342749213) (lf 1144021520219095098) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575601) (lf 76971183071244) (lf 12953575601) (lf 12953575601)) (node (lf 128108608659625) (lf 7305577260705321746440) (lf 128108608659625) (lf 128108608659625)) (node (lf 1157564759124213952) (lf 140747421515796) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 8117360110635189665818) (lf 1597573)) (node (lf 1008894837821505688) (lf 123158389456992) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 2654308) (lf 1071955127001006092) (lf 2654308) (lf 2654308)) (node (lf 8255299691) (lf 720650712538939400) (lf 8255299691) (lf 8255299691))) (node (node (lf 1171471) (lf 3547567) (lf 8781650066171335786528) (lf 1171471)) (node (lf 59926672416781) (lf 123158187999296) (lf 59926672416781) (lf 59926672416781)) (node (lf 7852433429) (lf 999897533902471194) (lf 7852433429) (lf 7852433429)) (node (lf 62129856716849) (lf 666609716033650700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429708439) (lf 3441009) (lf 15838576720) (lf 14429708439)) (node (lf 1482805) (lf 1035937876733116456) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 1062958375723958342) (lf 1826911) (lf 1826911)) (node (lf 113643749955258445950943288) (lf 9445732841830971326476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805813389) (lf 878287699444989976) (lf 10805813389) (lf 10805813389)) (node (lf 16980123829) (lf 135805658841139) (lf 16980123829) (lf 16980123829)) (node (lf 7852630117) (lf 1062971569863491678) (lf 7852630117) (lf 7852630117)) (node (lf 140204578824415) (lf 5903651739295679725588) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543577607) (lf 3375385) (lf 1153006175592775706) (lf 1543577607)) (node (lf 6912598055) (lf 1135043458626453624) (lf 6912598055) (lf 6912598055)) (node (lf 15570903176) (lf 990869991333789710) (lf 15570903176) (lf 15570903176)) (node (lf 68726792429613) (lf 108860778528776) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5570256915) (lf 3293515) (lf 999895880608383024) (lf 5570256915)) (node (lf 7449600047) (lf 15033303136) (lf 7449600047) (lf 7449600047)) (node (lf 1108003719927611542) (lf 990879885126164512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 111830139851395718072385586) (lf 9445426597056309575692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715094446217) (lf 3219847) (lf 1153051255569743952) (lf 101715094446217)) (node (lf 1564851) (lf 8412670155297269645356) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 135804584968272) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833403) (lf 693632413309550606) (lf 8523833403) (lf 8523833403))) (node (node (lf 34636696870927) (lf 107212987826206) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362592287) (lf 98415418146824) (lf 4362592287) (lf 4362592287)) (node (lf 108203214755541699262988326) (lf 1153057310265835630) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70927023743041) (lf 8781370836397368541204) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1122313) (lf 3227941) (lf 8781713113267584204826) (lf 1122313)) (node (lf 31339370061833) (lf 10469900316) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925259) (lf 135799618797588) (lf 1925259) (lf 1925259)) (node (lf 62129856929895) (lf 129751499767816) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801155093) (lf 3490139) (lf 8781650074967428808752) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 8486457120597125791768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967070931) (lf 891811144321777712) (lf 14967070931) (lf 14967070931)) (node (lf 9224480056518695862450) (lf 8560081960708442816524) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404369013426501148690) (lf 10604339230) (lf 140753461313646) (lf 10404369013426501148690)) (node (lf 8120705081) (lf 9371954901322555981888) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329681) (lf 14899634270) (lf 70925010329681) (lf 70925010329681)) (node (lf 14020102025499227619420) (lf 8191147080333092323342) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 105014032031887) (lf 1135014320024813612) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 1071955126732570632) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 7305550239107557474312) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304359002337) (lf 9932767252) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 900812294652502150) (lf 3424565) (lf 1062937480238071840) (lf 900812294652502150)) (node (lf 3959808045) (lf 13423181868) (lf 3959808045) (lf 3959808045)) (node (lf 5839167571) (lf 1071938083161489428) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 9445795890026731372552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957683957892) (lf 3424615) (lf 8191345269503022563398) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 1026930676673052700) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839366271999406669852) (lf 1044933531652653104) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549861) (lf 1071933684510752780) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521685) (lf 14228217940) (lf 9445795942803289505896) (lf 51129505521685)) (node (lf 8254873627) (lf 1135030259722092640) (lf 8254873627) (lf 8254873627)) (node (lf 140752589668512) (lf 17180917879) (lf 140752589668512) (lf 140752589668512)) (node (lf 16980549853) (lf 122055320911886) (lf 16980549853) (lf 16980549853))) (node (node (lf 53330676293663) (lf 107215269527616) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744801) (lf 9395658764) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835899593) (lf 8191020976244990836744) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195139) (lf 8781641052375011262484) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3211535) (lf 8781442897289941483546) (lf 1204363)) (node (lf 1008911880453062808) (lf 1144037459983581280) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 179226167271430) (lf 1153057303689166860) (lf 179226167271430) (lf 179226167271430)) (node (lf 16040960235) (lf 8560009900915381501960) (lf 16040960235) (lf 16040960235))) (node (node (lf 148437157003279) (lf 3260741) (lf 9445777888822361391136) (lf 148437157003279)) (node (lf 130304007577741) (lf 138551351017536) (lf 130304007577741) (lf 130304007577741)) (node (lf 134155184283858) (lf 1062947928685772826) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084186161) (lf 8707529812508821061644) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18143619768329) (lf 3391859) (lf 1044956066809086032) (lf 18143619768329)) (node (lf 16443187381) (lf 8412724196293774934056) (lf 16443187381) (lf 16443187381)) (node (lf 53332690001951) (lf 1153030368271532102) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956185273) (lf 8781713105571002810380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572181645) (lf 1035935126880305176) (lf 121506572181645) (lf 121506572181645)) (node (lf 12148121757) (lf 666607515064238088) (lf 12148121757) (lf 12148121757)) (node (lf 134706081112293) (lf 1062977067421630568) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881521099733975230) (lf 84672327663636) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 129752707727386) (lf 2617368583)) (node (lf 15503515811) (lf 86871619387416) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 1062947927880466446) (lf 1679555) (lf 1679555)) (node (lf 13429788193594314358828) (lf 8781541966586139164680) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14161191059) (lf 3244369) (lf 120958090969136) (lf 14161191059)) (node (lf 91277957943850287122137102) (lf 139653278580836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241869907) (lf 1044923081459916832) (lf 6241869907) (lf 6241869907)) (node (lf 2007251) (lf 87970325725196) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635278484) (lf 3441021) (lf 129757136912476) (lf 828750302635278484)) (node (lf 1564823) (lf 9372080991117006307372) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 129750358917200) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599019) (lf 8707556835206096961550) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614550798358) (lf 878296496611885096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 16577003528) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 630578719991365640) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926889590849) (lf 96766955749396) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 145138219294726) (lf 3162411) (lf 8117360113933724549152) (lf 145138219294726)) (node (lf 128104984289447) (lf 10604118046) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906480269) (lf 990890334245060628) (lf 15906480269) (lf 15906480269)) (node (lf 62129856897071) (lf 8560280116893024223240) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981059645553156114) (lf 3277149) (lf 13288210502) (lf 10182981059645553156114)) (node (lf 62125695688749) (lf 8264852999531353325596) (lf 62125695688749) (lf 62125695688749)) (node (lf 16846119067) (lf 12013928496) (lf 16846119067) (lf 16846119067)) (node (lf 8121131093) (lf 108861046964236) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043492070650799079562) (lf 11543863340) (lf 9445732885811436437596) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 1026937276695609428) (lf 12953526453) (lf 12953526453)) (node (lf 53332555735073) (lf 15570722920) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249050875) (lf 108861181181966) (lf 17249050875) (lf 17249050875))) (node (node (lf 7010483411371519295630) (lf 1008913530995081268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 70922862583857) (lf 806229005090111500) (lf 70922862583857) (lf 70922862583857)) (node (lf 66527500754985) (lf 8190993954647226564616) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304358772929) (lf 1062930883168305172) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1269899) (lf 3408183) (lf 122056528871456) (lf 1269899)) (node (lf 1342130966965370924) (lf 11543642156) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5839151123) (lf 806232304564568090) (lf 5839151123) (lf 5839151123)) (node (lf 1076488969238724782) (lf 7305550241306580729868) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2080579607) (lf 3309929) (lf 9445723866517553774662) (lf 2080579607)) (node (lf 97318457409704) (lf 8265105201110486532124) (lf 97318457409704) (lf 97318457409704)) (node (lf 139103053766813) (lf 1112518862144634928) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443547829) (lf 127552744914956) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521223397517) (lf 15033983072) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 9372081019704308629600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 1044956066809086003) (lf 7181492323) (lf 7181492323)) (node (lf 69827243663455) (lf 140747018862606) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10625756950164884652056) (lf 1135014321366990912) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17248559281) (lf 990890333708189708) (lf 17248559281) (lf 17248559281)) (node (lf 1117020816129425608) (lf 9445399573259522048008) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326211) (lf 8781695095570539806740) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597603) (lf 3326223) (lf 8191246166121964421146) (lf 1597603)) (node (lf 6778429481) (lf 1135032463510175844) (lf 6778429481) (lf 6778429481)) (node (lf 8486430125394151096454) (lf 693632411363393550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 7305703361494888349704) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837190347636870) (lf 3211591) (lf 891809488611885104) (lf 927837190347636870)) (node (lf 3288719375) (lf 15302459492) (lf 3288719375) (lf 3288719375)) (node (lf 134155184283796) (lf 1153006175592538138) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129454063665) (lf 7305604284502109274124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330428900450345598996) (lf 3252619) (lf 1044957166320730192) (lf 10330428900450345598996)) (node (lf 319511) (lf 810742498443296812) (lf 319511) (lf 319511)) (node (lf 69825364418591) (lf 974928) (lf 69825364418591) (lf 69825364418591)) (node (lf 1121531563521933496) (lf 6493920524759159963662) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302559) (lf 954870333855924252) (lf 1302559) (lf 1302559)) (node (lf 1135012671697354924) (lf 693629112828510216) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 134156258156770) (lf 1112519965414375528) (lf 134156258156770) (lf 134156258156770)) (node (lf 70927023841401) (lf 8781343814799604269076) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10134560903) (lf 3277083) (lf 8560280126788628873242) (lf 10134560903)) (node (lf 3288670247) (lf 123155503644696) (lf 3288670247) (lf 3288670247)) (node (lf 1695939) (lf 1112473780288176148) (lf 1695939) (lf 1695939)) (node (lf 139104127393965) (lf 999873890375827464) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 130853695766576) (lf 7748434236364146507923)) (node (lf 131404458762415) (lf 138555109113976) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376087579) (lf 1062937480976498720) (lf 6376087579) (lf 6376087579)) (node (lf 2023635) (lf 8707583855704349605900) (lf 2023635) (lf 2023635))) (node (node (lf 32437673631771) (lf 3408255) (lf 129757271130206) (lf 32437673631771)) (node (lf 2023575) (lf 1135002771931398190) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194654) (lf 130849870561360) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816731) (lf 8117288046444081840142) (lf 17114816731) (lf 17114816731))) (node (node (lf 105014166282395) (lf 1116999921246863400) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 999873890375589896) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 8559919828922833928200) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926621089889) (lf 8707655917696434176020) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 92919001325701) (lf 3326251) (lf 8781442900588476366880) (lf 92919001325701)) (node (lf 128104984289417) (lf 105564391079976) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040845519) (lf 1044933529773604884) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324271) (lf 8560289124092278980616) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321931657349) (lf 3277151) (lf 1062958370958999622) (lf 86321931657349)) (node (lf 62125695672361) (lf 7822194192156302082076) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332555816989) (lf 990890336124108848) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389566517) (lf 8707754992490189996044) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 12080734260) (lf 8781713149551467921500) (lf 1286173)) (node (lf 12953526441) (lf 125357748256868) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976450695200) (lf 15839158380) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719085) (lf 9530114062) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627843072142) (lf 1116999922052169780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806492703664705568800) (lf 891789696731340812) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642281) (lf 9445372551661757775880) (lf 66528037642281) (lf 66528037642281)) (node (lf 141303956119745) (lf 122055723565076) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 147337511141389) (lf 3359035) (lf 140748226822176) (lf 147337511141389)) (node (lf 401453) (lf 11677859886) (lf 401453) (lf 401453)) (node (lf 14698602707) (lf 891811142845382682) (lf 14698602707) (lf 14698602707)) (node (lf 70926084202605) (lf 8190993956846249820172) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5838659591) (lf 3309933) (lf 9445732873716808532038) (lf 5838659591)) (node (lf 1466419) (lf 9371954881531346681884) (lf 1466419) (lf 1466419)) (node (lf 139103053717661) (lf 135802974240838) (lf 139103053717661) (lf 139103053717661)) (node (lf 974951) (lf 8191345237617185357836) (lf 974951) (lf 974951))) (node (node (lf 10537361557) (lf 1138800) (lf 10537361557) (lf 10537361557)) (node (lf 16980123835) (lf 1144052852273938544) (lf 16980123835) (lf 16980123835)) (node (lf 15504007331) (lf 1071977664975962163) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711701987074490430) (lf 8781641049076476379150) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88521357631641) (lf 138551888470140) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197695649) (lf 1112511163147206668) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117020816129196200) (lf 84671522357256) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3383707) (lf 87971265249306) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1138821) (lf 3178765) (lf 7305703371390492999706) (lf 1138821)) (node (lf 123708011454621) (lf 1035945575126450262) (lf 123708011454621) (lf 123708011454621)) (node (lf 1859779) (lf 1062926485860220940) (lf 1859779) (lf 1859779)) (node (lf 8255283307) (lf 8781343808202534502408) (lf 8255283307) (lf 8255283307))) (node (node (lf 918828891447050372) (lf 3408193) (lf 9445723845626832846880) (lf 918828891447050372)) (node (lf 7315234829) (lf 139650057355316) (lf 7315234829) (lf 7315234829)) (node (lf 5704933397) (lf 990876586591281178) (lf 5704933397) (lf 5704933397)) (node (lf 62129856913457) (lf 5682263784414951669772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 3285391) (lf 14764703824) (lf 10671546515)) (node (lf 1532083) (lf 8265006128515753967656) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811278492) (lf 990900781685899334) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023639) (lf 8560289126291302236172) (lf 2023639) (lf 2023639))) (node (node (lf 88521223348365) (lf 16913031292) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980074653) (lf 1466487) (lf 16980074653) (lf 16980074653)) (node (lf 7315726437) (lf 1044957166320730163) (lf 7315726437) (lf 7315726437)) (node (lf 141304358887647) (lf 8707908115977032499214) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 81373256810629) (lf 3227925) (lf 1044919782925271066) (lf 81373256810629)) (node (lf 1368103) (lf 138551552344176) (lf 1368103) (lf 1368103)) (node (lf 13490503816) (lf 12013649934) (lf 13490503816) (lf 13490503816)) (node (lf 68727060930661) (lf 8560081958509419560968) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812111379) (lf 3195211) (lf 8707755012281399296048) (lf 1812111379)) (node (lf 3154436111) (lf 14227996756) (lf 3154436111) (lf 3154436111)) (node (lf 122609976533143) (lf 135800424103968) (lf 122609976533143) (lf 122609976533143)) (node (lf 974931) (lf 8559982881516640485388) (lf 974931) (lf 974931))) (node (node (lf 88520954929289) (lf 3473785) (lf 1071984262045827152) (lf 88520954929289)) (node (lf 1515687) (lf 1035937877001551916) (lf 1515687) (lf 1515687)) (node (lf 12913288357382577635358) (lf 122052099571763) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 8389615707) (lf 8707529813608332689422) (lf 8389615707) (lf 8389615707))) (node (node (lf 52229017165839) (lf 1135014318951071772) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564735) (lf 806241099449761800) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 1153051258992459884) (lf 61029808136231) (lf 61029808136231)) (node (lf 70927023808609) (lf 8191075026037589147668) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13355835527) (lf 3277089) (lf 8707863086577828479002) (lf 13355835527)) (node (lf 7046832169) (lf 94568469331996) (lf 7046832169) (lf 7046832169)) (node (lf 1925315) (lf 891811142442729492) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 120955406614536) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004465171) (lf 3473751) (lf 8781641067768174051376) (lf 29139004465171)) (node (lf 1071961176731410598) (lf 8264843990133075312664) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832853203) (lf 1153019921635999776) (lf 14832853203) (lf 14832853203)) (node (lf 1859795) (lf 96766418878476) (lf 1859795) (lf 1859795))) (node (node (lf 10404224882845128286226) (lf 13087473688) (lf 140753058660456) (lf 10404224882845128286226)) (node (lf 8120639541) (lf 1008911877164236864) (lf 8120639541) (lf 8120639541)) (node (lf 53332690051153) (lf 14764925020) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889492573) (lf 792711605111881742) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606352326799) (lf 1008913530458210348) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 1062947927477813256) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 5682236760618164142088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 116061638510494949099438144) (lf 8560181044298291658772) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 900803497552822404) (lf 3326257) (lf 990879885126402080) (lf 900803497552822404)) (node (lf 1044936279962468488) (lf 95669054717996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 22549495889) (lf 1112518860265586708) (lf 22549495889) (lf 22549495889)) (node (lf 13503584177088541540398) (lf 8781695088973470040072) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 129755660517446) (lf 7822122132367603810436)) (node (lf 11216124835161333678124) (lf 8265006121918684200988) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 68725987057693) (lf 999895882286219312) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114405) (lf 999876089399083020) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069845) (lf 13087801408) (lf 8781713150650979549278) (lf 51129237069845)) (node (lf 16711622809) (lf 138551887888496) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668572) (lf 15972884590) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050845) (lf 1071934784022380558) (lf 17249050845) (lf 17249050845))) (node (node (lf 53328528793629) (lf 954870336271843392) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575585) (lf 98415686582284) (lf 12953575585) (lf 12953575585)) (node (lf 136904835915977) (lf 666607517010395144) (lf 136904835915977) (lf 136904835915977)) (node (lf 1157564758855778496) (lf 8191345242015231868948) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 8191147086930162090010) (lf 1138823)) (node (lf 8265006124671624773784) (lf 1117015862219309152) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 21744091220) (lf 1071933685114978316) (lf 21744091220) (lf 21744091220)) (node (lf 909419) (lf 87970057289736) (lf 909419) (lf 909419))) (node (node (lf 1215997190170861574) (lf 3178821) (lf 9445732852826087604256) (lf 1215997190170861574)) (node (lf 7315234829) (lf 125357211287616) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262509879316) (lf 1044919782925033498) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722695761) (lf 81373255860236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7895918115861830975622) (lf 3457393) (lf 15972810832) (lf 7895918115861830975622)) (node (lf 3825639445) (lf 109962437984296) (lf 3825639445) (lf 3825639445)) (node (lf 53332690034775) (lf 1112518863621029958) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872528070710259515448) (lf 8707908114877520871436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506840682637) (lf 878300893584719896) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953428125) (lf 806221308240166920) (lf 12953428125) (lf 12953428125)) (node (lf 893029) (lf 1112518865231642718) (lf 893029) (lf 893029)) (node (lf 140203773386943) (lf 6493947549655459119124) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 120956614574106) (lf 2617319431)) (node (lf 11745435815) (lf 1144050654123114616) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 999897533097164814) (lf 876635) (lf 876635)) (node (lf 13429734148749317144620) (lf 8117459179931387346952) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 82814444134824463330082835) (lf 3342667) (lf 1044931877553176624) (lf 82814444134824463330082835)) (node (lf 7449468943) (lf 136354475212896) (lf 7449468943) (lf 7449468943)) (node (lf 9076798001593970114710) (lf 990890335050367008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 6493974566855176880140) (lf 2023669) (lf 2023669))) (node (node (lf 101715631349897) (lf 3375485) (lf 1153052355081388112) (lf 101715631349897)) (node (lf 1466535) (lf 8486511174787770613804) (lf 1466535) (lf 1466535)) (node (lf 140202833862863) (lf 135805256138832) (lf 140202833862863) (lf 140202833862863)) (node (lf 8255266875) (lf 84671925010446) (lf 8255266875) (lf 8255266875))) (node (node (lf 52228882915343) (lf 1116979578335592478) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 135798813491208) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118569510) (lf 5682227753418909384712) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 70927023611969) (lf 9445453623052120358932) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 22541666164743) (lf 3309861) (lf 7305703374689027883040) (lf 22541666164743)) (node (lf 57727649128457) (lf 94568603549726) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058124478226382986) (lf 9932529684) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826572574827) (lf 130851011411976) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801187861) (lf 3178845) (lf 8707908134668730171440) (lf 46732801187861)) (node (lf 1071961176664227982) (lf 954846691403137048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846151899) (lf 891809491229130800) (lf 16846151899) (lf 16846151899)) (node (lf 2007157) (lf 8707655913298387664908) (lf 2007157) (lf 2007157))) (node (node (lf 87421711769747) (lf 13087522846) (lf 8560289170271767347292) (lf 87421711769747)) (node (lf 3825541145) (lf 1116998268758130752) (lf 3825541145) (lf 3825541145)) (node (lf 53332689952801) (lf 14899142750) (lf 53332689952801) (lf 53332689952801)) (node (lf 14020102025498824900700) (lf 8560081961807954444302) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 122606218076303) (lf 109962840858670) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 1153019920025387016) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 639585919246123016) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304359002305) (lf 990873288056635412) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 900812294652502148) (lf 3473717) (lf 1071944679627030560) (lf 900812294652502148)) (node (lf 7181131821) (lf 116559775957036) (lf 7181131821) (lf 7181131821)) (node (lf 6107603027) (lf 1153002877057654804) (lf 6107603027) (lf 6107603027)) (node (lf 140203773255855) (lf 9445804897225986129928) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7822230220957885309060) (lf 3457383) (lf 8560280150977884684358) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 109961632677916) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861148) (lf 1062946276330856496) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549845) (lf 1152998479011381260) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129505521677) (lf 14228676692) (lf 9445804950002544263272) (lf 51129505521677)) (node (lf 11585104751532957909018) (lf 1144037459111051360) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589652128) (lf 17181892736) (lf 140752589652128) (lf 140752589652128)) (node (lf 16980484317) (lf 127552879132686) (lf 16980484317) (lf 16980484317))) (node (node (lf 53328528777241) (lf 1116998270033264704) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526449) (lf 12013633548) (lf 12953526449) (lf 12953526449)) (node (lf 136904835899561) (lf 8559955857719852957704) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227907) (lf 8707863083279293595668) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335435) (lf 3244303) (lf 891797393983979546) (lf 1335435)) (node (lf 124256760676515) (lf 1035953271707844708) (lf 124256760676515) (lf 124256760676515)) (node (lf 179227241013254) (lf 666610813599121422) (lf 179227241013254) (lf 179227241013254)) (node (lf 15906726115) (lf 8707583853505326350344) (lf 15906726115) (lf 15906726115))) (node (node (lf 113811198828687) (lf 3293509) (lf 8781713116566119088160) (lf 113811198828687)) (node (lf 15906218125) (lf 139650862661696) (lf 15906218125) (lf 15906218125)) (node (lf 120960574963860) (lf 1071941381091909658) (lf 120960574963860) (lf 120960574963860)) (node (lf 62129722499121) (lf 8781316788803793485836) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18143619751945) (lf 3424627) (lf 1062970465587003472) (lf 18143619751945)) (node (lf 1098979476296319124) (lf 8486511172588747358248) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701855) (lf 1153057307581481030) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284712) (lf 9445795892225754628108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14832345237) (lf 107212585173016) (lf 14832345237) (lf 14832345237)) (node (lf 16980025517) (lf 806225706286743560) (lf 16980025517) (lf 16980025517)) (node (lf 1099008067021611234) (lf 1112518865902731368) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9445881518900173848766) (lf 8117261028144852451348) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764852231) (lf 3162395) (lf 130852219371546) (lf 4764852231)) (node (lf 15503581351) (lf 102264782405656) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 1071955127135223822) (lf 1794253) (lf 1794253)) (node (lf 130307900350637) (lf 9445624753240890982408) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10403111059) (lf 3260753) (lf 122057602613296) (lf 10403111059)) (node (lf 97318524477583) (lf 16643981424) (lf 97318524477583) (lf 97318524477583)) (node (lf 8255152219) (lf 1044923082466983968) (lf 8255152219) (lf 8255152219)) (node (lf 2007219) (lf 8117288045344570212364) (lf 2007219) (lf 2007219))) (node (node (lf 828746454143238280) (lf 3539325) (lf 130856648556636) (lf 828746454143238280)) (node (lf 2023615) (lf 9298023799943902789678) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 135805524607056) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599003) (lf 6493974567954688507918) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614550765582) (lf 878300894658461736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 990866690986631176) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777063) (lf 76974940848136) (lf 131407277777063) (lf 131407277777063)) (node (lf 70926889525345) (lf 8117360107336654782484) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1188972293469052934) (lf 3195179) (lf 8191147090228696973344) (lf 1188972293469052934)) (node (lf 128104447402121) (lf 138549069316126) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972615) (lf 990873289868673044) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574767) (lf 8707854069482969071624) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321931657363) (lf 3342685) (lf 990900775847329862) (lf 86321931657363)) (node (lf 35737416622121) (lf 9371657643955939688476) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029675162) (lf 11812134960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131061) (lf 8117459182130410602508) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618172539944263818) (lf 13087637548) (lf 8707908158857985982556) (lf 8043618172539944263818)) (node (lf 12416622761) (lf 116561655234644) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313249) (lf 15570231400) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067180253) (lf 8117459183229922230286) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191075032088930599054) (lf 1026927929504596020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862534689) (lf 720652909616037900) (lf 70922862534689) (lf 70922862534689)) (node (lf 66528037642341) (lf 8559928836122088685576) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304224751841) (lf 1071938082557263892) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1155085) (lf 3424567) (lf 127554087092256) (lf 1155085)) (node (lf 163834346553388) (lf 139649520484396) (lf 163834346553388) (lf 163834346553388)) (node (lf 6107586579) (lf 1112477079225761818) (lf 6107586579) (lf 6107586579)) (node (lf 1144045712696787118) (lf 639588118269378572) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5838675991) (lf 3178861) (lf 8560289158177139441734) (lf 5838675991)) (node (lf 105564995961004) (lf 9371909845535072895004) (lf 105564995961004) (lf 105564995961004)) (node (lf 139103322218709) (lf 1071955129416925232) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443416757) (lf 129751768203276) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805813403) (lf 15302418532) (lf 10805813403) (lf 10805813403)) (node (lf 12953542837) (lf 1144040757645934694) (lf 12953542837) (lf 12953542837)) (node (lf 15504023779) (lf 1044956071842349148) (lf 15504023779) (lf 15504023779)) (node (lf 69826438225983) (lf 8191345238716696985614) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10625756967207516225564) (lf 1144019867797536832) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17248559265) (lf 1112510063635562508) (lf 17248559265) (lf 17248559265)) (node (lf 1117020816129425576) (lf 5903651732698609958920) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3416479) (lf 8781713109969049321492) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 7158066364012550996100) (lf 3391763) (lf 8707755000186771390490) (lf 7158066364012550996100)) (node (lf 6778429485) (lf 1144039662764933220) (lf 6778429485) (lf 6778429485)) (node (lf 8486466154191170060422) (lf 806229005224329230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 792708306576998408) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354310794) (lf 3227975) (lf 108863462883376) (lf 927837191354310794)) (node (lf 7449485359) (lf 1638512) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 792721498770374688) (lf 1761367) (lf 1761367)) (node (lf 70926083956785) (lf 693631313797922828) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10330428896601853558792) (lf 3375481) (lf 1062971565098647632) (lf 10330428896601853558792)) (node (lf 974871) (lf 837764096207568940) (lf 974871) (lf 974871)) (node (lf 12913288357932669026390) (lf 2023504) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 1153058410315186360) (lf 666610815545278478) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18144022454287) (lf 963877533110681628) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135012671697354908) (lf 806229004821676040) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 134156258181349) (lf 1153049056546455603) (lf 134156258181349) (lf 134156258181349)) (node (lf 70927023841393) (lf 6493974571253223391252) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11208302727) (lf 3326235) (lf 8707854079378573721626) (lf 11208302727)) (node (lf 2751782921) (lf 125354526933016) (lf 2751782921) (lf 2751782921)) (node (lf 1794255) (lf 720657307662549012) (lf 1794255) (lf 1794255)) (node (lf 1135037413930598604) (lf 1044909887320621064) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1220629) (lf 3490133) (lf 140749300564016) (lf 1220629)) (node (lf 131403519221903) (lf 139654620758136) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586587) (lf 1112518861070893088) (lf 6107586587) (lf 6107586587)) (node (lf 2023603) (lf 8781370831999322030092) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 3441023) (lf 130856782774366) (lf 50031738724379)) (node (lf 9076653869361316282518) (lf 1026930678283665460) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161129118) (lf 135805658841168) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816699) (lf 8560009904213916385294) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326811) (lf 1135014319756378152) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 999897532694511624) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394310) (lf 8707493781512778776584) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 70926621089857) (lf 8781442893991406600212) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 110511187370117) (lf 3440943) (lf 9445525687243228184608) (lf 110511187370117)) (node (lf 128105521160329) (lf 13423149096) (lf 128105521160329) (lf 128105521160329)) (node (lf 14966972559) (lf 1112516661242298388) (lf 14966972559) (lf 14966972559)) (node (lf 69826438291503) (lf 8707863076682223829000) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339658901) (lf 3318163) (lf 1153030364848586822) (lf 99516339658901)) (node (lf 62126769446957) (lf 8264916049926136627228) (lf 62126769446957) (lf 62126769446957)) (node (lf 68725718605909) (lf 990888683031461936) (lf 68725718605909) (lf 68725718605909)) (node (lf 7852564565) (lf 8781541968785162420236) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236565) (lf 13087703092) (lf 9445795936206219739228) (lf 18143888236565)) (node (lf 12953526425) (lf 1117018065336205412) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490653) (lf 15838666860) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719069) (lf 990869989521752078) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140077751713934) (lf 1135014320561684532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705503264) (lf 891811141905858572) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282160193960349040680) (lf 5682263782215928414216) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 1157564759124410592) (lf 127553281785876) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 147337511141389) (lf 3391803) (lf 8191345248612301635616) (lf 147337511141389)) (node (lf 3288702989) (lf 102266661453876) (lf 3288702989) (lf 3288702989)) (node (lf 14430134419) (lf 84667764465690) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 8559928838321111941132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893331) (lf 3342701) (lf 8707908146763358076998) (lf 10268893331)) (node (lf 434227) (lf 9372062967922403770396) (lf 434227) (lf 434227)) (node (lf 139103053652125) (lf 13289021510) (lf 139103053652125) (lf 139103053652125)) (node (lf 974935) (lf 8560280119092047478796) (lf 974935) (lf 974935))) (node (node (lf 121506572230805) (lf 1597552) (lf 121506572230805) (lf 121506572230805)) (node (lf 12550840493) (lf 135799215906830) (lf 12550840493) (lf 12550840493)) (node (lf 1876069) (lf 1071977669606621276) (lf 1876069) (lf 1876069)) (node (lf 115457101795695841518534718) (lf 9445723835731228196878) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123705863954589) (lf 963886881576763476) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 1044933529236733964) (lf 141300197630113) (lf 141300197630113)) (node (lf 1117020815994978472) (lf 8117261021547782684680) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3178761) (lf 8117288053041151606810) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p39132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78403a807303ae49da901c07303c201d40f5894d078207541c7837b067225544b082c504da2562003c35f000e038409a4105874e1d0c00bc44b087625242839272800f006400b8007001e110c0829202a2e70e9c4b98743089610ec280896d09c642d20f8c3a703c225cc4b287bb24ae49540f981f124d625144a4810122e604d21d3c3a724f301d40398f49033e402a1d3c3a7129949ce03a807124fa3a6c4bec16f20190dbe180836e874f0e9c0f0844d00ea110c039923d131225941e081d512fa0ce416289590cee195c85e526b80ea01cc194832503a924ee03a807324d50e9e0f083a7217e1e8c49d923d131124ee93c894c874f1e6c93c927303c201d4039894d247a075c28689890df61c8c1d383af0ef6251449c834b127622141ed43a793121c8c37d807503c201cc0eb850d00e204040ea8325074e0f1c09a896122e61dec1808949127a24cc43f836f24fb05840b18ec8a2e701d4039810103aa0e9c0eb850d131245cc37d87230ef6221493dc93b127149e693983d103c201d4038819d075a49e43cd92532486066c05f80df01c225744b683430dc6221e188888707b549ce939855f24f342fc3dc897ca4e749cc93bc94d24eb01d40399275201e067c7a6527580ea01cc0d081a71e5549ce0f0807500e648f40eb855f217e1e8c4c45271897a06bc0a4517380ea01cc08080df03aa25741e0917312c949be40a8891925a2242936c8fb081949ae1e0840106520752934c14924cf46644035265a4be01e2507c5f3141d498e086926188f212b292fc40b24bb20444418898a4b70f2c162833903a9496644f891d102d24de46c892b1161222e445888d126d495e0f080750032005c003800f088601cc92a81d70a6e0f3c0ea920312e607cc4a25255929a07b44b95253929a07a44a2486d924a21b2928c0cd062121f649d887ca49f08bc162832504c549361e582c4a49713ec921c94924862532923c2310b8521ae1df92468fef1fdc4358310a493164c36641db83b60c42910c70106ca4882923c22f05de0b1291dc7010bde1c6250ac7012441249e1e68674893b249c24e48c18df21b548c48711247e2302493c927142921c61e4923a8ff71fec438431185fe0c42922c7030e661e42921c1e512c9490649988bc93d727ac08f487386421c44439923f9276247a488c3510df2244291ec07500e614c40eb523b80ea48e6183873f06e948de06784e5027a3e5a50ac9f70f82285291ac889124724944914121824227ae3fc8928924f1e9c3d489ea92230944388885390a6244449341dba44e24820ebc1d7066a076a74cc1671d31486e1e7921aa46740f477f81612101486e03a8073021a486a918c8c711df2444477522f8e021b9c91483270e3148b638086eb06b61c62915c933105d244e416811c8ffb1ff448986aca45315dc2e14887910e489e499886aa44b1cfc3ca52238ffa21cc19048e9927623a28d4c11d064246a441651b588da46d48c452218dca1c62487c911121d3e360b78f8ca43f1b1419f521d8dea0c5a419c16902c23e923fcc7f91065486e29b81de945f0c1c381873f0d990c5e182831694570a0c1428ece93df28ac51787a313dd4866474893b1059485e49d88c085971ccc3c942c985920ccc165521583160852909d21101a503fe07f8136a4232254414c907105147fe23c849896f7132c0aa4b798e021b9c902459f8e0247fa2ccc705046a15f42e041398b321acc2cf413382720ca40994b4f969e2de43d18b7aa41f1f541e18794a41b061c1fdc071004a02121f5c3fb07d60cfa47ac8970bbe1fce3f988f491f723ec449c91d1125482e2298025032a021242fc3610e3d0ad615a832110be249443b441d88061072904c701141f0d9438f449d945e283c3d789ee892f125c35a849ca40f1ac4361849484d708c42e2426584ca0c9c135520586ca1c72901c10101fe14ec225801ea4030d9c38f51ff86ce1c728fec073013947ee11b85770b811c5e3738716a3f3043429b83cf09561b0c3ca51f7851201ec8fac2e523e720244968862a3e301cc04d809d00d2019c08683cb06c6460a8f7c691231547b64958854a3d7201c447840b090601fc0ae8508a3d3161c20651e7901a479648388d4a3c7067c8f0c0370121477e2c7840ca3bb08d41198674a3b7092c02a485b8fe6216a8ecc615089d475e20687f18fe2224a8eac40d044a474e44b884f91be213a8e8c4cd0d99473e3b486cca39b185432151cba32a09ca42bc92d10ad47261528092a32b465442b51c789a2113a8e2c245238700c402a51c18c1e0a7c13951bf8dca1c6a8dec2472377162c11151b984ba01a28dbc4a3236b1ab446191b392662452426c223109a1fc63f8880b00f5226e495889aa363212c4968800a35f1a0431751ad8c1218ba8d5c32110d246a649d8872a34f0a6c17a51a5822e07d28d1c8551256201a8d0c0370125461e1e78733230d467e403919d9256204a8cdc127067d46664958836a32f20e48cac92d1029464e1578272a32323f446f880ea31f202c8c6c91d1099462e2c4862e91cb239c472518988da128a8c3c7030a621f343ca40dd81ae037400f518588ba19e28c1c70504620cfa8c0c461014145fe381866d22fb08dc2e3517b846217028bcc105095545de12d8255067d45d60248420a2e70d0c1ed51718ae216aa385c6f90e15) (ReplayFast.packedGroup 6 0x24ac46c46ad92361ab2454c9190d59229e48b86ac898723342614431915610c2452c8a9086121e6453843090ef22b42184875914a10c2190c8790641208e43b8320904321d419040af904202ba40fc823015d1fb640f80ae80071fb400147f58fea000a3f7c7ef00051fae3f58002a50305d4042843702a945ce380917293630ee44d852478e0a491a4f7c47f13dd0b2e38182caa4770d9491d522f8bc248ba914c7052451483e381920e96f701d45bd51f98e0647e2900c70124011c5e380871690bf1c0442f52058e0248128fdc70523f509ae382826a82af01d40ab415380ea054a0acc07502b1056e03a815a8843100c21044198806106204cc073013146060399180814301cc0505175880645d23c8c7030f210dd618383748f331c0c3cc47938e061e4a0aac07502a912062028480811301c4044408b80e2022a041c07101051c76380871c8e331c0438c47978e061e5a05ec30b0179170e38285c2a2fb1c148be45c78e0a171a2dfc7050b7d45ee382917a8b831c142e045c58e0a171220fc403083d106e201841a842f0c2410b409b80e6026a043c071010d02160388084a2f31c1c8bc44a98e0e12a2257c707095d12ae38384aa813b118404e46bf8d7e4a025bcc5ef16f1482e038920a920f120c28149058cca148c48288dd920e2372934c165014e49a403f531191222002987c459089d4bbe26492eea61b0adc19f490991be2422985c7730cc948f622f84c50ac248f2984c461057e19d297dc12925f54c1e1fc92fea60b0a3c2c791d6a607200440a8053012204440ce820ca5ff00f497f53018b4217e297fc03f067d4bee97d80e6a50f01c42299286a5fb117426285610a754bee0088064a5f3103447d862ea55b01c4229818f255920164418804a5ef119c97ac8b325e7202403c406f84ba01b6036800500dd46ce19086ad236621d204ec073008a0b0404e52f183960cfa977c4c70d994bb695a8670a5d7097c19f487b8642223443d4839925a20e2974c5ff0bfa15dc2e352e78e261fa2972c4270bf14b1e03984d1039e4b1a971c801101324b440452e1880a113a945c0752515235646a890711294b7e2458f20a58f4b1c0aa52bb8e7a1e5242ad2bb10a94b762458fe2a5b700ec0118064a5b31e241618676a5af060c0ea52d5952e2a343d38a92a5a7155c27752d18d9a4ad4203844e91db249447648679106219a967c5630f0e1f92966c4790d994b2e38a87e0922b245435652c9804a05ec05980eca58f004404d484391ce210a962c48308154b0e2c391d6a583040451848f991f224b445952bf89061422936c8f712562154139518ba316161c93652638e0e498a256c707021a12b295ec0d5104f24744134837906e4aee495888e918b249446252b9845e0b1a4a2c4c512894ade01d802100d121264418848a4c31c1c93052b58c3a186c366409f80e6027a915d257067e1c543f448bda45622f2959c11101cd49ce2b192728f1f1e3c29f52b18f0e19da957c4070d994ab60108084a557152427752a9a3da23da953c12900cd4a9601d91fc9023220c40852a38ab211aa94ec787098a114c0ca855f0a064a7429c4847920e211a950c86305cd4a7e42a892b10c1234649688d0a53b1244256529b8e0e12b294cc0732512001404d5297a3ca13ba94ac4c50a7d4a4e26287870abe14fa946c07125194a4603a80b316f54a3e039928d8076026a945c0b309a20552944c45300e64a1e0c78084a50b1c1c3818542a5071c1c3818538a5030cbc36485c0a4ff16d433a527d8b16092c47ac8f5081949e603c8807101224ac4968837100205240008054a4ef156489c483d920e20f293ac555226d49ce3c3853e8eab1d543b086cca4d7091c8fb525b887210cc2da8670a4af0fb41fe833ea4ab10d421d925386160c2400f524b848a0882921d1310aaa41d291fc7430c61219646f8864a47b071c29d522591761192901c25f025a01aa8dfc16b00f128c6034806706c604d2507c1c1038a0cfa4fbc22b22e123f62aa846a8a83237c47e453d8a8210fc29e49f38882112429d49ef821212aa4d9c703079248923cac7030f2926c639186fb0f3e195c3bc49af93de26bc4f9879d13ed26be3d487b5146126062c591d492db014c409c81312561ffa4acceaf02d241524a2c5610a0d22be457843092772244459493980f6200e232871f9022220c45d471b8e021c6a24ec701141d110e03d880b00aa07c648e880281bf1c0438f401789061402003c007130a005c1c980de802f49e406f81e1002e110c24e80df03c21f3c0f89254802f005c24ec007130a49e406f81e10fb6110e49d894c83e3112c221853f03e214e21d3d23f1271041649688f881c31e6c443849c81bf037c0f080e1020a11342218677074e2562443c701237d038603a807324b5037e08280df12ca42fc003844b0886038493a854313121ea43839253130245cc4c240e1936626c43d489af0e0245cc92940df820a112c221894512ca494c3cd800703c201d40389255129a490c4c2855f075a066c3eb80bf01c2037c4c0896d12ba0d3436a8886820b001c0f08105247a26143e681e1249615ba8b9c367237d0e9e03983a6928b14fc92a43a79e920abc85e41f180ea01cc1e0810d03a9041692b8964800f0e9c4b981f1020a001c9018944800f495408281f1074e07840039172a4ab)) (q (ReplayFast.packedGroup 6 0x52263048878a90f1854a42c7870ce1520e94683cb2549520622f81d3251951fe1528094a8fb18241408272a8f71824139492b88b6010420e892b083551e62298183010951de245939d11aa4ddaa3ac3470e1951ce15791a0a8e30ce4163546f90aa1032a36c895113220a44029469a8d2034aa32c03128c951ae28385030dde1cd436654698002014aa1ac0a72869519e0159465a81a518e988939ca8c30f1c0ac545f88be073c946545d91b21d2aa2dc295010d516625286cca8af00aca0687ff233a5072960d2c100cd51560cf9312a6af00dc0cf800326ad514e11a857d042d51462c791aea89b00ec98689332899513e19f944d825a4b6a8d7c603235d4bae12b92eaa67f12e4a1a854b23324cfa8f7c60923dd512e25e8874a61b026c98691fca7df4fbc03f54499056235aa23c2c105860cfaa22c49127d1510e0e881d3067d510624f8412a61b0f2c986543f88fe4a6a9bbc54b26ed50f60bf943b81660562a1cc19d014150de19281d8a86b0684a19c4bd02914ee60b593b9281950c63078272a85f118404d542d8086011419f52f1839a4bc225fc4bf0982123ca15c8bf115150a623684a3091e4904461542790f6232c25188e7096a13b29acc4b9033e4d640a4542590f6232aa11d1950129501e2019406a843049419f541f80960cfaa0ec19f0121506e05380d2a833069c04854178c061954317541588a21da42498508a38f185403a91c6a827092c8e154118056014aa07d3ef00f1503608b8052928711644a1540b853a024a1b6c02101090dae1b5836d2365502613e822101861fbaa03c615261d501622a82950111500e92e9324a80316e420f483b904e20ea9e5c6eb27954ffe9f691a0a7fb06bc04a53fb81ca1bdc07353f9838e117c94753f788c20274507928ea7eb1594283531788c24c5a9f9c28927e3162c8eb53efa4ba10329f6c81527d7202403d53e98c324f9e30b86cca7cb06fc0aa53e3882e0a6c2d08674a7c30a0c8c9c60f232503be0778220a7bf09fc03d51cf88a2113c2838619239d4f7697786cd0c32113a9edc60f10e94f663078878a7af15fc20653d590f2236a9e9c5c10d8e12aa9e8d2290ce94f3e11d8054a79b185493f5337a66e204c02853cb86b61c6a9e4c41724b24682077c30d01d303bc00480e8a78f0a241228442a78b09ec32153c384964dc49e0d31100a94efe26986cca77b4a7415f809d038a0704507917707f20be2970c4510c7e1d5e3b4875725de4b8436653bb83764cba9dcd2e300f14ede14491c525c601ea9dac171091649929d9c809276322440f8936fa6de01ea9d7c1af01214eb68ce9392a757118494653a98916034a9a1c19d26854e9e331890310ae47029d2c93300c94e8e3ae86cca74311443b1863ea73f01fc8d191c0a73b122c205539ba7262054404807ca7331fac9955397a3da4caa39fc7e90fce1ccc3cc43c987921cfc3cc52498b2a49229cac5770b814e4e14e91a0a72312f4457538f855e49ca9c6c4330882190a190c8ef06414e2e8d18272a713283c04d809f00860aec19f53878136010c19f5385a31a202c03f538388f212aa9c0c83d08614dfe2bf8642a6fb00c49bdc7f51132102a9bcc4b902954dde25984eca33704bc8cd5375894e043a9b9c81100f14dae2c5936aa6e3162c206536fa3864db610d840ca6d710342d1888f1136105a9b4c89b0ffd4d4e9a9935ea6cf1e1c92d536588f602f29b1c7f51131246648c878726694d863c38538a6bf029c0b38148a6bb041c085801ea6b746740485359907a20640485357902a02429aac23b05c94d4e41b9324a6a34c7c44751c788ba471a9a7c041003d4d363a386950c614d2e304829d04e54d2630487f5115d4d1e988840ca68b10cc0425343853602629a0c58f25f14ce699c8272a67f233c276533da5fe019299dc2c914914ce642e88aea66f00ac8e451858f0e16d414d9184a66b1124338533391be23aa998c5d900a94cbe0b9931aa65b097417c532b900e01f2994c17100fd47c60b991f0a64f134448c53258916103a991c9090cc54c862598874a63f12e443a531d8b46105a98dc0b302a94c1e1f49306a6331dc424f853ca62f0afc8fe527f88b249fa98ac4bd24d14c4e0158090a5b30a3403d4123824604ac19f52c788b2106a94ec2bf2527118404f52738056024a901c45b008e02828f8c0b301cd09d6304829d04e9462615291a0a2e306bc9388a2b800202424fbc603054a19924a1c5b5083924ce1298259067d24c622d8047013524b622e929c925700ec8f8492588c24b6248ec0232405246e22e92b092331174939478f88ba1e3a48bc6fd13ed245613e8a2a9067059441949018dfa45c22d6c6fd0b5916be37e85ae8b531bf42d445ab8dfa16aa251c6ff0945239e37f91888e1f1be4387470d8df21c32388c6f90e211dee37d877a8efb1bec3be477f8df61dfa3bcc6fb0ef1229e22f92c6911b1174949481f911a207a41ac88d1069220e49288a69047249441147f591061fd242ec88310b921464418850907f220c41f482b910620aa40ec883103921e64968878800724b4001484b925a212a261c8e7098502be47380ae9193239c46448bf91ce22fa46fc93312291fb649987ec91b324cc498487f926621fa466c8df12851fbe48e87ee913f247444f4875925621d23f5c92b0fd522b649589009157) (q (ReplayFast.packedGroup 6 0x467401b956f0122127cac8551baa362402b05c02b278558260188416920f05744835607881613ae46a84eaac0b0434255537382de235e277937311ad580e1228058ac03071c49855ff853609e2afed177067e0fbc17955fb8eca1902a62c4c50abe5312afcd58900f90ad615a8276961b0d1458655f781f6239aa00c04b2801507e024941eaa1b060ca8655f5839e056aaf9c69908d557c60158807101646740f880930122015402980f5076e08a41a791a8abdf00acaf6d4fb00a557ae2a6913cabd300c402955e788da123a987c80300f121ce201930e8483176c120887292db00ac4b69312abcb058403c55e3808e116c20d55e18d1a119aaefd1ed04e157762a78464abb7114c0c78088abb3065c07455d78daa1c3aaeac58b0b1e3e1aa57c4530332022a94dd29b295e12aa9adc02b26b60152ae9c5b50cea0b1402395d189561082adfc307060a56fa973c75f25cd573e0c883a0ab9b4d1c02955b181c656c2ae5c3f70421572620695c792761192ae2c02b12da024aae1c1912b831d9c28255bf83220fdc3b3839eab7b22c42335171a33246748b855bb907a22daadcc59325dd56de224843f0b6219d2adac5bb084156ce41e880d00fd56c637b8316ab5f041c00f55ad8b1e3c3aad5c75f0de61412047c02b011d56a63918b5b0e9a236449e47fb8ff61ab2ad3d3f31e55569649d8466aaab555423355a3889210dc31f54758dae51d2ad0c923121921f643e892eab3f1fc4205559d889210fc938c7050e0619c2937c02b00a92d7e93791a096bb4ff4588d19724e12c2e5858b1116ba176c5b24b118bb217745af4b0b961e2c442eb8b0aab37201c03d55998c0621d2acbc69708d156560ce849f0a49564e14686810c6156460ce853aab1f05a425c8148ab1b0084033558b82e2181cac4d1e709d9561ea6a9585916622449ce5583896621e2ac0c80b1012224c459840b08ca120c2a285048a1700dc20b45058a0a10dc285557f87960b1aabec15d0a8a07d2abdc10b0202019a94bd297086155e68f284f2aaef0084a2d557583320a44044557387e60bdaab8c17916f555be01b8414aadb183c985535f89724d7aab5c461251d55a646a84f0aacf0fdc10a5565907e235aab1c40b2ac3235427641cd839a072ca26555f88aa0feaaaec71f08d1556e096831301c9556613f8270aaaf203c03d46258c1209da303c17100f1181631284ee835b00c420a41ab897222cc45888b5112221e48ce81f108161814303809100a60154244848511be06ac0d6834f04522082aaac93b0815554e0b48078a68b00849a292a4aaa311848fe545b88aa516aaa7c461254919263cb8791064a1ac438d46418c8210e4324554d846e1702907c7330a56483a39bc01f24a608cc19f47358e6a1cdc22743b987721de2aa5c5cd1201552616181c5013d250e21180411285551e229818f0a0555163f387e50dca48125b1c04708b647f25adc7230ef10f763d183af07b92c36066811c8bab17545888b0d0b9a2c2a2eacb630bb617545ad4b6396c6173c5af5543916a119aaa0c69708cd54fe233953da9be024aa9dc6150c8954e63998794a55712cc9555537835e12f4a528090aa6b131422e844eaa670a3c03d55318d0a119aa97d4df2341548e232823f01ee548a450c0310fe74c74342952c8bbf177c3f988a0aa5b5304233552b879e1e62a94c5532a4f1a24231448189024f9aa92c6010e861912a91c5470aa65486351890d2a3f23b446286ab8b561aac251551d888227cc29c83cf0f25546e1168272aa3307c4959548b806212cca455461a8c24c6aa8bc0312772200444e88b300a6105423281150a9e07bc03c9265101650a444986df0819545626d840aaa27071c10955118892190aa87c1792a1b132c281550b8892140aa84c04307d5541e2af9360aa0b00940ca808aaa0713440bd931aaa0353f438f94d4a9ff127c9b054fd82de01e2a7dd4cf08c953e60c79404a9ef132c0ac536188ba4d829add35b0ffd53d60b981bf263553ce38085f6a7cf1924321873527cd4f9626893e4a7330a0c9cc54f188be071c04d54ef838e0842a76c7630aca141c224863ea9d722cca74c80929cf0a0c03d54e587fe0beaa71c555033e5386a6b8464a9bf207445d54dda9aa536e25c94d990ea22c2a6bc8b1233a4c4a428c28510a14d5e0539356a9ab155423248518d1e18242c4862f0446214447f54d38d1e5346a098467299f201445d54cd80061fb441054b5a96a105aa65c24b29930a0c42654c780624ee2a62c7630a01530e4078807109e226c20b85d30b96088aa5fd4bb27d652faa60c89f11694f4630a82bf08c202749e88642a97f00c4400889d297b105c2e991c2a977119c38f807aa97312e443c54b7838e4a72a5ac5cf238521868ce8860a967157c28354b18b720cfaa57c457083952b626881dca957216c40d808ea953224420554a78c2a19daa52c81d115d528e989926f08194a2e0e7928aa94321648c68222a93f103442a8272a6474c8c43b51d3a3a61032a1cc29b28715276348918aa9371d0c32351ef8c124ce28e9d1d304450ec614091ee856b0ec415a549984760bd2a4bc57f23995256986949383a2026aa48c54110ed523e2c7840ea91b182443a52b388164acc029548b896e12d420a805301ee522a959c4832565522e205840d082a105c2448571236d) (ReplayFast.packedGroup 6 0x320e6a18c8308a25c825c2d55919a51bde6a18c8302f2132cb1a845105fa2e143b7829307e6141c28495cf074a1bdc1b88499126611ec03682032ae14af618182ff257a01e2aacd55923464f7ab9ec3d905cd5cee3b79720ae5b4f7c144880f109e5cb2b9cc40d127654c2b9bc1b904152ec609d8bb1081d5cd625985209763120c5d857338c0e313a49bc6570a45197625985470ca21974b1389370a455a663288092a6f30a0c99c4d198fde205a5d5c48323e12e8e011806693030bfc4c04b9d82d2554c9339378972b2e545ce816f02d205c45d18bab08162ef6241973497635ccc6414bab912622d4b7d8c4f190632a4a7a8d4a97472e545ce816f02d205c46518c4918fe5a648f84b9d86062e743f588070ffe223c458807b0816103427284651756086c02a4b9d80562ec25cacd192e5601e4303802b100e20245d58b95233222ccb7d94d526f22ef45d194f517393466b9b94fd101222cca6a8d18ae6f499403c86070906201c8cc93792e6b320c6279733995247c6011812923e14de6181830126f15cae1819398924f249c33853a58aee17948bd43c78166056498d83c7004604a4b1a93a48c0f0c0c17f860709165caaa01d4030c0d584e3479612ae63154c234572f8afe5cb617f8224aab30c0414e9558ae5705c495ed2bd1015241e205890700f15ca6181802b08ce5c9e3fa88baae4b0c0c17f848b01a94a460bf9290a4970bfc925572385fe0882a28c28b28a15c8626581850a115c7e342971dad664dc2a3bc16d28ed0e1e1be838704155c6e0538897111e225442d8875105209e409f80d2ae3305dc0aa5717852e021ab8ac19306d95c4e259958aae23162ca0752a780464a9a994c2a523ed497692e9328ae1f0d9c38d570d838a4baab85c5a311e954be34e952eae13008c97d55bbabba56eca1a570791665c1642b829d28f95c0e0aa843f01355c068c68858adff4b8c02c530380564c0ab7ed17705f55bee2a38464adf3120cacf56f780565062b7ac4b309dd532e2c594caa5870a3496156f3889e4abe20292aeade3093c9e091e8a937067404d543582be50d2a34c17b01664aca912c4ef0c02526a415c5550916045c0b69225100a20aca34541b82be506ab77c2452c7d5bb69f187feadd719fc23356e985365262a7ac4d129e95b9e1259640a9af535ca6a56e5911e2264449919d100a22d404980552dc70b64233550d88a65432b70c2452dbf00acb6c8054adbb0914b2056dba73a0472b6cc7ff233a502ab6bc68f08cd19e601d93168ce719e42208672adab115404556c38166054a4d9c79713660f0c1d047238cd619bc22743dd8e465b0c1ee474d8e521d32370c6d90e52189c3a543118dc20c42b69c5152bed5b46116865512015b3e1a8870cabaf248c1a995d6ad9b04340ef547ba34651eab65c375078a0bcab64c3c505895b1e36885dd0e195b1636e8310ad87222c3a556c18fb20d8444356bf850a3af2b5ec1912d155aee1e68796ad73070c0e493a4a847508c8c956b7850a3bdab5ad4df27f95ace49d8468ad6354cc92e948ea31f01ec8c78224ac63158410755b3897256ccb1856af8a125ab62bf8483081d5a2e3b385068ef71cb43bd43e1ad160f82b55c35724395aa62bf940ead3f1bacb4f56a7806600d441156a5900e5a8e8ce9272ad431a74233569f86b61c724c0c28313015a7614d82f8ad375a6c7fe816920e55a6e0b0816f205d5a6624182832b3d5a5e3b28644ad2b0a0c49c569385261912b48c5531df55a3e3b78644ad1b09fc14e8095027a09c2ad8c3592b615a2e91a870ea73709fc9cd568982ce3a82b43c893114925ce4ba8973003d5a163e58886ad0706ec0ba9281010a0044219809aad030f2c03380692af64b04096822f067d59fe034957b25d559f6374859eacf71e2c0e4853eacf320744705201893a4804032567783764eaa03ec16f00f954bea978466aceb0b941a482e6ace7060c04556718eda1b32371c24505c913c618886e30dba13c2b37c0ab01ea0522b36c047003d0fee0bd83faacd7502c8ce95bc90c30a74a05886105c959a636692b5080e54d28d2c16d2349599e3a986ccac7f00c4b1f529988be071c94c56659042598e37087f6ac07045cb015661842e007ab2fc6632c9209cab15c047117258ac484842f0cc159760208068acb7127c21056598c1e4c7ab2bc447003d595615f8b62a9b3536423156538066068c048565181664cbc2698b7b27f61254073564f800a020ab26c9090cc9592e3d78664ac932174485564780821072b22c5770b7d590e088854504255906015963f88ce533c02a563d8062470c9b4931cac7700ec12c8253141e0262b1cc18d0522020ab1bc45303060db2b1ac0b703720552b19c17d251558c60b48148920b026c8fe819d05362412b17c45f013558b6aae8606ac57116c45c88b1121222ac291851f033a127c050842105361684333562983fe24c2b13c54708d1589615795c4aa2310dca885623a73a24eca94562186020ecc43d561f845658762b885aca96b22cc45888b51122226c0f894b50819586e33f8468ac331a74235549d8c125272b0bc61508a254d495d844eac2b24fc3bd5613ab4a47a29f1c037233a226c9f18092ac23477c44b885b0a82163c142860923aa1894319830d06d21d0c1d1560f88aa0a5c044560d8972058c0a455919136)))) (q (q (ReplayFast.packedGroup 6 0x2cc4945856a982f1d943b782ff19b632b46c1869f07b209fc591838d163902e637b80b918492e0e42e88ba950f557403c4a85885a1072540c45f038e027a53fc0b302b529ae1ce83e582ee0dd21c3c6b10d82166a133c04712622e3421041cd941e4e1a05ccd0507ca0bf408580b9039a190460b87590eca2e0c17b829b056e0aec3c9922106020bfc6608a6b04ce0d5c1b18a7f15062a045428a87070e175c0e38d8687cb3414a8886410ede0f94b9c972b00522ec69c6809a97070c0417f8bb087cb190417e810b017207340f08b8282170afc230861526124c5c17a82f7013e042c1ae83e5230530c645a96fa9797185c2e04b8d8e0e043419f4b8394d61dbc3b28d712e8129ae5e594cb1b310f1e38294f284ab0a6c13840b9878e0bf4ba380b9231e29aa05cc3c705fa02e417a82f7013209541f283f300862e0cafe40b9878e0bf4ba381cd06020bfc03b829b056e0aec66083f305f608ec05c8b8d0c1e09e41419701044102e61f982fb00e645dc021809b086610f422086450c861dac3ac85930d9a085c05c801f004e2e260c48123041529ae17e8a6b05ea0bdc1f283f3170632b48bb8b9d039631ca5c0c6892c7d29ae17e829b057633041f981c103760bec8bb8b81173a2e221e3c30114d611443b7968f0c82110430084490afe4afc6278029078d29ae17e974714d63644b9580290132026c14d8441186129ae17e97472ca20bdc1fa81e114d5594615d819d03c20bf4ba38a6b0eca0fd432082fb0bde1f84b288703039645daba3c2bf08c2185493893170cee0bd404f810b079e45dab63c5b52611364617e97392d8e05bc26a951109a62e249244d3991322044a734a6b833a0c0c1808d7100f2203c403880910b64664459814714d634e46be8c97039e5bec6c84d7182ba5b1c0b781cf1afa34846c18d71136615ac14185590ee62ccab28c30306025b1c03c8807101246644598147190e4efea6a8c7e99830c04b288cc098635d1c32186450b2616543b7875918625d0417e816f2d8e5ce45c493beae8f10dc2288c312e725d0603c880f10b629aab9cd6c702ba05bc0b5931b18a530c61808d7d050630c4a7e571785ea0bdc1ae8266ada331cc5ce8cacad8f05bc0b08c86a67b508499e4d9f88a21dbc0c889449b0f361c3b98d9e96ef168c341877316ed56be01d807312660184ad7567b8dda166aaffc3ef05f535d609292da991f1dcc55d4c31a34609c20e6d18f039929ae141974c878f57fc8fe41cd878e07345354bbd82de503a0e6c1cd17793086206893b2df52ef637b8c24839b073422086430c8a15fc60b823b2991073601d8607173a0c048fe81cd0536183c13c885910b6224c407840b29fa2ef260ec58b2e7129ae37b8c290cf235f41e38a6b1aea307422097470c85307637b8c290cf235f4307803b060247f414d974e972b040409a4b7f8afe1d0c32043c78dee10dc219830116fe19045ca8b9d0c0e3074b3d8c310b160f1a60ec25d182f0c0417f82fb17630df41c68a7e972b1d9418082ff172a30a46c186791afa1a24541838115112dfe37b843708660c042bf8a6b2d8e500c5ce83c70076073404d91fd0c1e323c0dd829b04f2216442d8893101e53f45d88c3e878f2e74a0182fd16fe305c60e817d016605649ba940f06e205bc97f83c718415b1e6ba8b9518525ce433c8d7c94d70974535567b807647f414d81cd2ca3183cba741cd8076026c33c82fd171a31a40e68c9694d70c0417f828314d20bec1bb8a6a87bb1e8c1ee561f82e659429acc16326b126ce92289b2a8470abca1155b382d256caa76c45129d94cfe0b1933ea73f09fc9cf491988ba24624fbc68113ed570e2b1967aaab71ec4b63549d850252729bac0232ab501260249374815f0c0c057481f8606207a3f6c3030fd909d61408274ab6b1154b8b477b8b965b421dac3b50ef5173e2e7961eaaeb1164ada55598aca570aaa4c4532ae954162309548a64f06fc99349178b9e245a91dc45f03a60f340504ceb88a654124f7c70713dd2ede373923a974b11043224b9588a2348237bc3030dee2e5413d829300f62e94403802b0fd52e96aac8ba4972b341437b8b95060619043b78bb700561fac4c0c80729cd1bde37b97412ab226046755741aea25d0295fc85910b6224c407840f257e01e2ba8d6930c2a358c3008301055e5d3e13c885b101e539a95fc15d257d5a4e3b784512d255d066828b951a421bdc5ca8d75052619043b28d830d32332ea7584668def0c0c37b974104f601ec407880710b61fac01b8ccb1286358cba6c3012e97183c13b57418dee3414ba097498ede1902b93c5450a0d1bde14986f7231f1dbc3208d058afe0bfc6824c4f86061facb95888f02ba4afc20746f785260974ba18b9505fe32b462786f70afe3416141918e8def2e54149825d2e8632b4320876b0eca34846c185592e4e341402084230dee17fc48e871aae4f0c0c01b972708c95d1e690857f2e712b0655f8a970f6a2b02ba2cca908cd5a3e228968eae870fcc17d4c4f86060c040b08c4e9997556466552bd8fd61ffc02a5267899621ca6a1d1a304ed323e63f9739191d32a649d840c99074f8442d9556989f067c03c9267028d1bde62786f7172a350c3b78b95195205ac95e848319052e1613d857f0c8d1bde5ca86f717095d065ca955919b55cfe26581790a0d) (q (ReplayFast.packedGroup 6 0x1a348a457b180760084032811108be4a9414d928d033a517c95b8467116622ec42b88492f6215540fa816320695ec68ae827d28615ebe22f949329025ebc6ae92eaaf5f117c04e94932902008401d80652f5b4adcbd58fe1025a357419f57aba73a44d295bc45321ff06641b64b6196c243fc853869d2f592d86bd597af219e434c34285a3084a4adc1358b60af5f5decbd6c425153d5eae23084252e5b008401d80732e5a25ac92957a98046049405880e6af4f1a7cb9e57a58b425102bd1c69d2f43119c49dc93b26e15e7e77b97831d8d5e76aee8ecaaf3705f40ac57999192239abcbc101067d28fe2ac8efa922b116c48a92a52f2628fc85d579584f62a3e0c98082947f116c952803b080601cc01092531256108cbc990790272450c123858b14c61034031822f04c60d744498a3f151e22d40f99618af270a6cbc8d1df112e216cbc7c609050a09cabc6c6972f170a6c9364915922a3bdabc4c8b912125cca48acec72f0e116c01d8423083a16844a18914af0f584c77a57859276477abc1c6972f0356948ef577f8c064be2bbec68f0cfe4342bbdc68d0d3a45aabbcc69d22855dde89e8fe118fe51dc45991351072114ca1a836d030640d2a3ec3b125534aa4a3e5775955a5dce2a79242a963108c48e94b108395dc61e282c6ae67183cb99576f83a60b0c90153bb88b64eeabb6c28b0a821824bb691aca753058c08b80a7275132ce22f81cf1966056a8d6c28123595db642d884f04460b64139576989725da2bb5c58f12ed5da60b184ecaecf040405b8b7aace7114cb39526d85161824936576587b215440fb5763897223f4bb0d59911615d06a6d88fca4db49b4ba0575f83065d762658508aeb70a7cba3c2812e8d14860d084bd0a415d6625e938128695d5e0828862aeab0dbc43f8820a6ef05b49bb5753816605ec0735751896605b421891e526ef122c9bb574f8996055aba3d4312552514253fc4d114fd5d062c7828b0c5d55fe498957f16c52456ba08f15122a1a349d3c60f053e4e9aba0c28b1df2514495491c0ae730414a285733853e198ab97c1850a095cb601d8021251a5a04952526788a6499ab63c6152d8d50f6265943c813f0aec04f8f8d87820bda419c8331f1a05ac0b88ffe9f1b20cc7c68f96ae57181c0ac80bb27d15c8e0ae816902de229c63a56e382d25b448f3807ea927010ca4956d1897205a42775651a8624462afec7030e0e071c2a155af880610a44b5556187e60e92aa8c437089219129c4d389067253ce022930ca7bb0aec04f53bf808e24c40e0930ca7771c14383804708414e1e245956127394e1623c8494827f183c42b8879027e5d2a92fd25f00fd4c7615d81c501314afe6a1806c9c0312e42598e00a5574e7441b935ea2b71a14344915aa4bb151c2a98e62a3730fe412d82faa31f35142458c50a30704a496d410b857e2a04a82861508c219dc08582f70d8a0ffc3ca518185265d2270dd25d2739366670d85531c210e06228876f07025a4a6c8c5470aa6423a6c3c58b23a5360e6a18b6305760adc498845b080600ec03980231aea4b6c929812d289a2e346b8c7050841350e5b182bb1262116c33c803b04ba09646a18061083a106c35f810d2305350e12c825d16c60aec15b893108b6100c33c803b00e6494c4958b8d08421c142cc95ae9a8300ec0118d21884a01a2662d4312109328e22893dc992f393c3448e508a4b06742924c8788a218fc2248500974b10cc5d24c6f8d0a118a624c45f057e18549584c4599525772612c4b327b52e76018931c95d312e4259902495cb117c01d949495c700ec01191b88def0c1418383a28c0f0c2c183815886ef153c2ac915485ff026c0e5930c81731bdc05c8c24829b560403d40b9998a02e43b7845118de18040a6972c84ab01ec40588930ede1144b908483081e05362bf863e8173331417f8303017209ec03d88070fd600a4407885b060205345ce8255238209c464b829b2aa1053618180b904f601ec40387eb00524664407885b060231bc8e08271085e35f414d9181033a06ec0a68c8685ff02e413d807b101222cc6628d21173a0bfc9df96d085ff181c05c827b00f6203c42d884f06020bfc6228ca3189205bc0be82712e460b5c16c8ae315ca0ddc5744c45988a01ec407885b109e0c0417f8d4104e1311662296332e65350616c82209a4301ec40488b3101e216c42783011a4209c4b71972284ab0c0c03d88070fd600a4407885b060206ec12a80989a4f117c682c1cf0135331605c829319a502e637b80b91849005e2a28016998305e40dd8b7b1967004404d4cad8de6126264fc289270a46f264ec03b254d0e06224850681730e0405c8cd327be203c427827f2e5d31fe2a7846898e75acc2054c6f860209fc6a193de989f10dc2248646988b2c7c6598c3fac4e305e38f93de963f53f458ec809116623f21c0c6412a221dbc60b83811a422e743038c7f277631221c0c6410eca544405c8b1f173a181c1c08c9d163a31e21c0c76505fe05dc0dd93bb02ae311463783810d3e313a58fc6410eca1dbc66d8d83163b1a7c13f830105fe2c741c08b1e982f1d943b78743182e35046908ca3173a181ca7e816f18fe3124406817d23ca4a2c9558d26982f1d943b780b9182e2e743039501187d313e13f8b1c987f327c6628c73187e1a7c2a9828902fa) (ReplayFast.packedGroup 6 0x19411d97e322855fd601d8fc9084a4a9abf9c03b013a54142088d611fc20cfc8c192a704be10926c7c03b27f20274a828d8f23360cfc032823b04be5f8c8b057f180760274a828d7b23360cfc032823b04be5f8c8ab57ef82722acabf6c23b10a2430abf5c7070e0614f2bf4c29f0c1e4ce2bf3c8b32df55f9664a8d7924aa4aac9068c62afc7162c13e91d2afc3116c20e89310b7207140e097dfa5d6466c03657dd90f2240ab6dd68723bd232e46588352db55bce09180e6ac07245c90cd2192db519ae018866aabcf22d40f891c48cd719ac02a40f1abce03c448b466b835a105caf480f72c0513fe16082c308c201cc0e09257245608543f392e709fe1d4c27a866b2de55f6e3e782caafb306ecab857d3ad664e7247dcbfd17f6283a077c3bf058d037606e80ef2fa642a2319c40d11f618cabebc0b1003d5f563a18504a2f311e48bc80e4afa738e4be1910cafa3106cbe7c5e308415f3608b8fccaf9750347e657c99136522c43a57c78c0621e2be1c58f051609148e951b7891212148db546d822e4e74245816d28d948469ce9211275107461e1879681df0374bcf80ef2f860744bdfd7852f7d5f162a384632b0622cabdfc4672eef19fc85e44c3898622a20e8c0ef20a603bcbe181d12eed59a6a4488b2a4fb5774860505f896652220e8d7c52f8603bc0e8905f20a5461634785a124f9417e8ef88971126216c45a961308ca156485c90bf230a5e3a827c29b0ce5074623081d1209e477c4478893113622d40d69609093e168423384650d26151482f87872f7d07468ef8893116a07444968464aa371d4c3af9668a9ff00c408b95cc925b155485a41d1a13e1434325803119b21824a8d84650a8a156485f888d29fe0744a06892d1f695efe99a9360aa3718244598891081a102c45a81f11162226c42b96132f7e06b4b0495e90c5203dc47392312a3553fe40087ff10f2226c25894ff03595f160778e20aaf34e74245816d2af22252be1c0ef21755f0620d84210b6a10b2bd6c5bd084103bebc180eea877122c83940efa0f25eb4077978328755efe4598891081a102c45a81f11162226cb1f95e9035a582408a960391ce48c448b543baf6222cc45a884b112207c412280590222045c122840b090609f4110830d1fc2064c07440efaf0603ba91fcceb287609ec91f40efaf5a03bc0cc95dd08a6119c34f913d22961d9ca5940ef9166224420584832c063f84675819904f622d40f888b31096091402c811101dd580e45a81f12c0506a60d48522af7b18241408630ae675ccc2d0841caf7723f489a57b9a27a512c81a57b58a8e384aa59c4c529655eb6bc18e4caf1711b4a15d42b2bcd50ee22981950a1133e606287ea994305eca1d48bfa81a3a3a078c8bf11e1037606e8d1f01ba1c0c38380f100425e2c67a8ca12f5a33e433f860323be163c44992f9116a09ec63f8463010e33a42a28433086e14e2bd6ccf52f26553abc5d7831ac15dd609a806481e32fcc06ec0dd215203c4a41d1df112e24562c7976c81e3443406ec9152f3e03c406e948320a55cb625c9598a907037434b948120f62d863018b60a9031a5cbc5954ea8e30cd4a385343912e4d062a086348e9f163c8e94233853e29f20f9d6b323bd0376bc1934301ba19fc3a78233025a049466a90bd08c24eac04e92f103e508cebc1934301ba19fc3a790bd08c24eaca41810104651d3e06e867f26865e0c22f945f2902524c952829b0e9e482c0968cd5067e0b043049015218e0a143fcc4b926711d3e22f928d033a517cbba44fb8f0e157c3f340dda6865e0c06e972d0ff21d3cbc284fa8e9f0084229874e8ff3008401d80732a9e4eac08081d9268205ec059812d0ff14d0609a832504670764b1b90b71f6a51dc85a40ddaf064d0c010803b00e6117ca2f948129264a34952819d2f5a5dd4163860904664d0413d8083010e10d406e5775a56e5dd2bd7c58f2efd5eb6010803b013a4adcbba812d067e4954b8a5775a01642d49558fb4a6875e0c010803b00ca019c21285eb2eea1a4c33f93432eef163c62290b6a687008401d807308be4d0c9298cfb19ee111ca4257758076008403380650be2163c559572d8042520c21984610e9f021c13d874ea687117ca40949325d52d862c7828b25f11fe61b684350e6d1d3e8ef858f11264be445a860318fe433227dc46318fe07e62aa90c083e7520c0ec928c81e341e485d89152f3e5ebc5b081f901e25ecc11d80210076119c45c88bb10ca21240f9811100c65cb4219836d010e057413d97b526860b920f9c23b0b92008401d8067148617c42f98ab3156e1b4c1a987f908660db4043827b05d20f640f9870d155a24842b484fb11b213643a78ab88ff30084952829b05ca09ec547977681e32d84bd785c9004200ec026807308c2520cb9692b70be2018c2f997730ad22aacbba8aaf147a25d434f86d306a6494c38692eb125203c43fc91352b0e047a0fcc9152f3e07e4bd989152f3e5ebcbd657b7af563f82bdad2b72ee607d2bd6d2b70ad25dd20fcc03b0042019408897af27560674bd688951126211c45a81f908cd5eb62309483275600ec010806502020274bd641f9a56e5dcc2b481f905c22982bd7d0bb2f5e224c45a92b72f63535489a57af96c2117ca499481004200ec03997af2f624bac9298da30d1a25fabd8d7b12f67))) (q (ReplayFast.packedGroup 6 0x5ede301867f0c615ebe301867f0c5d4e2e9c5807aa8f751ec03d453b886614ea999c72b26655e7e2419554af2b17e42d0850aacbb108cb2e521582524852bc6c48329515d9615e87890ce55d7623d87e6aeb720244488906ad3b08ecb4e573582ba0842b97c0470835497e0b081a12ec91bee28085070906057492f46618df61bf433056ff899606142834d0982fe5d72235d3bb1a11037623590bb260a0372b7ac67f2efd569633f95a4a65719fca5d52f982ca512c9954915848a5bfc9ef446b81ba11ac48a910ca35b152cb7a4b358ece5cba27fd315206d11aebad846b09fe0372441c1c7123113fe27f8289110513febc18d5d1ac24f7c144880f10162024acf884f03e222cc24185390d3e452c59a913d2df624e489a854509fe393412280590222088418680cd25f23f8227fc46100764fdc94791fd025e1c5427f4b35a7f2071c48c8e4d0b6a4edc8734883a9761a3434b91488a7309fca5d446b81ba11ac260d2d9101e150434b84878b1e46b2235c0dd04fe41e4bad848701ba01ec40488b32bba567c4058893081a1b7caf084831ab6357c8a4913d1fc21614230846b0d3e452c3c389392f62130444684bf039e40d2260c8091166577489e880711361514bd88875098a180429c8671093e16842da841321cd11aeb9a846a890f037403d880911665774acf880b1126103436f95e1100e466403b97ab02d6121c6ad8d5f229244f42c294bb0d3e452c3c3888d033a073c14c9035014e49a40a384c111be220c49e89350ece0ed43a58b34aeb70374bad8915a5b22454407575b81ba09fc06e807b1016224cb9e840cae9f05fc945573d8b16450ab9ac54520f25eec2ac81972b82452a25fc4b9097d5c0e0bc974eade70fdc0bb820ead07062c2824cf999f2014a0fdc3d903f557ae18280eaaacb1a54b9e54db8c9e147aa41c3a70ef147d68fa92d8898702a405384c2a76322cc9d888b4a6a7226cb0453198322141297cc18b01d1412e7f9816520954a261aa833ea3df153c49c4d8f89724d4a5b0c04708b61074443cb63046e55fa3c7d4db2d05037606e878f290642a23c7c0dd221902d605a84948dc71584262878e88f719b42fb43dd99c255949af41238c06198a06ec0dd2f3e11ec1ee86e30246221c00294db29e22d8497c4cf18cfe5eba5b0d00b217a12f430196da910f0f7437181232d064a2467892892d060f743718123038e5804540829b201642f485a909f097219fc301972d2f8e22c444e890308c606b433285452631048e2308123000a5e4c8fe4123824642dcb41900b10a31824a25967682471184a4981c725125a0c04e9505216a335466c900b067e12e430488a511264e747da8187024633d2371d78307bb42ec4288005004a536ca7886e322921a34af088b311722244432840b2f6e103436f857f09060134aed827b03c2556454f8427085a24c45b1957f038a0a6c193822f046e1e5c17396750bee2aec1ee888715711b8ea7884612a0a027404d91fd033a070414d86e31fc24aac81a46e384fa44d43718893116a5a8423285452bd6363c6b0914b22861d9c91546e38816120caac86e30d3e452a428c8512de65c0c2a396fb16c222c402388ab23dd5bce428850d2d0601342309505013a5c0c2a396fb1166579c6ae8d61206a234444890e719c2102c02397c11fc2120cb795703a51244d2b79c9ef030e5bca428c85116c2580489e4b61a1ce4524af395e090a34a2489a913d29e200a423094932c02071c04e90e72dde579c34f84650a8a21445b05677911e477a97cd0cd201e477c2c7867f0c06223c97c972d04f6576c860565b8a8e56fe9ce88d519c1553e24f819d2e69536e0028009037605d4b8151ef88b624c45b1957f033a08dcb2d97349b4f183ca6d4d8fab7e369a371c467117221943714cf58136004407283550415338625c848b02ce13b25b0c7ff111e014c9ce8111042608340c38c6718c6495c7fc4851838e118444d81ad093e14ec21b818d010911ee06e979f08f621446708e2108f62144670869716c2393a670d3f900424ab4b418ce119e342d485b97772c4e22c4805972d21793386010968319c21a5c9fc8d8f227e40c414f84b923dd3386956975b226d214623d8e4d21764ab49fc9135227a151c42897b308c521464588c25229111ee23d8cf11c42541404e802100764eac0e08851255a3384674c4b329125f9a670cce119ba466c68797ed00c921469fc803b19d233948cd8d0f00ca432411d885099e30274a828e2919ea33c401d8021255a4eacb3b919b218a06740e0901300ca343c955823b219e3ef4a40c58b2f2a474a23dc46108f65204002978d23f95206a4086972512553c6c78e46aa9f5a0caa78e4915020a6c8f784b91bf947be14091eeaa9f4a247234d8f896659a4b134d0fa3364bac032447b9c9a0274a82846100760084956954f275659dc14d819d03825f94bf88d8f0966343c34f869d08f65fcc03292eb24e2180413e9338afe7466c10182010e021c0c3f38da888f700ec01092ad2cee4eac0ce97e503824fe404e950522da365c825925723360cfc955806500ce3fcc1ab8425030e03a40729207270611ec1ba95750eaa0e7a687d7f11b1e151ca82846311662244bd597f32fea250c6878fc925d6460abfacd8f2fe2151c23188b311225eacbf9803b013a5414bfa93bb2336) (q (ReplayFast.packedGroup 6 0xc7c2478adb95b601ea18fc31f1bd6154c6fa524185e60c9c920530788a21904aa896a90a0d31962328c6191664ecc45a46a7824a3184c2e930518ca1a9c983910d04ba4c1403d89392ff6202c2a28893081a15fc1e390790ab2153c6ae90e7227a452c211804108ae17fc2fc841b0e2616cc2dc84a7094a1b341f587830fca1d4cbd55307a60a443409286a7260a4ed489a812518c2617413d8c6504ba4c14983926500f2120c4038809233a22cc232854520f215648a59825166a0a6c81a819f01294c1e353930502d641e2632c12518c2617498286a70506443470d930500f6567cbfd8809226a120c87388b312864524c219559229531869828e4d024a3184c2e802b260a1a9c9dc907898c30494141985d03c24c14726807b2b3e202c0f88807005633e46308c652be12b6e40581f1100e00ac67c46a7a60a3f82092c283024a1a9c56d97f9260d614e0b49170a60f4c1c8c0910b30a641dac38cc870ec641dc2ac9146a60f04a4c01910b0a8a24e256dc6a715b6049414180bf05a24c1405c910b063e392a353c6a7024a2b6c14197f9260d4cb603d880911665fec87094d520c14c1e996930704ba0a4cbd8864100f6201c8ce889b30e243548d0850b0536168417996c10bed61c6bfd987120c14cb612e80232cb94c1e12e83c704ba008c0948065005201ecacf880709064674af59307265a0a6c049587180f6202445984652f2b156487556f98c82190c8e682fb05ea185cb60917d0bed4cf62ac9140a5c751cc7275173a2e65b0410a5241864a0b3a353c12515b60a0c05f933d0d4e4b8c71c924125c702e498282d100f62024459831f1c8e5354707431fb05e0c7a353c12515b60a0c3538e39248301ec403880b03e2224c206857f24de08ec44d9241084e5e5486a524180f6201c8ce938f221e185493f829b2d491a9e0f0933d024a2b6c05c8283017e4c14168831f0d4d20c692e8e530a9a396a353c07b1016224c206857f12725ec4247ce510aa6391a18fd59f00f6202c449840d0dbe07c4403919d127252ec971926f30ce49cc1a7831f0d4e0474418882f121e4904247855309b61a8c3288874a67b0a0c09284510526065c3b795512df214221c6c023078e19043b5838d2d820e4c2fb823730e21254365933cb0e3008cbd480ed06160cfac37c25d05265d0a9f3c2930c821dac9f3580383122b861f9821495b70a0c0928adb1eba61ac7b5807b101222cca6a8f3a95b70a0c092986b15b63d72335c4672c1219ac32697c895b701ec40588931ed6202445996fb1eda53d4797840d0afe05a4149818907e65ec43208ae115b63dd43a19802b0db0684796586b80f6202c4499869881a61862bf9180af630a4cafd530188921422092c283260a6184c2e812522854bee2bf9300824b4c1403d959f1012049445997b1260a4bec873910d2ff701ec4058893081a2024459880711364674acf94bb309e119297dc4232ff641e2092c25d260a120c97d9079221a01ec4058893081a1b7c2bf88091166201c44d919d09b202fc98284652bba594c2a28559285255bc873825d078e008c21180410bfe17e4035891d0b6616e46ae913d2296049419f84570f160fac389841b0fca1294b3352fb80464beac33c07b305e57c2c32c3b723516186c2e8283260a618472680bf260a01ecc32982f2219619665c8cbd2be1618698298611c99618e9828e4c917b123c45e811cb0c301ec0f080bf260a357c6ad95f0ad530574b54585f8ede4604b4995510c2e50542cd585da60a3dc2c2dc0b302e60392c2cd30522851206a888480b0af067cb0658558afe3112c29d50122655ec6bd8910cb0a3108c20d584fb0725b4ac26d6b30819612ec11846503df079c0f7896cb0931d44366584784365902323c76f08a2191ab74c02b24de5ba404958458d7a1252c21c68908cd413e2d0904eada7142cab791e1234208b448092312da561061e18676b07f1d4c3f255eb861657aab90c18502b20e14b9057e787ea5f9a98dc17d263517f638287010bf9031e063807eb07b0fd417d583b86ea0e726a0cd831a8160e68d086550a1560de8bb82f4b06b092c111583387de0be2c18c0f728514a261829288b05f01ec40488b3100e4674971982da62607ac232582b9136201ac14c413082e00e4a1458278e2a510ac12c3f505e5608e45988b1116a20248ce81f100f24c4c0f19410b0430fd417b52d58ee24b543d487af155d52862c794a12f1d607e1ff932cb03b05dc1055545a896201a902c73f2a8a48143588798b037109c974581986ce4ba2c0bc85528614afe01d931d0cf2116c9dd8b63257e107415b86bf23356056091890911725baac09c4e1081518ce2c78632b0234cb41008098b01f15342314c9b9932326c19f580da28e39444a190eaa6a306441cf532b850e4caa9a0d341101d17ee2ce85fa97874d449ce4bc197862f0419f580ba83e129c21058098e0619cac03c5532da15d86bb096eab00b151423258038f865b8ac00d79911e15ffe23394df01295ff66f38e1b1c754bee0c592faad3b5e3cb4e8222aff704a403753438b1e4d0c8ef577f9e42386c7b5467d8cfa5dfa971c07b25c65042bfcc57f23ad5fde38087030fcd5fd6929919aafe708540808210a317180c33d918aafe3441cbf6c48b1f995f961ff97e4afcf1d9c3f257e5af264cb2bddd63522ed) (ReplayFast.packedGroup 6 0x350c6c1829301c6291a488c29316b118ee149838d0c76053415d82b70536002c33c84251a86360c576856d16562f2c1bb8a70871b053415d803b04ba244422f809b039e0a4c07182fb07de291cbfc838c948f01dc419819b148d244612e863b029a0aec14d867905262bb417d89110ada0fbc5948bcb071a15fc20688971132216c408807d2ca12f2e90f98868c770a0c005863b1a862bc25acc19730bd2cbe21e938d174a1bb42cd86bb0af25f5c19f4b2b884a15b4597463b829a0a6c01d86790c76117c04d81cf01c62d646a08b2b10664e5a5acc2930076117c04d81cf29260aec14d867905f60fbc5ac838d0afe103444b889910b62044662807f2e4605a463b944c96b301dc24b883303362cfc56e40e38076117c04d81cf029a0aec15b800b0cf201cc22884c50ede1bec29680e3084a100c2108bcb089d038e3b784510526108cb7c82fb2d2615fc2ca83ef0c3210341ba8899102201fc0ae83a30a120c5c07192da95b31314228855f15b118ee0a682bb056e002c33c863b1a820a4c576829b084a41dc2b68b2f165621549b84b2f9262116c228876f15c61bec0ec844906520cc432391fb04cd2bb6149983c8c77053415d82b70536002c01d867900e62d640118d7525b604b431d879905260bec1fa856d16520e342bf85e3081a225c447889310b61ae445a8cc515da36444e38b33165e494c3298cc3067d2d660a6829b0cf20a4c17d83f50ada2ca459588591126102c59fd43b1f452cae6628e1b31192ca6228876f2aa21bea0a6c2830299175649c854f227905365b1800b15e205321afc293304105361af803b23fa117c9828b29138a44342ea8911032e1d9c0a64b29a60a271483c435f96c6002c1af8af184ba1092576c4631b2241fcc07908686bf00ec8fe845f06be271614982f492234cf449c45d5aee624e21afd30523de4c14b21816b00fe2024459910d2bba44f2178c58b212e2bc4831400b8506002a11cc03b01320804178400b86be59c495f8679001609ac2ea82eb16522c9c11c85d10b962cac5bc8b248473175417782eb04b200ec953931d260a01cc48882390136082c0ae807f1016224c206857f271a5cf211cc1c1047124464e2805d024e494c6ac89328bab08ec01d92a71b0e00ec04c81bb27f219e46488c5f2c75002e1af9671257e00ec953931d0cf201b4034800900160adc2e285d500764c74093812f056e4fe433c8239013610fcb8c8c91192508e69fc803b0cf206ec04b8c9118be4c32005d67127f20d7c95f806d007601a4005812f254e4c7433c91fd013210cc21f81bb0402080c0fe82f112222bb411c85d5b032466c35b86c90b3e1752576d6450b7e1b1c35983170932140c59f858b16b22bb45aa84e51fb52cfe2c58b3f15da033c5aa491199222444649d19b18bf362c6498d9d25f2317a488d305009a0b4411382392c8a16fc359859f12220a4c8254c91992231746cd92f91b11606635786bb0e021752b38c2832ce25bfcb38829b06be4c1433c8d413032622ac46d4311f5960661498a6cb023605c9b845d58b361752b7fc2eb14d917ee89598170bf559c6141803b23fa117c21f84332ce26044b7f959f1272120c2a2854f0ab25dcc280876322815bfe1af96ff0476361c83b581186be5bfc11d8d8722155bfe1af8d41310a01b2b38c35f260a04e4b9e8a9c95e31a14b854ae38ede5bfa56cc7630df517ee9b8912486bf4c1401d825d00da0d7c98e8ad9056e61bc2fd8d5d23352b661af825d00da00ecc08491195b22bc457686d312210d7e12e8ae3260a19e4b38829b056e622c2fe813508b64ba414982fb2d822e9209ac25d0bfa00ec034800d00da2b8c33c8073013604041af81352e5e6062c45d07905063f840b5807f101e216ca189148ace309740368ae3310947be7ea8fab23de3fba97cc60f25f1468e03f91a328614cf62a7933c8eb71d6cb38437b82b605541bd838305f55d9e0c297668bf71c0438286af0d7617ea1bbc55506ed62262ab9112a43f05ac837c16f1f9d1ae68339069184a41ba31dc6b9243d18deaae807a86bf040409a835f06ce0bec2ff86370c76113c23e85350955621601d9884b10f01fc407885b2862443ac42c09905f204041af8134b10745ac8b08c2522ad620637984950d8e166ac3fc61310e903ae1ca80eab0fb3f8470d9134b0f70c7cc3cc28327e161c62459134ae0700dc9b55643a60a41e2515c327026d0dc60de83712e051a9e0cf8a2b2c190c7e353831f024a4cb69968fde81a74e7444a91e51052122c95580a719c20674b2180d2a65b4ed489946a78d4e0c7c0929871265a46042bf940f1fa605ac83b5871824a0c7c353932d050601ecacf89391016120c2a28893081a15fcc38587782d661d6c30940eb0b31104b49577f881a15fc320532d83220fcc149876f074a4604b55974295b70c7c7b746a7b0b20c7e18f81252efe1a9c56d828330ee4ed488393b530ea4cb2c3bcfcd1f4654047ed58759286320c89b46a78d4e61bc18f58738afe34e669c840cb0d73e0c4a18f58817702ec24c585d850661aabbfc12505065dfc56dc28330d61a9a18fc31f1c72617418f82832b3e049456d8fccb0bb3d7418fc283063d4ece1108001009e0342247c7630aca321a18fc07b1016224c206857f101222ccacf86a70172049498282d105265d24bd8977f08ca))))) (q (q (q (ReplayFast.packedGroup 6 0xadc01d931d27f255dc005867901c608e474b8eed182230347858f111d56029c955919b097a4dc4781888f1126466445a814916b205742ea8f188473038c04b806d251e06ec9fc957700160536649888f1d42183c65f413f887e04fa09ac88f26e101b6abb800b0cf23be422d809701c610940368135056e0a4c11c413588b600ec04b80e31a42002421f8135027f06ecb8c4135801655dc0718c93112e2424447809700764fe409a80990536183c5768875062a412a09ac00b2aee116c0718c93111e025c212806d025e4fe447d860f28963a82071d86f012f04d46c1814d2aee025c11d825904ba10940118d83254a0adc01d809b001655ec6c58da301c6183c2c593710d0a23d444789fb0b4621d44e28e9d15e212f476c4097aaee04d40a68097001635d46c58aed17e609ec17d8d751b46008c95282bb056e00ec039944d2512304c9298689137608644ed41358076053404d92a50576025cabb800b0cf204d409f9493039e099c2e2823b04b2350c0718af10b162ddc2d188f50d063bea5bbcc11181a24ca578cbe317be2b922e2d57700163b8c0a6813f2926025c13d9577001600ec33c82fb0b8a304460683ef261917160058097029a4a9415d8135027e00ec04d81cf04ce55dc5ff8c931d6a224c77d88b52545099e13d8aed05de369209fc2671a8604fc09a814d254a0aec15b9577001619e457887970b8a3be2578c267027e053495282ef04b204d415d809704f655dc005803b17d62f9c7c64267aaee002c33c8ef9029a4a9415d867915da1e5c09f8135056e025c13d800b05f6171409a814d254a0aec15b9577001619e45f38af123020fbc9ca82668b8b1714abb8b76a0973a9c7568ea50d064c2a65fd44b1de52dde7748ee71da62ddc77746bf984a223a09fc135029a4a9415d829b012e09ecabb800b007619e435f825905de04fc65f8c11181a3e3617f8da4997f19e40059577029a4a9414d81350d7e04fc17782bb197d3696bd887652d560e1cc1d4cbf992648144498545116a31bc77a46bf826a0534952829b2aee002c33c8aed027f04fc788893b0d7d04fe5ff813e878f20e446d8522826b097404b827b05f60534abb800b007619e409a8eb31d1a3bb45f58be70c1e0fbc17f8ae51d3e5d647734135829a4a9415b83c7026a025c13d800b0cf20974abb8eb51df63be42ac8cbf0d125acc1bd4cbf88a25be42bf840d112622d45768efb165f1564a934135884604d21e3c25d15d905361e3814d012e09ec5974c018b165c2a597cd4104a6096401d8073087a008c9298b2f05763e3404c414d878e025c13d825d029a0bd25ffc685197d04fe09f88b31172224448493711e0e55b478943c7812e117c005827b174a1104abb8ee30e8609ec75a968f2ee63a3cabc8ef081c700ec5ff8c012619025e04b80e3254a360c1e38d41084a5bfa1e3d2a505760a6cabb800b04ba35d46d18d890afe0f1c5f7944c9b474a9415d867918223034a264d8ba54a0aec5f58be728993626a379430938b01cc92980b325e2007c35d821681c7025c071814d807601cc011843d24a655dc00582b7057627145f9814c938b008c21e925304b209741758b2e81c7038c12e89c481c7025cabb8d410476002c0714d5989624c8a662c5550a8e3ae2594c5552e3d2bc67598e8d1dce51dc7724097801655dc5788679012e4a9414d8b2906f73a3c9ce8ef0812f19e400595771df22bc404b8c93112e216c1bd829b28610dee005957715e2117c77180971926224c45a86791df23bd41af8685027d025e33c800b2aee117c77c843f0076097404b809905363314750829306f60bec00480b707de5dd2662c60f267212e425e8efc812f097404b89c4997f1a247894c93a6e23bd2578d85915e12ca644b885b28623be2578d2a505365a4c8c086010afe527a35fc13f0bf71a6478c4315897a3bca09fc463027e31fc2ac8f0c827f3b04c078eb881c7361c77a405f80760aec04c83c105f1002e071805f2306360c578800a80bf0a0c02f8315260a61f202fc28301c606441f9831500764c749fc800b260a19e402f84252776116c4988b631982070414d82b70d7e17ec8cd813f2291017e18a93050cf2452464980e307e60c5401d931d00164c140dd8b292fb25d9c04c805f06160adc6b08d0e9927038c9fc8315260a40d47f0816500fe201c30797b8827f4c1410a85d50a8a40d409f88b308c63246344914a827f202409f807e98bf368c6d2833e862b038c00583151b062f2e578918296b31a64c074b2b9012224443c981300fd2ca60dd981c89ff309445843158506038c0058b29084a4eec22d867900764fe449881c10d7e4efc1fc8073263a100c5b182b716560a6c0dd819d1a862bb427f8315042a05747f18fdd1f2a01fc3079544862b0a4c9dd845b277e0fe420180732c52159c3b795cf2ac20dd418a86c30d82328a27fcb5909fe44fa5accb5902ca468a5acd81120651afe36586bf2ba12cae02f97f4965361bc07145d587fe159410a40e381c60a0c2ea414d9aea513a071c0e3029a0a6c9828679311517566c180e3029a0aec15b800b260a109412e8d7525b604b459485d51a6634dc19f45d581c64c146b085d51aba2b92594ccbb197e0cfa523d431212d18ee448977e871b15fcb4d940e8703065c1c040e3850618ec01d845f0136073c1c6800b084a) (ReplayFast.packedGroup 6 0xa4c0188ee517d22f9475980bf0c963a7c059817d25163b9c2a584b3184a4f64452888f113a236c3f7840d2c1206b407c8475015e15fc2c885850b4e5ec43209511115206a42b589b31dde5e6c3ba83d706fa2d320d4c4750fda230c41084a30eee152c25981a8965703e48db481f817e207c32c9067194a02e43258283165605740b48ffb25161ae4acd4b2b8c1e2cac44e96090b4a06b4018807f2732201c40580f9184a21d444984b7236e102a32cc0b9006202fc5bb94fd02de201c405940f24ca226c45581f1112616442c284852c1206b402986fd0cb12dde05c8d230062192c141860f2b3e01ec40788071016216c44d88750fd607c444996512e9658240d6846f01f2014c20682ad05521cc42d2811b0b2246ca40fc03120da34c469a911729fa05bca079265100e202c2c88585090a226c45581f1112658240d680530cb35f24a458659022a18348db87eb0d5a152c40f8b418342148a593c00b1c1a36d471d816f0c1e0a0c03f880f100e216c43a974b096212e41b489c51bf52c4e06388f900e62c4c0cb8b2705261dbc37b8ae512212c9e0188eeb164b0a0c03d860f101e201c42d87eb10ea5d2c0a28369287a40a2589c0c711f21044325800b00e62eb47208db505260a0c57284291c7e162c2d18b252c8a2c9a572c76f032e0a4c22897492d2655445d285930b2a111c28484911945031e0638ae516263e8475993b520cd2c4e5898b299d1a51b47724b13a98e3f32578c74325a52b960058db505065ff2063c8f915ca00c4578829316263e847599749050615fc206889910221fd406391d496270a4c3b780310c762004be54af1a0da3bac9dc8fd495cb002c7068e411bce61dc6da4a8f839e29fa523c411026628e62138a38938b02ccbcd467b804a017a2efc24b2c7916262d1867b049616242ef9608938712e447dd38126bd23e60058e390b1e477c44b888f2f220a142a0889b282e5822470c28323450bc61789434907f53acaee47378376026c21f815a8d7712f40d0816100f2201c40488ab289622cc291864f18fd0c3e18794248cf305948104521897a0c56307937885e3148441f88e084df2024459826babba44ea0a6cd271ff504fe307965e825b270c10e89c881af0a4caff406d91f25eba02fc291151d002e06b813f0016053402f802300da19e4135823b025a163c8ef8897109e094e1428222825b52048b540d7827e0974005814d00be01b433c8d6505e2002c12991df112e216c427858f027e097496d812d1aea0534011803b15ca4c34219843d010a021c0bd80d704f61cdc04c81d907825a72129c13f0016053402f8314829b008c8c18187268a0bac041405f8016094c02f814c84d7350409f414d827e008c05b826b04de0534697426fa3be223c09f920b1a820964572826f184a053488e426f829a445202fc25d00da09bc02f82f18e0a1abc35d87010b3a17da137c253027e008c135c03b00e6494c21e826e80bf04fc12e92db025a35d4005802300764c345728433087a02140bd80d70e6e017c04c425391f604fc6c186791a8209ac12c806d0272002c9058023007601cc4e282531a6e445c8928ae526e21afc88f425380e600ec036813f1b06008c47d81390cf2350413589c50476002c90582f104a6365c5948d7a938b365468692530b16168c50b425384b22b9409f920b00da094c12c8ae5027e482c036803b0cf2153cb8f9883111e102c24189c5261a10ccb8a49c583265ea2178c2f1212123ee005806d1aba358409f825d25b604b46ba802300762b949868433087a021406b817b0e6e23ec04c473780e60aec39b48fb827e09746ba805f80be076209fc00b027e175601096388b8b319c631833e84730a4417a413f827e08e418ac06d0cf2452211cc239027f04fc137d793254904fe0058021027d099e22f949284a7458459491508473002c010803b0472094c13392c1084a350c0328b9506b20a6c036910d0016008401d8065022201b409c86791fc209bca2f9637092e5eacc388897111e224c42d9883116a162c342846316822c4cbb98219148d09be7f0860f04de09ec04384532f5661c4b8d903484df60448a14267804200ec04d89310866109404382eb00d1094e01d8b6301321094960423984ba08e4bc9800b004200ecc428064847308e414d82bb001600ec036825308be349c946819d1fc240d495595492269094e0368fe10016008401d825d00ca01b4129843308a64a34bd58101112e076442d943104f606040414253810a021c13d82530306605cbd54253a27a183c99c84bd206908e60058021007647f409fc433012f0a44043400b812e19e40058ef8812f025c09f800b016e3ba40a6c2852315025e04b800b027e5f942c7828519e219f4777414b850a528209fc06d00163bda05bd5a523bd025e036800b012e002c771806d00163ad47798ef70a9e19fc0f9409788be4a9414d97911ded01b601d809700da360c5e592a680db00ec04b931d27f255dc005867900da08ec12c825304ba02dc09f8e97182230347858f111d56029cb1d919b141e4dc425e82ef111e082c8cc944b1b0e0574137814a827f025c036814d016f0974129825900764c740dd809b01320bac09f938d174a0c2c05b86ed067e1aec2cd414d80da09740059577012e4fe40a640e3997e3a82036c09700da4a3c0dd819d254a)) (q (ReplayFast.packedGroup 6 0x2b3c4058893055210321afc05701aa002c1af83811b6e4c1448887772f4239921c0c0d500ae0d7c24083810506002c0398b91171e2b921c0c0d500ae0d7c240814d127215141c0414d80ae0532246c5952b71120605b800b1b7e0a0c5e48bc509b202fca5d89392b3e01ec2a788071016204472f889b11265d3c2068e050b22161425f88af0c9a60a21afc05716ed035e6d394d4815f10fc284405781aa19ec30780d500ae02bc14980d707ae207c1af43d78062535445988b1116a2244001889b03e20c0cb0486fd2f910d7e018835f081a22644498805116a0154c21823b15da3c121afc8a11dfe0a4c2bf86412f621d0c78285590d122cbc5c088b3117222c445f821b10ae233444d87092862582432f87c481af065c228876f2efe223c4498875116a12c4b938464815f02bc40f860f01ae535445988b1116a041443c81f11122183c20584df07ae0a14bdb40d7816e3c02057c81f015e224c24040afad6e102c20686df09b2183c05f80d71806301c1af85851d5212fc9ec9339113a22ccb04865508cd015e30780d5015e130c98280570cb21232261c0af30ba130a057cbeb015d130e01880d509864c1459244c391f23baa246ceeb1a6234d457894fc80af349402b43d79806301cbe4435fa87a5d3c1b48ad11e110cae36f9428861f01ec404951681af183c33f96f52dd616342c088b3117222c4082885711225f1c484889b2f6e5d342058661035a1c9c237942a81ab002c1eb80d5172a035c70b8de10c1e115414a80892a9206047088bc31bed035e5ca80d506560f5c01880d718863eac6208455052a183c043800526d63ea4aa48fa50b4e3e9cac18c251166223ca94840d1f5e0aa62bf97b081af0f5c06a8b9500624dac148860f2a92035c15495b5000a0c3c9ce8bc3111e31d463b9003184a169c800430fa10232bc6588fff0b4e029c83f87f52721035e0c0960f114e420c06b908a855340145e1908281af1afc9ce40d586560f5c00580d5172a035c00582a91be237bc14a860f0b461a142c5937111ea225c11d8909234e198a154cc1d00160a447328455010e0014aa48e550aaa51dcadf8e5d1a4e380a06bc5df01ae3fcc22a82950c1e0224aa481811fd253747cc40d7822e291a06acb95164e0cac1eb800b091a03546f88deb08aa0a543078087000a035c6fa952911664f64ac184b91bda349c6ef40d780162e5c5cd864b0eca2bb41fa97b10c8a2e9412d85ef0c32026c4e1952b0fc10356246832b172a0f5c06b816d0aaa55e4b11848b159a56fc3a1956302da4e7444a88292e4a12d4258842f111e226c44b885b001651dc24580d504e609e413d8369055238145cf8e091c022e845d28aed04ce2eba154c1811966583c72f40d58552195415684170826000401c86ff01aa0c3c25140d787ae0cac5938b95091a002c5dd8bb91cae183c22a8295010e00141af85590d12118c45988b911222424206857f271a027c8fe829b2616394c13380d713850d7e1eb829508aa02240058e5b15da5ec40c0876506be0fd4b55864505760e7430c8374891b0cac5ca8b2707ae123426184672c7e22cc45888b50476215c448889b03e21034b04821b0dfa1694307974d2f9116967f59431052a469a261c32b164e12340188fdb29aa22cc45888b510ae224444d81f1081a582402a864d0caa086c139448d806251b4a0688010ffe07c4448889b116a102cb0484672bba123437e85a50c9a195442b93d904f21fac180873109852ebe04f9176972b02dc1954ad1ae962e0caee4acf8ab2155472d4acd8aaa5f4a195c32b0d7b329c02b432b86563f3219ec2912c210cae5bb8117164e002c02b8705067a0cac35786bd0e063494098849b09162b345688653159d2dde0058baf00ad2c9eaa483d69627073c0504af1900e202c44d887503e2224ca454ae3856e0faa25dc4bb0945270e22f9494904b1dbc31d4481916a12023bbc67f0d0a39921ebc00b07ae015c5d78ca7189a531c5f543d7904a1ddc0058db7016e3bdc01883d71d1e20040f881172b0e224445a95cd1de2102c59784650afe120c77d854511871d8c64348bf806222cc45888b51122226c0f8840d2c1201542bf85a1114b08ec2fb48259d6a1dde325800b260a1ddca80881f050652ec49c8e4d1c8e325c2a78ad91c91207ea808031298e545c404889126de102c20687ff03e2164444d88b50fd606b4aee87ed81f250a23bbc00b1c1e0a0c018959f00f6201c40581f119f23e8a3bac45115c51aee2bf8c868d731d8c3204481add63bda1ebc031117d0f1e0d09435097a0f1a0a6c00b1b6d03462a786ba818f002c71c405791f202bc33d9549018e192c02b906d1f42419c22a829509164e74043937d111e0014053814d0d71015eaa480c700620f5c22a82950112021c0ae8009000a06043ba803100ae312c7e7860f097221e443a889d111e06b4206840b093e15fc24184810d6a4f9a02bc117014e1fac3ff8825111e015c068821d08191dd68118f93190251dc9b59025204e169e22f8267013e4c3406bd17701ad0f5e7ea9117242251dc814911f0353060445340c7801638347208455052a183c0438005004a379caa48e3b2ea238f422f8d27013637ec0ce89c2815f23e40638b13164e207c77582931dca3acc30780af0972058c43a888f119e10342bf97b10c822bc477740af8c1e) (q (ReplayFast.packedGroup 6 0x33540988cab147204941968331060e0c2c64284cb02b606740ee88bf17de46fc403919d184e02541578d64917f132c45f815d00ea2bc422e8907148e2f44b888ada948f18549f18807237e2fba483cbdf24ca4c3c2418b9a824b0c1c0928907287a3212483c911187504960928307120e291c5c78bd517a62fd403a94d5159e22c45ef919d006e50640488bfb033a29fa523c31f2a022ee46448c5500ea2b3c6838037050601eca6194ba920f30aca808bd0824b241c13d8125148e60bc5fa4907920e049660c8bd129960492483ca4717ea612c4838078948f0c1ca8094d717aa2f4c0ce81a714fe2fea51cc1311956335414a9577159a2e544158a3928ae229c6154a39852a55dc566811708aa28e45688c1f00565894ae69497193128e64158117185600ac51c896d283206745234b95972a2ebcb6a8193172a2e825d7c0251743229c62a4b95860e0c2c5ca96d5004a3064a6b94e3033a054c5934b95972a2c9ca71819318312e56183830b02f63064a6b819d034e056c2688c5a964f155460f8c3b29aa57bc01288b30222224496295ea959b2e4c4538bb92b0e53545cb88b31162009441c919d2daa1a9c0bd8b9e948f0c1c1858c89148e35ca51cc02b102a205c44881f10816014c0628002920f201c405919d03e25ba22e2d60b063d0f5e4048891100a4dba098ccab02620f5c66a800b14722b3448385c5171e4c14a808bc7172a2ee2483c30706162f7c6238d0b276a341c26295f5164d17165f7832f065a0c8c1989305298e540462d85c518aa11442628906964b19043a184ee959b002c201807306120c2c0238027003d1bde3b786f6947304c41eb8cd5060e28e4a1e8acd17de13640058b27177e342c5928c8c964f002c26c9305164e11442628b95120e31f40b09874973711442a285590a021d8c68a490789b2545c4048891276260144834b9597362e0630a9692964f34345e38c95164b05849799516959b0c1c51c943d001601cc196833108b6011c5f79305164a2b3415f920303b2131457894cb1b2a16d4be085370ce52bc62289406959b3594183943d065a0cc456681d912612b366ae828315b252ec3448d6a94732fbca808d44946f0a4c320413187ae33541838a37262e00140988a39159a353251cd45b065e0cb4191833100be30ec2e2860929ba552462a413199aa0f5c0058331064602fc0988a37057e2d8c51c95872a922ee251cc117147128de005807306120c1c1858a37159a364c5df80571a16100c023801f004a316c4158ad11ae528de0398309061628dc0ce8af10806011c00f8025190a359459395491a892c9e0b184b92cb2155426c88cf231e13b2578cb9b15e2015c63e860f164e311caa4882b1a0d2c9e90580251a0e516cba0867f1a192bc6197832d06460cc464d867b173634440188c6b281a200441c935f2a922e5251bc00b065e0cb41918331060e24c45cd8af1193634446c9803108be026c002945b18be182402f8131170231ac08b940d146e20040a1887895e324c402b8d0b08be026c002945b1a1a19fc33d89311736002c19183310262311c08b8a4287af335419683310a1a0f5c0ec8af1164e4a744988b9524162e040d08c9900ae31f25cacd7f00ae341a5c0c9311736002c1918331026228d408b8b94964f32145f7816100f2202445995dc95e32bc45c08cff2a022c9a5c0caf10cf6002c5d9841109665beca8088b3116221e444d860917012e6e0058bcd00ae2ea2578c00b17660cc4196850d03b24a7449896fb116622d441c81f115e22e566358057188d2bc6a069435006231f21ebc54f19aa2bc46a296fb116622c445a88bb101207c442483d729fa2c945ca8bd3281a4694018819d12622f7a5cacb9528b6001498b9477184a31aa5cac4b3065e0cb4191833128ee52242e243d799aa2bc46a296fb1166202400583d720be2f1ca7e8b8f17230094a2d4b8197be301402b9609181a16845bbc2bf08c2185433a43d799aa2bc46a29501164e5bec458889b11662244182840b09064b245ef80572c1230342d093090c020f5a593c07306120c2c2018047003e00945f74b2580162eca578c00b060e0c2ca1e84cb117e056c0c1819d17de31440ae854f00f2203442381f5022e2eca572c3090616100c9a74ad1830622fa567c40306120c2c011934e959b13446594a4789a2056a488c185117d1d3636e874c91f30a5cb6a48f5814e4d6245fc4cb0c0d229e0cc876f052e1bda450cd1b107735943468cd486b3039c1ac80ec903f011c22d840300e65cbc20e89ef0b7259823e2c59519451ddebc28c7e890302dc24045a7894e12942d985b90b4d1c9e40394fc86e702cc1b9979a8e131d5435e46bf808e116c68246bd8fd21f9438a878b067d19661f7871a8b4f0fac2af92e70d9a1e0cc1f45a58496016225fc4bf2211168e9c185088af715ec2e0450f8dea1b32261d11b0a96448a25fc54b220d12069828ee286bf4d7c41d93a881ab0d7c06a44739272567c272940e81ab002c02b8e0f00ae035405f84bf08e6120225fc0571d6911ce1418031088601eca5d88071016202444d81f1116658240d6805308ca193407b834f10ea0474239850f105a485c251448180ae1af21c0d72d1161015e02b835f8cf603520a6c8b3101254ca063c1970a11015e02b835f018e0534a8093050506002c72b893900f6) (ReplayFast.packedGroup 6 0x1854197832d06461b2c1988bc124fe574cb0082c4959f04c4101cd5d199601741018309831a583a101cb8f17b65bbc5ef41fd80e60c2418584032cd904c66ae81fd000a008c0988c2704060a0c03d88091166202c44994bb081a15fc5678ad91c365bec62d4ad992721514acf848315b25a84af0869f2ff62b944618d071aee250c6bf4ae59b4234544a18daa95b315146728cdd0a9a321c3b18cfa959f0a0c62893b519aa5a84af0869f2ff62b3c6b289431aa92b3e6838ad91a29273e30a84512a69080e5238bee8263291c66a8bef18a201740988c85050601ec407885b04064a3c8fe819d053649a42178272840701ec40488b32bc211846b241fd80ba273c61386b70d960c1418580730076494c0fe896f0406126424a818b01c9080e35b86cb025212620fec0730076494c21e928f088a49542418acf15ca07f41018503231d2b96182895f128e03346284acf825257aa4e7c05d0d6e1b2c182830b139e04a407295eb031612524e7cd5d148e2fbc5238283159e172403d880f10b60cbc046832d058a5fec593829d163a108c4e78ae4964f33349f0894319ed2b3e141807b1016224c206858b050652ec03d880f10b63174676829d04e64ed434f8601159d2c7667f97a32ff62fba56dc81527252a2600580dc94e70c1c182829114e52a0e0ba836c94ff00ac12582830885241e18383050526241a218c431199929ce1f9839a92230a4cab948a985064e2a431c307060a1dbc0c883a29077470414f8737a53e0b92098c30706161cda02fc5472e25017602f82d100ba0374613805f053a0174098805f10760a0413f8c04907704c402f82d100ba0cbc19682c50532299a02ec86300ba29f441d805f053e359241dc05d10c632ac30a883b14e64a4c53f8911039e22a440488b318fe23f46b94a7380be187c431805d10761e6c3b28acd0c9629cc6558307060a2a245418a7d15721ca436e874b27be24bc404927b11660ee463f8abb0f0e30ba566c29d14f920ee41d805d14e6017c168832d0646100418383050ede0e7c0ae92f6907732ac02e88a9101222cc23488fd0ab2361202eca731956017c168832d06461a7c346805d080236ac30a883b2a02361241dc307060a2e2a02ec05d15b620ea53fc32d0662118494986770f0e076241dc05f05a220ea02ec05f0d1a35944548809116632aca6a8a7e80b7017402d801e94ff29fc30a88a9101222cc02f869d14e6218c6558d7724fe341c9cd84651856153c23092b11ae529fe4548809116629cc655815d02de05ac0b08c55191229fc94595dd1ae522a653993df00bd218e4548cab0262017c14d8b27159a1dbc58e97a710ca22e443188fd17e9218e02f8cab11520a6c58e97a710c620249ef4b1d959a1dbc3b28b27115232ac0988c131b0a2c7403e4acd865e017c168832d058e18545668b9308a218fc2bf8b272e892e4e59388a9026252ec5fa4b27959a017c34f832f05a20cb4163861502620c8c1838305164e10046098d85171711443b7863f2d520e7a593c32f00be0b4419682c7159a351456dc7650c2a22a4655813108a25a3c31f857f15a231145fd87870abe52cc1c787e495a3503c03d815d2b012b3e36486b71b4235dc3b284510b3618fa566c8a9195604c456688b3101201f45f74ac3865e0cb4365833115852b36a6a8caa95971a749354ac38b6a5214ae948a9915229ce0988bee915309fc02f4131826222a2537c021010d04c60988a47804256d2454c13104da017c13e82d105fa0374bc18cbb1716343461a803727260a7440a8817233a215c4488003113e22c4139840b081a11c4ab795dd0c26184436f88a901f25e62098c05f05a2291c14b8131178e037434b8b9314d30a74936413180be291c14b827b06460cbc1688261048a0b44197832d01ba1d3c16281311869291e191832f00be0b4413086c90d6e1b2c1828a4704fa2964534821d14e61674ada88a7004a2ee45cb849b091629ba523c323065e017c1688261048a09f452c4a39853a502c45fd1952f1d211634b963e849f1a74127963e83cf079c0f581e315cd079e56581e7158510c61228ba882630a7452d4125853a54ba02fccd5026232ac092805e84db01c4422405f984e61ec36486b700be2fbc038843104da008457288bf005200dc9298d0d0b3a5daa45fd19d01220674a0c8c85060e0c2c523426d80be2fbc13688bf030228e2523c15b09621344a468d8c9473017c64248bf94fe32245cf882b164d10c6458888f04da53548ef8d7884db2fbc02f8ad11909017e1368bef065a0cc409d81d5033e357402f815f014e28e42aa84b92c1a20f48cc88b70862233c45f88fc947301c40cf9677233a51548f08bb91a0e21160108ae480bf3574038819f06120c2c4228021129e007c0148091102a46744588a3900be315245fc62309dd21164228c55148e2e5a422c19f004a2b345dc855502c612e445f8845119e07d42768111090657aa566cd45148f067c989919d1162205451cc8d10aaa058c25c88fd09de188c43c426daa922fba0a3c8b12c350496655813119aa28e40928bef184e0cb4198813b03aa0a4c0cf816100f2201c8ce9199012a0244000814704da293a37bc1970ded22fe8ce91990d4d049651c8cd5195604c445f8bef148e049253fc32d06620c1c1858153295a181a523d3b51a89241e3b2839c917f)))) (q (q (ReplayFast.packedGroup 6 0x41421d3c70b074e0ed257bc4550c7d02be21980ae95eb319c8394a7b853a29ea163c2c5285e0b1a515cb8b1455012e02584592f592b5e06a8e0a95ab3afc06a8eb0937b10e498045db8e021c0c3ef45d98afe17642ed85d7137517664de8a250bb2286a273c4e909ce2802569c67f22b114765698ad515ea147457e4ad58a2e145457b4ad395aa2b4c2898ad691830d444604d798966151c68a4bc982522f226bbc61d089d24de0d384b30aaa205445988db012a24dc47e4d758496361a6b9c1a712d9355601b87f29a9b4fb4a0c4d45aade30e424f844926c1232e01884652bda22cc45888b51122226c0f8840b035a015424280f7069e232c2514d43924e54e261bc037186d3506b8395969a6b069ca3f4d33911e224c8ce889b116a34c68f08d2faade145423240ff89c6102206cc0d901fd1cee39d87909a47114426287630afa141c241815d24c93456245958a859b08bc1664d1182d23caa3fac3030fe93436039846123b1034e0b380d29a1710e4a8546d78dae51d4a2e89209a0f341c9f4875d0b2a1902683c6430c8a16542c998488d831b0486182451ca91b06123824b1c4510ae201842a8af315e410b44d78d8e1b0426b4d058b1e162c84846b38d8e1acc24a4cff834e067c8224cfb8bd2491a67bc64b22f933b60c9955e86670ccc192826099cb1a9ca6a4cdd88ce06ae0d5953e999b4784a6f8464997f2244a8c4cbb83764a3a659c9272c2d32be0b08cae828f56640a34cafa2e2201caf2406d80da586a655c0312bd9329eac88c9b88924f8a64cc2852325222e44893708dc31ee41ed888b0dc121f6394874b10fa0dba1f1c30506ae0cfa1efc5e327290c661f1831907bd076e36b81db28e932561ed923528e932368ce88b12bb93216aee94df2831320601892bc98fb5064a6f8c7e98ef1a34b1f4bc788a22f1a02bc1e100ad31d634b977a98e31a5cbbe4c6b80ea499a633c1e12ee524ae2aa8d9088ff4eec23f41fd83fa24aa621c5611885318e13e91c094e706345394c5f816651825d4c4551751241e1fa89068dc707243714c5d88be57f262dc3512ab50426084943e8df304c469942418df209021b5c30106d53156a80951698a31124a354c4da66210325aec0a702ce2d72623c1bb1261310e26295469883467444d96d2987702cc0bd84d1033a055261cc0370f0e117461bc6770ce20a6c2d093c8986b1e1c9b0845d266930ce230809d2a0a0732091c67f024530be02094b0983f201c405889b1126142c2e5840c8d4f22cc35388b098331a74b8e4c13848a01523e2c5930f890c3ea80830e981b1d8caa88bc6980f21040da4c05848a49ba601c467299e50425ffd31700860afc04f983697f74c5c02393d097eb07c4449936d24dd2fa698b809d2a112116122884490771a1c41d4be5924e0b125efc671124e4aea5edc6032b251106220863e97ab46c4c1a4bd3825206241054bd1a79603925c9c7710a3d2df6005987a96a34ed47f04b4f8b1e5cf2560cac116a22d3c5be8b9296a31e943d6879f16a12df63df87a90f6a2df25e7d13909163f92365d0b509163ed2255c3310d9612aa5e6c58b2b592f2e22a8a829793008cb0f46698cd208dc2bd437389aa0dca5e3c76327e92f16aa8850697830a3414e947a977f465413c4bb9852e52ba353c839233a1a9a5d9c4b910ea201caa94baf837e55c25d4c2970eca54ea5d3c281053a4d34bab956497431a34234457d88a2531211ac2350afa170a5cfc27d2fd12e6e005831e8fbb0d8437387dd0e352e5e3579844972b153451541038202040c04d4b8b971644e42a3911097271e7454a4b8fa5aa2ac25c5c5490a9a441a515d1412212154c898414f867228aa06dc107029e036c9b24b27a6224dc21ebc89d07ae228a58ec287190502eeab8929101752c2e262936124c62232297d1fd0796026a294c52f0a52113a572c4510ec654ea56cc18706d911fe22d93be83f7155c0fd40bd88fe042405e4a638dd21c6a52eca6514ba0b6c52d48a1aa5a5822431c68f0d930a3ca5d46c5808e116c20e4431a32a50c2185c6b70d960c14185849501d90e6e26d93da8263357409884310d9201741cd815d00f22024459818907e61b1448388631b0a35dc34c846690c701e440488b3276a11942a98c708d9310c402e839b02ba01e440691e5101607c40bb818905260c1c18283f3073a1d0c362890700ee1724c3780270d920c7c08581fd05f608ec8e18d111a0e311cb118d148d932ee45cf9807179d0e6e183830507e60a4c1cd46c58526218a218c05d17de080e0c6940482633574098820319aa2ecc2188323065e098434f86c9085a0914450805d0d8a1adc19683230c2a11649e685b50ce2298c38d879508f615fc2068899100a49bcb008c388d93091452f443186460cbc13086c90d6e109c218859b0e3a2c2c6aa443199aa0c8c19782610862471440087ff1122226c20692fb2c1110c6191832f04c210c452f4ac38b42220a531c61508b22b0a134c4552419080e09886c90d6e0cbc19182030b9209a42cd88a7174e162c1258a62914f091cbf142038262229c101832f2afe2ecc56c8c372dba33da56cc467116246749c78c26959f09fc64148a78262357402e8ccb159e2b645f7861500ba0cbc19688a7058a49fc67696dd1865229e0388455280e1b14365878f2c02229c26b4ad988b2) (q (ReplayFast.packedGroup 6 0x100c87581e127fe048409785c92f060a2409897fb29761a347ba8d6f27ee4532090c96b009a1724006801300ca251c2f885f30bd625fc4bb898312f61a3436983530e1a247c4748901063a04829ffc96b080610928b7c69d0d1a45ba900c00d002648026bbc497179e25ba633c45f00e6133c6bb49ebb0f63bea387c0f706a627ac38744bf98ce12fa9fac04130a14f86458919d27b70abc04a53d59d3e3a340b38ee4a7a301d42658af0816b03a405a80e4a7934624a6f95e0a77f12cc2a49606a7631a6485f53a7926e48a433844eb891613ac9925399a4aa119a969d5692649299e18f8f4e94b329d452c82d914cd47d6340828d054a47d2825c3632095369e9698da71d914e5e0669354a7230f441708a5ca70342e49bfcf6f0016392a9bcd0bb26db3dc40058e4ca6d703d41d69222a34b0bbc8d25365a7aa148a964cbb70c813e5e26285069d473e5c33c8ea295572aac33c92c8a6b350b40505355868a5b129a7c4e91f2d4d1e06780cb131d3a4637e822d1d211c4607a96208243048438842378e0a08dc19f49378ce208dc33b4235846a170c203801e8ca312cc2aa89372b06194432780952cf2148a353c6a708d14c262a99308a68b185433852d18922124c9684b5d853a2d7299ec8750972403a99ad0ed262a3f0a46ed6b52c4d22de2a384b3057e118445b8523033a0284014841729825bea45bc8dd116d35362258d0c850f0a1c6a6504b845e412a700c76f2d1e4644700533196d62db43da8b46a64715943f453198aca5a2a97bd2f7178d4c36aae93dea6134b6438f9596a6030fdc96752f7891a53b296ac1c12e1905960b2900a989f34cc9b84c01848e300233ccc4f0cf132b614e91f6989f4b4c96a816b02ca3ff405f815d25ee367c3b7845126024c642838483098e567c13d8cad189d4c062a28565201640c481c869f301e4be649c88b304f618ea97bd2d502ca40d4260900aa5ab05ac0b28ffd017e057496a930520694b561f982930ede5584ae782932d26460430c96ab2d954b4e0b28171205d4b267ed81691f294b06194832503b94afe3b78e0081d703ac073444b898e112c21f87c4a57b13142af8b0b0a014aee2238435052e4ac432243478c120a1431741db868e076a3aec7510eba4aba958c7590ed64aba758c6971d614a9613e93a6915b0914456529f88aa0fea94ac57f3099022e229808aa5231dbcb47863f04f65fe229ac5352c09197e116865f120122061d9836f036a210c440528d8782077204cd7d90376004404c45738db21c942b986aca5171314b5e5289812249b6a6f94d4a4d72264402888f233a5ba2469c48b09da233c4698875112618049bf9324a4d3234443c952509dd499e2418c42a4c713440aa5255806252f291ac0a7028522de45b96faa467477c64dc45d111e326c8cf521f811a61ea330c28d0cc1484614491fb853a4ffa035c041084601aa8f7c85718c52e0e6318b832bc110c61578093231e10c28eccbf5102d4756aa993b52be1470601596e4a3675e4c5b151b18c125b6a8d7c0b302f6009465f466badf6226c33551a7a3c2537cb6b47938fa61e4a8d2c35d045e09828d1c2832d7d467e44788932b22465645a9804a3231124a0a94449a47157c691518f80562fd440b8092a31714bc0ec516180565bc247fc29d28f923de9a3926e8c1715fc9d045ad8c1616b239bc73718c522b6015926f1026472228dc2a50d2e23dc47f85410a3622b443388b913ee0b9c3d7961a97ff11845ff4d898afe362288fc0312dda015288dc5532be5174e2e98466a0df09fc8e0506dad02026a831c42d2bc51f2e3e59538a0bf0d8438c504b87965e5a375c6e92e1d0c5e375835b062d411637491fea00b1cec9228644a0070974b2e5001852e06643b78bc4807f0664b07403da00200fc01e97dea003019c034825723353ffe9b8831e9f4b172418f44f789ee1252539ca731f493fee30788ae9f5f0a549c64d878c0622ba641c283190535761418d8697df33545398b7d17de55dc6ae4a738fde4c145398bee9f4b04c468d4a7394e633527d0c4b30a8e235a744d19f26251fbe02e8d1a82870a149a48e890fde205442c809102861892542c04708b62a127c6c45f0ac2071c94a472ba7c246549c7466180f646448d7451b8c0623dc456866111fe219c8ce82a513ee472404a82e72cea0ebcacc851b2d4e1cacb0a4f09901e216c6314f01a32a024a775d35523053ac6b838466895712ac21048bf853a22fc9c94635901e1fc42a084832faa18d274cc629308d3a461db80f524453a2642b9489000605160a286249d0f00acae6454ba0ae152c82a4e41880e111c70547f18fe2103a24dc405086a141c24d4e0b886a19142ce4e01937a5a3a6c1c2831b0536ae1e1879490670f0c3e9840082bf20cc6d58ea31d22057c75b4df788be01125d3c609174d377e2c78f009b5736ac74c8e889b5705b40b18e869b4f059c74d4da58042020a536c28314d9113622696569b470a0cb5b4da1804252ba6cbc58b153910ee21d844b0a1136560d783dc9b270ceca794d91a0de3e826c6d2332066058c0b48eba9b1736c41258ecc9b0b122c7ca4d8384fa3b226bfd07f1dfa058481d4aab9d1e5a247784a7194c229c410d8aaa808b011404d4d7b806e59aa5c5c69721691e9e01d80988773195c1dc43a78f4e0e9a2a5c54b0a8e) (ReplayFast.packedGroup 6 0xf0c41987930cea0bb409689b9136e087c4da40e79382287c10e89e0819f06bc7fe4065861e1f74222843506c2019436d82070a1204f406780e6827b18b44c540e787ce081c00d86db04121114102815506c21c0400984a9021e0cfc113923912c64f2c00d800d01ce11140aa82011352263c4cd89d3027a032c9a742018602006c00680e7086a0214222815509363a1427384e9132626ac4ff834501ea4d541d9820089cf3a8c09e894e89370c044ce8999131a267c1d9834501ea4e5c100c6ff235501961f387dd06c20194067c6b70e3501960328da9012e033c22384350c8a368a067c9c70f6e272a032c3f30fba025c222843506f20e3c1c485070f66126c067886900ca21b400d844502b228344ed89e3126a268a032c701001a004c100967f0be60192067c361012e417c51486e7019e1edc4d18e091432139c7f485871fd5033e50689a1019e282c27386271fd524d65029237135921b63db89a1019e139c7e7869f1f6d21a604b8403084e24d2187c30f12cd1f764c180970f6225fa316c62d130e28cc04b462d812e21a443693cb134a1f7431689fc934b025c436879f10d21f744fd862d893a025c316879f140121b6436879f0f422832436ca270f56284a434c30f012e27d43cf89ec861f0c3c4c346db801a101400d86eb0dd2298c4d3835b19910c3e04b8d6b061e285c4d286db012e1ee44ea8a188db7025c3dc83d1080e10142018bb70dce48bcb87886d140a26ec4cb8a21095228bc36d83490dfa08ac50489e301ee0c041d4922310d249444ed8cc72459269620286e9134e269424a49d593f612744dd93cb13f1269e20284f9134d0c3e04b83d113aa0c3c0ae800d0036284437593cb01d928460ae800d00362f424eac09707a227541874a0194222862215d201085527564ea815d1ade125c04b87b9140213a45024a0182ba35bc7ed49d593aa4f2c50b49d582ba025c1e889d51ade0c3a4eac0970f72125c70440cf93aa033c5004e85a68e274c06489929c13281406789da9adf111421a84050a121ba424c4d6b9ad6289c3e18a129ad71ee43dd8a0c9a43101424a47c18f861f045124a17942e025a254c405080612a24d3c6e90929269604b8445086a0034202801b134e14243da89a50dd64f2c3748cc889371114374849a8f67025c006801b01ca03b410486eb0f65277e223843d13930efcc2049bf8c4e2722316c9bf143a08744ef45d9943218b451343538bb20d4a664c0e50931275e69095ae825b04b410c821b13ad331e18785ed13f513de50286ef09ed288e22384350bde18fa50bc7b5130512a629584a88baf288c2eb8a16979f1c0c39992ae94671e744c14a2d880e4aea514c447086a285438c86e70c7d28464dd89f9843a276a187c30f144e28943da89ec824304844bf47b38f66284450987b114191ece3d98a270f7a28b23d9c7b70f66289249ac9f913fa1edc4fd486d90da1eb43dc8a3290db28a43d18a268d5f1eb44c5430f861e27d43d889f0861f1efc3dc8a2c8243260c3d88986812f04848a58e85088e025c21a98730c8507d601893c2833700c4a5a4121a60a3a12075c6f312dd025e04b8efb088a10d400d80eb0242120cb9080eb0242120c5e78445001a006c4e2817d06fe03b2090c27b2b3d03ae07586af1992331c13d807b101222cc2238435205a0c3ca6a8e0920864a4454440eb84f601ec4058893258a331c0b08cc904f601ec406884701d635ac0908445086a004c21e809b129625bc0ce8399072a0e3c1c18501130e257c4b389630a8a1b6c1a1874d03ea24d443692508243025c090819b129535ae04b812109b2066c5e7899c81d725bc006801b01d64ac42228435080e101489c8d6f1ad61d6c06352b184f601ec66381611992203442392b109c6252c1cc8986a56305840888013087a47eea4d81f4a1333384a0d81eb26bd332620190eb30f642fc7ba827b23f5331e09090990242331c664827b00f6202c4498447086a4ac49eb863ea1334c1484c53ff8d1a52ea972d19d113660e295dc6e70b354a1e11885c69dc325ec329898a9d0b3bec04bc435001a021c14880971d0a44b420190df217e037445f8f689d5b223c8ce94729d0b0a5c6d4c435001a021a1a9ca191372177450d409786a642fc21a800d012d34e621a800d010e0e3c04249eb92be25dc10e895286a70d4c4bf46a78aaa1a9a1a9c3530d2e452a1a9c68d06a6048402e92ba86a7111c21e83528d5f100c8754121824242fc00696391a721abc78989eb26e134e63578121217e2df4ad749eb88063b843578f13024242fc009888f113627ac742800b262e370c5ce8f1893d727ac88846af824242fc00696390d5d27ae2018ee1088a10f4699919f1e191abe357812113d642fa357cd39002610f48fe829b024242fc04d81c114e61abc75697911b513ab6009843d23fa0adc2038403262e171c005852f22ee4b92357cd39024229cc85f84070b3a004c21e91fd056e4c5c04d81c1001614bc20186af0dce45dcc0d4d39824242fc009931729e210f404d81bb001a516c943857f1a7210347568f0d1e32223c307944aa50f004c21e91fd056e101c20193170b8e002c22384350c860bac9724d7789720c52090c435001a0484943920d1aed04860908efa9b5b122caaa4c81848a32021a9d2711b590486090831d8806109c4b54121a222))) (q (ReplayFast.packedGroup 6 0x18c35b859d07c1018e03180e7234a08bc175835d04c60efc006801301d617c42ad806681d7261c1f080c880c703244c3806301d60f82031c21f130e0194073822f05d61f843f483cd00c60c1c1cf87ef002607fa031c103130e01943f4806301ce1f841e6821f045e0bac009839f03ff07fc163406380c60ca4081821f073a039c4c380650fc20f343f480c90c3e08bc1758013087a0b1404d85310bcd040e4c380c90c3e0bac316833512fd018e073898700ca1f841e680c90c3e0d442e6821f045e0bac1318261067e040c316806307490cd631589568207261c03280e70fc20f3410f822f05d60e7c031c2c5009a261c03287e90b9a087c064879b01ce0034009843d013641b408184ad0be2018c27c85350755087e064821f072a187c1758435001a176210fc447080e13a437a8e0a80c7261c03280e70fc21fa41e680630ad10326073898700ca175c2238435043e18fc07587e1079a100c203917f0fd219142e6879b045e0bac2028013058e4ae42568781066a0d5c2fa839f060e28bc924855b0de6099402683ab1306257c4a3894b09c603240ed4357880e1014182850e866b14c414b827b0afe08ec2028383066a098c9248131109a2f9a19ac3950bea07fc032879b080e1014194832306c6076492486cd02760994379804d066a258c1d4887c866b26444e889f113d218a44f3421f8bae261c03280e7045e0bac21a800d00260cd4194832506ca0d5c3f087e9058e14c42f38087043e0e922f3c2eb0c5a0a641cf8181031a076210fc15d0bae0cd41ab82eb12ce25fc4ab895f05be087ca078ece866b10d400685e701ce08bc175826104c61be42eb8435001a004c14c80850332064c0c686a90be6019c51883350ab51aa64c380650b9a039c11782eb00261f843f483cd058a0b1ca2185688c5b10d400683830bb3021414c45d781ce08bc175835d04c617244c380650f36111c21a85d70c8a288c4c1838912be0de436b872912c5175e69c82990bb1173638087030fc1156e1178447002610f416392b924e2412a271c5d1140e2764501862913290eae5128a09132e276c3148a04865b0cb41d58a2487c325dc313897e87570cb451085cd14310cb62eb85cb0ba2286a187c72d05b7520ca3a40e7887a111c0738677021e261c4c5895b12fe25ec032879f136224fc47689230ef625dc07587e113061744a3a895f0dea0e2472040eb8bde28b2073c0e707860c3c3c580eb0fa2261c1d5896681d71c0c073832d080e10141e1830f0f0a1b343c4898707c2256a073c2eb130e019407387d50fa603aa07fc29f055e3d1a075c0650f361c0c21e801323fa111400e800d0036256c4bf897313061b44316810f05b625ec28687830caa08b42e8870b123e248449488e911b223943bd85ab0b5e25dc35480eb12d617c47c48c71233e03fc3a440eb80ca1e6c20384051a76156c36684e301d518b62238407087a100c2e1c6750462170c2e3c5eb12d50b6e36880650f361e64087897b0ba21c2c48f88e90ef625dc1c385f112d5043e2038403250d039e4c3806505d6111c00e800d002610f400d896712b625fc16d810f0c5a0eac07387d10cea25ec4b986552166153c86643ab92b625fc16d83ab00ca1e6c2238407087a100c4c186d1069a1af433a82310b8617242f585e50e1a56842e346bd869a1b44032879b0792258c37083db12ee22249d2892312f61744386462d92ce25fc16d8a7300ca018c4b5410f85d6256c4b3897f05b629cc4c380650e06101c202810f0f0e1e0c36683e10ac6414a1f0c96712fe0b6c03282eb088a10d400e800d0026006c3f4897301ce1ba44bd850112de195427190c6821f256c4b3897f05b60eac032843d00260bac2238445086a0074006801b021e0f843f4897301ce19d44bd8655216643342a384e7218d0f86032879b0fa2260c368834d07c1043e175905280c71c0c009801b08061094213862d25d6018c298852b021d18b620187e90be61092314c0cd0e1d12be2028403021a12ba2fac6dd0da227722f3c0870bb3368c4ab44ad880a100c25644e989d227344df89ca89d31764315862914390bae27482eb04ba0c722e3c5c912fe01943cd8407080625dc2fa86270b8e192c35142ebab5e100c20384e9248e25ec4bf82eb0ba2172c4c18a2d12ed0bae00584e90806101c923898712fe111c21a800d0bce0bac4ab80870c8a18ac18f8f0e8bcf25ec4bf8447001a10f44ad86750caa0c7c788945b027245ac29ac62712ed13a61688953130e14d4128c98312fe316c2ee891f24f613a4128804d063913a6032879b080e100c18d8229045613a44ad897b131645f43258b5a8a6b0b44283834992fe0c744a9800d002601a42f68977043608744ab895f07120dfc4b3896306920ea43704507801a004c20189d689d3101c20182290456256c8bf897a86a3101c36786d90da2167450d425186a209444298c5a86631124a8e42078662081a273c191263112a614996968937157c945447d8f362e52215c0252ea50f9e23e853487670f0cbed40658e860192180d7f70d790906126824085db4634a04412b825633d2104c67f2ec5081e194980a840b10e462842018bfa4ba209ec451181904b62af8b0a82431124b9540e7880e100c67d4065812e0484187836100ca18b4223843d12d610ac24e85e70bda4f2c38d86b101ce) (q (ReplayFast.packedGroup 6 0x101e26295068753101c34b83a920f1101eb77906087530ea482943b984f6101a1d4d061238a07c445a880111224edc1d48435081a119c1dc857f0d3e18549d08ec0886b41841d48071238a1ffc44d96090b4207c445a919d10022244122824f2c7e5784232869f001a1514206840b0afe5b4c24188c321363d0c30a846119664d12203cae5217d0ea61d49061080e414a15ac2850c120ad4bc742ad90ae0a14a18974b27b20ab43989754880f0914201963e880b226c0f8948a88071a5c83c4401ac065d121f0d6fb20ad0ee69db824518ee3afa1d4d061075241cc1dc905287b7092490c43b9a38a09143ff81f12c7e226c45a869f2c125bec23285a1075f490c83e845d290d0ea61d49060875742142ef9080875341ec1c8963f048a414a1d3d31128250e6620692e5111d0e5e13d834c87231a348294385912254549ec4383a5563ff21bfd48b27b10d8ea6796fa86bb1a4cb984357801a1854230807308a2353497043538056590460184672a7e08fc12488b31162041442b919d012203d41db8821050a182431286310c5e1ca436c858311be000c23b948886a31a14b73434d855e3c048c9434984fe4ffa19ac75127450cb606a90608647002c56b8e18863b0a7c122827d0e6d0c6e0b996c2861f5f74985430b8f1e3b8a183c3030fd508c611885e5245107a63b18451260e09ec37d8ad10892182a0f3c699254507960f381ed03d2079456343058de64b320a2c60923be225c447885b10ea05143f5410181ba3d32072c0b3004a32840aa8c5f03ba04041bf80e485df537c69a42eba5ea2cba16fc34b26d6244a16dc2db02c225f216dc9591ff90b362e9850a858f0fdc3f44263ac1260ac03d42518c06146c3174235834e194210fc5471999076e5448f7082bf1194a60841682b313fcb7d410fa242454c7c1908d19ca4122081c783249103ae89a90b50d2e441a064d8711fc1025e83c81171fc102167028e571c2e33946ec4069822257a2032ca732f06312a031c40d273a377a00ec18111f1006e3078bb280331b4c3874013a5d617fa006c00d012e0324031896712fe004c3df89830dca2f3c19196848027003404b80c912ce1abc4bf400d801a018c3cd87d70f9a006c0098019069a00743788065010a262c1d7806907b502162d084070b92166c1964069910a49ec444892300360ebc00c834d0026018c006879b0e1a1a9436a87790ca6040a032c01d00360194031401d801a018c3e6898b0032004c2d0801b001a018c3e6879b075e01a400e81db0e5a25fc4af8ee10ba20b6a034c01b075e006400985a1001a018c3eb879b12be0d342038c950b9259ec1964019801a018c3eb89828027003403187d7130625fc009897b003201a43828063080e10140ac40698036003403187cd0f360324034801d021e076c4c5895f0c960ea41874065872e007200cc00d00c61f3400d87050de2101c20283050d9a1ce407587210f36100c00c891f24f6262c1dc877919ee256a00cc0630e0a1bc42038405060a1b343a9801b069a1e6c38686d5240e25ba009c00d00c61f342e4801912f50036006806300ca1d9c04b400d80c6003421a8013010e0e6404240138192259c00980630732057a0edc063070a258a0afc0c900ca025cbfb8063080e101400e815994e61d52075c3af07522792032c15912e900764ab82df12fd006e06489668027018c222801d001a004c00d894b12e6056404b876500ca29cc303897f0df20c2c34b93d50cf2312a032c01d00360034009897301d6056404b8063088a101c202843d0eaa2f3c941898b00ca35420acc0c912ce1f0c4bf40eb8192259c03187610dca1f0404b40c980c603244b786ef086a003407580850722255c690876f1b45040e20284f681d7018c064840512de1bbc27e84948033101c20180190b7d03260758063080e007400684050026006c064809702061c0c399815f12e625fc0ac87bd0d9a1b944c1415f92fe018c0819187129e483c4b880fb07860324a9c850d0e661c0c075823b080e10140ac86cd0dda1b941a988c1130505660318a7305ba0e444ab41038192025c031898b12fe1e94b608982819303ac031801d001a004c00d87cf0fb61f644bf898b12e6260c2ee86d500ca0e9c1be896280cb019406440eb80c6101c00e800d0026006c4a980eb0766043c4c5897b12fe3b84081879b0fb61f644b989830daa1744385891f11d249ec0ac89770dda25ac2f88d9b1b3a1d742cb4159821e25ec03183b31316004c21e865f2a96256c18d82ef077e0b343be80650135040e03180970f4a260c91085f312d503ae4a98447087a03ac00c85c70ce103ae4ef80eb06ba018c2238407002610f420187cf2a721004a78886b0b8503ae2238407087a100c17785c281cf31d463890ce80cf163c85d40658a1a144c257897080c7039c032969f00ce018c1a4898681cf03ac033c06312a60194031806912fe0b741c4895680cb040c4c380650f36019c2fa806300d2039c2e484450036254c4bf898312be5b3c16e892112ae23640ed80bf1a720fdc1c78379129605644b1815f09b21d320ffc0dd1ea5040e03380eb80c6254c128898681cf018c28340c98a2e253a00cc447001a0064009843d0036100c49b82350ce101a64a9897f05c2259a033c063001a004c201831d00d210942f689ea80c7032430f8987080e) (ReplayFast.packedGroup 6 0x16fc1c0810f0b6e3eb22dfcfab211616de8cf939c87030e04b7545b1a10a165c8414403a0c2414c2d884030a2516c6523832c8b3b326c6998e12825b04b42814597a8e6537cb754583854a54fa2bbc2470d3a00dc43045759126465213bc60908ca22cc45888572912560c8ce889b04ee12dc8f0956f01f62202201c4031af514d6afb82a124622402276c48b09d9146e9d688b08a270e0c79d44bb8c2a30e2225c1af043d0ea68e99745081a0b645af438381220ea400583832a9238421c1c0910752002c1919317000a4a740ce82910cf6020c6f0818107050ea619680212b6a03720a8c00d27561154686815106d90d5e8f788b2865b024470742f584b660ca147c00d0c2a1154686846100e2273c1ab844b0b622bdc9d08d432689098eb7d908881230bd48308513065a098c75a828f2a6652ec49c880710121a4c8ce889b116606b41d48f3b20fa4784048851520e90ea68398f3b20fa5bec25d878720e9098e83083a905ea0cb432582d10062023428d828f2a66098c221880f100e202c37e823f0492216c44d830703e206b402980f70569146e75a851385ea0ea483080310522144a048c031098a22342af809126c113e601888b1060e22c427c889b0dfa5822048c19d093e024492c81ac8a270a140a2961103023ff2283c705301113a602e84e385220ece98b800508c22ffc043843924e10dfe14894ae865b0bd41428cf120f50bd6830837f076613a41d982f506fe0ea4830832d1d6a2e04283872b0a250cb61d9837f0752418419684e30a0e2ddc27ec5a12c1253a444e44e39d763afca098b770ffe16849a943b3a0f2172417a83a900ba0ecc223831f06fe3ad2223c61508c22ddc93885b106ad0ece1bf83a920c2138c1d9907b088e01eca5d880725ca3cea223c283076700c475f8e71072e0ecc75f42f586fe418417a844709d33af484891a3297d111e1d4906109fa1854223851b0a6a15d4a09824b2dce52fc3ff911f26b613a434c827b113612ec22e8ba508ca06b4337851505ee1f3c84745758c9632dc65a908109f21194b7d8553211230e484a451b9d763adc73894132dce13a434c96fb0ffe3b0475c87870975111e27e83a920c200c45bb84470b425824451880523b60a0c75d44fda0c2146c28984fd0bbe1cac75d44fda12613f475f451ba0c20ea41968ad50a0f424c27ec283297d0bd683c83a90b920dfc83084fd0c96185417a827b088e141c28d85750aee0c7c6624577863e3ada2bac93908ca2f645eb84f91d6d146e22e8c3927c6201c458807b08ca3adc2a98ec0888f2ddc2d09609113a227c40488b500f6119475b8cc50aa6312476042f58b92111c283926b27ae18540188641271a4f8c61b87ff00aa08ec17a82fb2d8211ea223c61500620afc2308b77294e49c42d085b72c1222744518891100a015411d82f32efe0f0c23082bf00ba1f3c399879507de111a27ec5c906fe0ea4830803109fa141c28d8397076749ac9eb80310c8215d497287ff00aa08ec17a82fb05360ecc0498817113e58243298a7704362ad22bad63f14ea086c559451b863e3afa283c31f1ce113f61bf83a905a241841968ad5210a318463284670aa6146c154909a86ff0dfc01f907889f722cc45888b5112207c467c840a875714540d642b1916622c48ce889b25ca46848f09609035a58fc158865b056603ec1248879264213ea1bfc37f20c20eac8488d05074f0e9c20643ab86fe01c41d482d120c20a5422a83ab0c9654ec8e686150dda15fc2cd857716ee13f429a850708ce582c28d453583ea3cfa27ed0812c163cf21d5d061075613f428985350bbe41da2adc8b3116222d4448919d113607c48d096092916196c43a4535ac16424a289cf3f0bbe3d0227ec3a920c20cb427e83a7212513e601888b3116222d48ce889b03e246848f09609035a015411683b701f60924411887b108223cc2d5857510f2560c25c81b486ff41841d4837f20f2192c27c85c905a20a5422a91cd0afe146c2894507801a00c445888b527c612ec0f8843f08ba1c8c39980550476141a28dc031081a573444788991126226c40288b52c1206b4a9180548a270a5422a91cd0afe0174658840d17fe3cf464d84f79a6641fa1bfd061075213dc83c85c907524184018837f00aa20043ff81f11122467444d88b509fa11941c28f41081a143eb69840a86ff4184018837f086241ea1bfc23b07520a541bf84652df6154c79d805d065a330c846909b05ea0bec1338ae286ff0ea48308031116622c445a889111360c1c0f896090dfa13f41bf8f4089fb115414a832d010e4e740128fac89ef421406a8f3d006213dc8ec834c89f300c445084672c7e22cc45888b5049222440f8805309f2192c44d81ad01ee100427e450785e61f3c6d544fda1065d1414a8455292d13ee41184b9180d13e623388b1113606b401888b503e2014c07b919d1166224445086fd2c7e0c1c27b837f080113de84280d528e63cf2274c8b1116a226c0f8925489c70ea4196907a897700c48ce889b0126413cb0444af8b965822256c54503d11256446982709f511de23388a12e8a5554b1f88b3116222d42b8858d122e522444d81f111d623c423781ad2bd2237c46480f70975111ea219358888b2244a8a9488887b013445988b11122226c2069609084e4bea21ac841118a128a1d4c3a920a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ec7f9465f865644ca322c58f027210a454e41e3a9aa22c48ce91a11136582411686fd035a22d40f888b311a2535c0d181a5006e32142aa926f28220c1c12481e3284d183615f85068c171174ace92828be7045c6b9432b812217cca6a88b31122561c19591df0c1619ec6f8460b8122535421386788be7024419582d10be600dc642860b08ca18342c780b723be189472c8c9b1ca51896a5181eb1d0d183601b8c850c1611942ac84671cae197c3ff888f281a57a4205840d022a07ac2c891e12852205c44f956e8be7024402e85f309c63daa2f9c2d10be6163c05b91df1b0235f472c8897113200c442d88052b9a015408d8115047e0ad22f9d15d01aa3dea195c32b29aa22c444d919d1166224406e86a923be161420585f3006e32148d096530a1655bc18388e70dfa08b48db88c7096e23bc43c86078c1a16aa2f9cdd90c5a3d42195c32b080a00dc642860b0be64544aa090c08be71194202864b2466326c72b90c50a1f102c20691c518821ffa195c405006e3214195860b08ce119430385f30c4a20043ff81eb1122467444d92e50a1e5732305c8b30ca222448ef8e568657101401b8c85017e0cac23384650c0e18940f5860b2b9a163c8a84625a9464d6c2c782452189182e0f586250c1657a2202c0dd1ef65e0c7a542e985d219142028091001655dca6a88b10d4a185473c8037190a4f8c22e8ef28d4b5354458889b233a22cc448800b2aee1aa42c2840b17e22fb473c86a51df11016048864505d210143578dbd00625354458889b2c12168435b8f110c2a2ddc73f8c8527c6117478346b7a9aa22c48ce80d528e639fa357c2e90c8a101404894d5084e19e46db46a5806e32148d096530a1655bc8db865b096e21e2202c40508aa0a548e6857f0d520242202c091080a5354ac386a51ede45147258d531aae156a202c09129aa109c458919d080a19e49718dd08cf322d40f88031279e19e2354cca929a91a9606a8b911fe9101622a829501aa516c044802502ba1554ac394d51be631b463488b3116222d4448840524d1191617486452aee3bc233cc8b31162224444d840d25f6105a322c2e91de219e48998455052a54ec8e686ed0afe017430a80710b2619bc3224679812215cc7b58e47006e3214328913708ce4b943ff940d19da3f6a337c45d0b6e18ba1d9c455052a0ecc5fd465fa33a226c97291a12ca6142cab7822d2a41194601888b3116222d4448889b03e2102c20681ad2bd250342c898308c174b943ff457381aa3964a2d8031000a00947f6940d09f62004aee800322a6029c69390408a6b1a3418e42e98122182c328866f0cf20134a6a88bb109222e443288b31122561c30a864b00ba3b1c5f88bed17e63a3c011840d081616442c28483090a14d473c807300761184174865f1d410ba62bf883911a2155430f8163097252e427787250ae61d0c3fe88350c8224bc13d874b0d3e0f640fd82e92cde090c08f467981225354458889b0aaa18542138a9b0ad215bc22e87870ce21684b048db68cdf02442aa9587175233b4523856f092e109c5a986cb0c5a37a2328c60b0ca23bc232fc0b302fa007cbd4937523ba511c97892928ca344cc22a80710c2a017414b953b239a1dac3ac857f0b2618bc322caf52b91182e048860b0c8a561c77a8ced1fbd19168ac8b832185182e048860b148e1914a6a88b310ae3be46318ec68c8b291c7818b831d91182e048864529aa561c21e860b1bd110f645a81f100624f3c21e4645a16a18c445988b510ae07c48e28c631cb118c6af091368c5f117493891d1075d18b6af394d48c570d5c234432b806e321445988b11122467444d840d0816594c195956e8c5309943608a5e8a6b5354458889b233a00dc64292892342142c29a956e8c4b06740cf95032081182ea6a88b310ae33b46d88c631b81181e72c868d1c4517d63f687ea8be700c48e2940d1f6d12d63b7863e812302448304435ac960b9a159c6030cfe00dcb7583812a7e5f1445988b105665f1c8ce889b096a478420a80fb086a06d2006c00d18cd17b6006935c80b7003402d45e7801a34322f2c00d238d14a600685288bbb00344e745d9801a1f122ebc00d1945174e00696168ba3003492945b7801a1cd227bc00d2a69113e00691ce875f0034227401f801a007a191c1691ff90246048930509ed024604884f7075e16dc27b83af16fa0c8a2e3d3e3111d167649590868647024419185c71b920c7c2ce93708b8f1854b498e11276a37845bb82bf08c2168433b8771116e384c62496331b323ff4232871f2aa50ebe83c84f7075e170e3b785838b0609ecacf893915a216fe24185450d75160e31d88b308ca151498343af8b0616fc839905304fe4f7c34f91d71272201c83e857f0a8a151c44d87652b4641d41d797a526c116fe29c9052802f1a346318b9f10b2216c25888931172102c00b84628b6f385c544987a864702441918e191b92355418f4583a0f6144e1a4905289ef043c75a44098afe4e349f14403aad21022196c68d0b05043e087845321fe0cb21c1cb11275d043e830810f065a0084201945b0a260a4433d8da5010e060421984371ffa13dc1c145b1806e48d227bc44b0b7e112c3048bc324663e9a1c1d08323be48cc27b410f865a100c289838320c20084a2d85b1052219ec6d28087030210cc21b8ffd0896) (ReplayFast.packedGroup 6 0x339c6718801102a2274029805523c24684285834f045603d415591a88de3137403b84110b92068c0f0850d1196154c37890be8e171c2c386470f81ba372a386c61f01ba3d22385c69708ee01dc20885c90346137423388b3108a041434b861f0c120a049a697c5297203746e387019bba4c9c6ea440188ce22c444d81ad114222d40f888b3112257a4b1f80f7049a100236bd1df246634cc860447789ba1b5c7588cdb19be388c3258b8b08ed1bc661c843924191b5622e86d48ddf133c1d744dd80ee10442e481a30e0213743778ad908aa4522377c4dd0e021bc43778e6a89bb19ec03b84110b92068c3868ad9030e1c2c380870f0e360b24a3982af102a467452493d911621374232471b95b211540ed470f88aa0372386c7010de21bbc71480dd27923762385c70100ee10442e481a30e162b6422a90c501ba4f247bd470b8e021bc43778e568e0319ec30f80dd00ee10442e481a30de202dc3808eb11c562b64219843723be1c0e699919f21991c06bc18f528567078415946f18cf61bbc06e85c90de202dc01880770822068c0f080bf1ac621147a9858f23be573447b888f069e467444d91a123c206b4b0480fb1d22244a37dc84521791bc637786f10df619ec06e46fb806201dc20885c90346061c012808304f60d347b846f1a2921bbe03b84110b9209a40d146e5adc23dca370c45f16251b6e0058e788db33ac486146d78c96187c06e8c2d1852374c7a5869708ed1b56267861d075d02162aa8dd9199a561c0ce80852a0637c2368c60f2971078e0058e58834702440f1801703460e5a35ec6931df5181e23084510c2a179c93886068d771aec35e41a383461b3c2a786d11de648cc73c46d18c3e2a246db808d23be2264402888f1136225c42d97830c9600c4af48055035a046c08a823f0dfe1aba367d78508c9068e0d185590a9e3bcc3678e791dee12ec77d46cf80e6177477b41a38c96136423281a301e222cc448840d0afe1af473c86bb8d762a2235ecdbf0d77114435bc6150969189603985dd1511181e24684b4872f005c27483968b7f0a1403644e9816e3be21cbc397002e078c77b8ef906da15fc9e491811d8d0e5e00b8396892b002c76340c78ede031a1cbcef91cf20354147cb831d8d005e0f18145002d08e611c9392828b02440a2828f072e00dc6429783216e0cf60cc833c872f192c24a84e9006e321489e8fdd2aee0e5c72444e9806e321432590b7227a068c30a855922824e84572857f04f60ea224ac037190a33b489e428f828a0244919845d098a467c205848300e21774325920b051e54342a281a2851f40d49ab8fe0828b0244147861f092a05142c79783188a552408044958c3e163c212813915390516229805d2f065e04349814509d23dd43b392bc828b05147a4428f8c96136404884950c0e18949bf84d90c96181c31285bf24160a3a312c0f10a9e44ea303c05d0d6e181c02e862526d9181e02e81451eda577445988910c0e3dc20a2c14501b91ade32584d901e2153c7b681452279125604880710bba1adc8a180710bba017424a936c8d6f01c42ee86a981ba3dc224ac0710bba192c26c80f11ee235842ac80dd229602745f484948c4b114c03885dd052a0eccabb91cd30aa37522dfc0dd1f0d0a3e22980710bba14d46f78dd71cba179caee84cb1166380c41c9434828b1854147846124e1005e0f18017012202dc2df80370b1e5e0c85e81a3050a05143129037096e393a2dfc61f0b1e5e0c85e8f731512482c2df8e4e872f00dca06811710021ffcae695ef11223104205401783c6114c0488017006e15d48a486a91c9a00dc1cb8fe1022e58921cbc39719d51aa60108397010d15d601f81e28a6b00845dc43998ab245321b6c3992e89068e01b8c85199a11940af81a3116622c4448919d1136102c20691a12ade161411688e7246216aa00bc0170a6a114c0cc836d1c9914d67b8914901aa14d485d40178aea0a5c00b46a58a9e44fa00bc45314de005c32f8763002e19042bf8ceb012216fe01895cd022e3f8c06a8f20802f114c2df87631c9e005c71045bf81221d8c67586a5100207c444888b5081610342df84648d4b00c48e2940d1f6915d614b85748cbf393c06a8dd08aeb114c3b7819905d215b45e242e985d215d430346518f462aea316c5590a9e45a2078c0311956057c2328117116622c445a86511122226c0f88c45081606b402a859101e1181e3b782972efd0ba6229876f03323e5a0f1c0910c0e0ab417481e31de1181e17481e31ded08263c382710a860da4084815a83c7078c04882ad04110cae2aa8d40847309f414e91ca83c7024410481e3065608e225bc29103023692195c0370aaa1aa4a6a8ccd02be321445988b1034622448ce889b08164684ab798010ef508e647e88b1233a594c8d0889b006e31f42aa86a902be31ccab78585060e1bf411688e7236e231c25b88ef0c0e53620f1c1db03c508260f18091041244cc89a88bf2f021a4c33f8239050a00dcbc89233190a1d3c14d90c122aa0a4411d98248473431cbc8825d053608e2104c1e315123daa0f1c0910656197c10481e30c59082604882090c5b3994156c58f0d51082604885550062535431688b3116222d4655889b03e2045c08d81152c12015437e823f0d4a1adc104830705591ade37e88570d5f0c1c15a46a5a19e)) (q (ReplayFast.packedGroup 6 0x1a4c33f869708ca5bec53985450c421d340da903907fe5fdc797800b0c8a4ef470341b5a3c24684285956f076e08b407d81b52a3e21023a6c0dd1e56405464d900e8c43122c25c8bc302ce188c31092d28e9302147ca8731897246c2392d48d111d19567df92331f711936447889b2c1200c444c880500aa08ac02981ad01ee224c45a939923824b94a9043a987520c2489a43838062102c20680030e6d032e05383831a6606bc20580cb12d90ea61d480310e620b44392939d0916225c44788991126555442d889b100a22d420b841500a64e6402a84652df603dc11d822b0aa6548436c864d0caa40e4a72873984f609ca39bc815113a22ccc2784668e630ea4026808508221cdc24b84270e62122c0b3818d15d51cc60428fb50e623f8239bc737273a122c44788992aaa226c402925501f2037479a8c0520251cde0428f8f1f361cc612780f88753021420883a90e62391cabb91348e63125c2ea84271532122c6f44383806e0e0a386cfeb2aee37aa36cc3f301a50ea61d487312016021436586d927f21cdc7a58fb7006e029c9bd46d9a16a3ed4adf8547216d0ea638683a9010a1c8c9fc86d91e5d1c8e8178f95273a224c61890308753008404284970e464fe439c83a9014e1c6c7b543a9810a0ea479147398e4a059c245818d14951c9604283091fc11c8e09887230e4a029c38d8f6b007600846a497a3170644cc89b8c332a0a02741948d0e8e4b02147ed47238e4656fc06983f714551c8e04287230e523c82391c44b1fb91c3638687230e523742386c725010a1ca46e893c90e1a112c72347378e661cd6adf80d30aa60fdc85f4733810a0c247de4731861238a2394c30901b91b669e480850612413464d86d88e4b3814bd180f88e3700dc38d43a9810a3fac6298c5708aa021c13d83a88e474f243918e591cae185422e84bb1cb61a7c9f195bc8e47021411c4721ab0a5bea38dcd1927251c3672f8e611ca637b4adf8ba924b91b667cd939d207d021690580848d4702dc8ef8e2b1a6648cc71245c78ec6176c97b4385976a4bda07cc07708220c240d140a980624714122827d10021ffc0f8800323a6224444d8307116a161420581ad08ca5bec37f80f909b661fc8db40a5814a02a46e8430382ea4f92054cf49238a2004448939d1e4102960f08303014a51cc30788152b060e1446540a589f2119c23296fb0aa6187cb7086a3121a23147da939d0916223c9be889b014a02a4251956e860708e46f183031d5a4e72181cde31c564e7464d8d331c4908e601b93930472205440b919d0c22184c4488003113e22c49ce840b060655bcb7d8b991655156e447939c85631bf415844dd8a1e11921d8c03117aa476a166c4110852076e132824714bd039e347869d218902160ed808501ce0b3454484dd1ef63de4b6b88b3020a0ec433d8f4a89bb19ec26e451b806e1fcc8ae93711a66326c8a844dd81ce1374087d3711a66043a26ec2cd01ce076c36c9156859b039c04280770822115456c81a32aee0acebd190b4821f00dc3f997a326e2430464d90c681cf02140ed80e7021e2a2420881392baa109454e420baf46584c7a8410f810a10440878389030e369413d9371112e223c449884f113622d416691ba833710dc21997a326e234cc8cf96132195043e04280e703b601dc20881a315b210e42198129030e043c0cd854515c1066e0948ccd033a0fcc105410f821e433c15991df0b8e4342087d7832285039e04280770822115456c81a30822115456c821f021d021633d841101ce13740ed864500ee10440d180910a3653540cd80dd1bb2021401b8c851cbd039e26e81db082210a420080e68a37146ca68824f0d1e431228dc0dd1c46374c7588e5681cf039c26e81db082219148ab40e789ba076c208842901ce100609c8d9681cf19ec0f084dd03b603740738f871bae3d3c34b80b70801039e0f084dd03b6146c38680e708ce2284b9486fd0ab613e2386c1db2172192c0f081db080218a634b91428a1f4704287451b9c4e3ac473244dd83b6009426e945b082210a431444dd80ee1044134844583460e26048821f927653520edc077082217240d1821f15b2115421c8433088a13740ed93e31162119489a96fb0aa644f461c914a843f01dc20885c903461114098838909ba483421c843324e24ef40c39405004a087c7b8803127c61ffc44788b125661194051854500064c0a10fc077082217240d1844502620e2426e920d087210cc93893bd030e50146ec8e5727c6087c4588e5f08ca30e42a98e6c8713111426e864b00ee10442e481a3030e0784012870d006e4834aaf8083086610e438d851b09f211942a293e30ffe223c029840b0222120c10a838901d1146e9068439030e557c714821f1cbe146c233869f187239b210fc1872abe0094225821f1c0a0674059928087534e4c11c8815102e184430983a91122227c2c8840b2f1655ba38dc44522691c362228077082217240d181872abe1aa2385cf51238a3762378c5471ed9111633d8077082217240d1844515b210e42198129030e137437893e31162119c23286970d261c2a378c6f100ee10442e481a3030e1114094978508ce11941ae86970e171514ab390be8de3187c2024477a7ee097c8c144458cf61c2c23b8eb11c4200dc03b84110b92068c0f080bf0de210f423296fb088a) (q (ReplayFast.packedGroup 6 0x22d4b7d8f4c80d33d441278dd880cb021403b841100ca02440d18069043e146c065810f2aee029460e84451cb1032e03b841100ca068c0348091043e146c22a803700a6021408785e52aee32147f384451ca502967f685df0e1901a603b841100ca584c0d1406580a605d4032940500d2172409c84110b162a7425b842880d3014c0ba8065280a021406580a5024a45747f58069096e395a034c03709f6610c233846522be4b942a283ff0ffe01a410a412580a605d4a0281e1027602147f0939d0916223c699955525ca086a052c0cb00a605d40329405226a192c065805302ea0194a0281e1027602147f080a52739032e02981e1027602dc8ef80a5911e34cc10d4065814a584c0658065014a049485a81e1006e1becb75867f1162228418382b0824b032c03280a5216a192c02981e109f20d74b7d90bf264e42da032c0cb014a019409280b7218d049604281250b2e014c7158a83273a10cc21b8702824b165c7df4065814a192c032864b00a6078409d8085024a014c351939d1506223c219843927c5049614286550a8e09da065ceb1014b0294b0580a5019600dc0298085024a066c3f98e2a8437467444d81b4814b02940658085069e086c7de90c521a6122c9ce96232aaa34cc326421b870a431c1b680851f6e00dc27d846725ca1ffc02a821b06990d3eb7080a580a60214052834f03372a0c5e58433086e16c2052c0cb006e014c04280a5065a39ac7fb915d15064e7421984371a66467c8b340a5806e0234029808517960cb40528e588197032cb05819a84731a74b73419b8196014c11c81251c52066c541423980a611542f28bcb024a313c71240cb84725b8411c864b03c202140658fbd218a13e49ce846708ca5bec2a9864c819708e4325803700a6021422a85e5070a43047db84fb1a661194205840d01960e0a1c2c04d011a02140524239810a08e4219843708aa0e142d8cfbd218a4e74699919f21950e16029823908aa10e421980851af61a7c9f1888f11625eac7f58ff92df64c9c7f7423980a62a0c11c834f81f238a211ccd7b011a014c541808504721a7c5d48085014a396a11cc2391cad0d1e4598105068d014e1c280528197310406287ff2bd1014e1a780532015005e0f080770822534c00b405380a6032c0f0811d80ee1044b09801680a70e142d88053082202441a780cb0c3e047408092991e91047608e85b100a6104404892ad069e032c30f870f0062029c25e93488b63032c2d8811d80a6552408e43b780420dfa065c0cb070b552402940cb870a032c1a783b70752478c40a8817233a224444f88b1081a142c2e58466876f0edc0108bb900a51cce60e8f528e5330742c58fbf188a1ca21dbc0cb076e0e12394c5dd1f710ede1a78085076e1ca42228e288e5302141a783b700a601c4257c445183a162c7158c450bba38921dbc1f51bc50e1606581e1070904761a7811c8763162c1d840cb882202441a780532a920edc06583090751032e0538053255a0d3c2578e2901964df493390ca895f00dc05380530ede0a5c9b1977e876f0d3c02995490e650ea606e8f50870b104403b81a283b717240ed434f869e104403b88a7002d0d3e1a78053031e114c34b84671166224408283b72f7a12c43a192c50a110d3e1a7830920690d3e1a78053255a172420881db88520b442e481da869f0b4418480dd069e014c25780a7255a32046e8434f85a21ca40988053031e4ab4042834f18360ea47938f2525ee07c479488b50d3e119a1a7c053255a02141c2834f2dc22e0c6f94385adc237c21a7c13100a6063c956808500e217749c98817233a07c4458834f08ca15348e28def070a37d23a6c8b103cd044e08982b48e931a3c34290d28e37155404842cd8b920b3236bc18d11f112be053871a876f1a5cb348466875347146e2434fa38a37b208ec0851f69039e16c926e80a701dc2088053034601740488085023a0d3c07383b72c260ea434284af0dae55dc0058f7a8daf02141db96130e921b5a257c031281a045c3ff95cd113612ba3a4ce570766396236bcdd3088b162ca7f43b79e463074b098fed07663faa073c3a900ee104402981a30d0a039a1d4c0770822014cbd081a281cf047403b841100a6068c073869d0d32431c5d490be869f047403b841100a6068c0488037190a1fcc087834f20764104b0592331bfe55dc28d434fa3c6222c40a411d80ee1044222805380a60ea408e8c8919165e0c05b91df2c264034820903d277a3cc469992332075047602983a9076e02dc042811d069e584c1688a730c4200c4053936323bd188631086ab9ef2002c72a46218baa2eec72c93bd1ba50ede1d4808500a604742d8834e828700dc0a1434f85a229cc62c80b723be584c7f68fe9277a3c8c69992331fcd047630f80b7080a3ac4032c6d7218d014e1d4861f03c210441db804d0062584c032939d0916223c44c88932aaa467444d8805116a1a4c33f86970c42014c23296fb14e604442a2874d036a40e432283ff2fee3cbc9de9513209101961db961303c20214032811d187a3e64bc180b723be3e3c7ce888f11264ef48ce889b116a3c6cb7d81b4823b584c01881e109720e04a448801113a22cc0298055035a5824b7d834f045603dc08e882d11d2485c35543b78c3e07842088749273a122cb09888f112655548ce889b116a) (ReplayFast.packedGroup 6 0x87c7418c111b823c6497b91c5024a10f40ae818b02f2200424f84651d2e3aac41c923d014e3c2c28a943281fb5e0c00b84111e1e36fc07e843d09b909de0318b832f06104400081a3002e086c77a869f002e09dc16681ff0c2a0d3c7798c391df50d3e00b8d331de2102c9ce844b09063a3c8f88ea0859b1a7c13b845103fe1854166840d0afe12d2166c61508a21a7c00b888f1a66326c9f18f0d056310fc2734277af0604c400b82771df2185415888b31072215c77d8e7900764fe42308925013a49c465d928f23fa07340ce829b04be09f41399183085e2aac3918149014e3a3a158c615002e11942a28e7927f21184515809d2a0a49c494781c10eca48aa13bcef9043f051473c421b802e3bda031c001002e5bbc6db827d08ce22c48ce939300c6086c23388b910ca55545c184110002068c00b821f1e2239fc77f84610076122c8fe8e9305363baa10fd7450afe5e0c09880171cf24fe410f8efb08fa159c556421f802e1d941fb85cd1df200ec23093f723fa097c38a847b2595018e10d84671162226c8ce88b31122555424197450b0a2e0cbc184110002068c00b8ddf01fa018c8d091e10a1655bc74a82a10b5603ec8f888f11d52232422588e68437119c458919d27262e0cb778001002e5e0cba2857f04361aec77c421bae8a15fc00b978301fa114435b8e8281fb0374740400180024edc10d841101fa0244a808e4681fb0a24bfd800127be52ec34f89390a8a2024459880711364edc10d834901fa5bec7278dd11ca239240e388830f0e1684a20853c81fb4edc72340018692086c260813108224f7c1448807101624e4a5d97fb2332226c449869f0d5203f400080910aaa44ca000d59f09065fec49c8411043e1854000803b08c20274a829271233610945d1932c800315147bc8f8b273a151c7928f8123e211743c38f33000219c210fcf8922b24fe42a3916281fb130414497fb27be202445989392b3e52ec34f86a90172475c2c88585100e226c8cc880f10b604c4208821f01221554aee8af50c6244e46a3845d0f0e022c9a2829b0b4209cc20b84132bbe1cbc07e91b4843f15fcbfd8939043e09dc51593f91ee909de30a89390a8a09dc01d8461124a02748fe9271039a097c38a83fd2eb909de49c85451ed61bc422e8787264e4d1479780018b42105c2098001093e563c0ce853c843f3dcc9fc91370a8e44fa10dc4c105125fec2e186a8841b1d443f0420b90ae41ba0ffc0171df1076e5619608833718549d041458c3e04c4303412d802e39e2092d1c526d206b208ec49f1725046638f96fa82271a7cb9840f9802e3bd2065c19d265d022e30a891a810b0a2434f85530c6d019600b8ec680a736dc00bc0172a92019200bc06500a658dc07c80cb00ca014c042807100ee104400b808b0f1e02441cb84af0e51022e03280530306005c07c80cb0116132c04280770822372c78e8f5300621ccc2ba8bc709f6610c85f40f980a60194b1b80cb0116019402984cb08a6044c00bc0cb0116104438783a901f2005c04840f98116032c07c80528227179c7a440f98f1e3d22065c06500a658dc07c80770822032c18482cd072d032e07c805300ee1044065878f03b60e5a07cc06500a658dc0328053082203e43c781db028903e6045806500a6060c26580cb2f46019403b841103462f1c07c869f1ee903e6b778dd08197022cbc18f708117019401f808a814b157c096408b819642ec03280a5255a104403b81a300a6060c010808b04f615da065c065014a4ab408e40a5814a032cbd1960b1c51032e052806500a6060c26591a7033a05540049478814b03e485d841100ee068c029806508a601c4b7093c91cd602940658e5e8203143ca7d40f99d625efc20880770346014c032845300e2029485b8d3323bd032e72691c5048a1ffc0f8935b113622d469740a5975e13dc2b081bf021227ca034c45514dd019602980cb096e032c05285c900d20194029841101f21e3c048805d085204041d985728203172420040f983ea374a065c0a500d2019402980cb01f203740a88101183a431a080d7a3014903e6208805300ca01a405280cb0f1e02442e4808504ca1b0407c8fb7088a388a07cc5c9082210a434e8b0e81975e8c7a540a580d20194029808500ee10440d1878f02ea3c8c6148c2d1856029416894051ef6477c05b8897111e2264310885b1136201401896092bd2015411581190225029602980770822068c3c7806900ca02946e98bcb08090296032805300ee10440d1878f00d23d2c42291c51ef607c445a84672bc21a7c7be8ba91efd01a620880cb071201a403280a500a5032e034806500a601dc20881a3014b12dc0298175280a1e3c04280cb1bb23c9c9ce88991126201445a95e908ca5bec08885450aa60292065c05302ea1e3c8ef80b72f0222644498693100a22d423296fb0a8a029408895e90e02376a052c20d042a06fc1ff8f8480d301940298411019601a41c4878f1796082a034c053082201a43c7838880d3584c02980692f4611546e587330bca0292065c06500a601dc20881a30f1e032c5e58f7100a601dc20881a30f1e5e0c7a440cb80a601dc20881a30f1e019404280cb01f20402087d39d26224712080c70b28c63c9a065c61f2f063c74bc0939d016e1a4c44981ff217e22d499396fb02010296a0981f1049e)))) (q (q (ReplayFast.packedGroup 6 0x86e0b7816b1fd907fe34e915883c71a748a241ad884a32720d1c4512e7505162499444823f157cbf340fb8f3615b2078c6ad0ffa20d4497874b07b207ec0fb80f5023d031626d8878802f18643774001828a000407894130ffe068c0f888b5018a005c232854501f606b47794145800203c4a0987ff034607c445a814508c9068e0d180fb000203c4a0987ff113658242d094d3018a005c77b8b771cf1068e0788001018a005c1278ec681f7000407885df03fd03c606280171b6e03ec0f180c50002005c116821b0c2a068c77984bb08ba3bec9f180f08347078c10d8615045a00dc07d80c5002e1044b7d8c85034622c4048919d113647848d093af0a16067414d85a10cea10fc750800301465c6210dc001043608b20ffc0c503fd08b606280170db608b407d800108220e240628001002e5e8c73993f91d9508b607d8001043f151c10040fb818a005c07d8db68403571c9b840fb83c6080410f841101f602440008685006e031400b8ef9190a08b207dc001043e080434c81e1006e4dc444788931a66467444d88b523c255bc23280fb0aba238c46284a308ea1faa116c615018a000400b8ef30976117477d93e30e99087ebd08000843700dc06280170fe63be2100c0c5002e1b6c0628001002e080410d869d1d8d086e0628001002e119c45c88651cf23b1c01d8461048e47f414d827d05c908060628001002e0804342869d1da108060628001002e3be46008ec683c7031400b8ef72c2600020d1c815113a22cc6984141837655aa096c2bd067e466cb9b40f980163dca07bc1e31ef903c6458911a818b61e400040558d3a14e2000c00101ed014e25e97608003014c026841101e2068c000801701f2050402a812d018a07fc21384bb0cf211940afd6911de1031600080f10822068c02980f9028201540268411084e005c77c89690bb90156018804d03c2005c208820106da057c2bf95e900aa08ec124823f084e19e42fc84670b424b94b04888f113a228c2058003103a1fd407980c5234247845f898648403192c02682d114e6005c20884271cf219e40e38a8108be37dc133846505761514bf581cd22ee0fe410083672a2505060f08017043604b40a08ef68287050c73c421b802e076e05b8ef6836b1af477b41ad88ba329a0afc7ff03e24b94aa1412d802e04b40a1d4b71df103e600b80f10822068c0f0805301f2057c779414182be477c447919d113647840da91b10282050a0afc0311a6610340af919d11360c1c0a291a123c258240d68465036606c437e822d0a3222cc45a887903e2196c02a890104920c820afcd33081a102c36f80310ffe22c4af4805508ca5bec1248737000603cc0628471117905168ce889b07564782080c67f0d123c5a07cc0530062104407881a303c2000400b80f9025a04040a2825f2df6151c45988b1116a057c6558891113607c420681ad00aa245c25083da8203005c10f8ef281f3000416880f114e6005c07c81db0436005c00080f10822068c0ed814505a229cc08081250a9a1194459889123be3c5460493bc83b7076c000841101e2068c029804d05a229cc00b842717e619e4c218efb04ef064497b41db816e076a12fc2d114e62fdc9de8f02843f005c0ac8ef08437111c77c41db81e2086a0a2c2d114e62ff49de8f0a824b0b445398f19182a4ef2080c00105a2104407881a314e6005c1ff85652fee4ef477c40f981e204b2029c0f100a603e207bc01701e23bd2029c0f100a6104407881a3000203dc00b986f1ded03de00580b723be005c73c8ef91a6648cc77940f180020c7c07b950100ae040401883d718aa03c4a638415101222442a7840b081a4dbc2c885f50ffd040607b94e700020c7c02b9501260a2e6c4058809112622cc20684652bba15fc2ac81011ca6395c72c8c491cb5040602b81011cca399c0cd8e688203078404682d114e64de4303865e81ef1044048810129ce0f5c01884150dfe201c4058809060e07c444988b3238657a4205840d049203dc335846d0b2233e445e410180020c7c04682d12702000418f8b9b0202539c1688a731016202440888931166102c2328bb51c8e4ef426d8ffb1c9d04060928001063e02349828b9b05a229cc080807900f6057413d8145176a38049bc4145a60a170c7f0410180020c7c9828b9b05a229cc4058809112622cc205840d08ce120c2bf8100824b539c9da8001063e4c145cd82d114e6202c40488931166102c2068467090615fc7238101811a0b445da9379277a123c64b40fda6ea4bfa054d5531c0901965bc87e880c70afc28393bc8003000403280fd000242e400080630152332c08082830172567c03d8807101620240f888931166103485a8e2119ae19aa080c5830ec642fc3448f49028a42f2054c0a901fb0a0cbfd40a980c6000405484110122170ca8090b48153018c00080a914ce4fe486485c321864ed4b7d8fbb11662024448955308162eac80840a98b863d2485a93f9007633549da8fb519b242dc64e91830a8e097c12b85f11272283c13d8bb080c74c1400080170752368cbfd40018002005c77a80011706018c34f827701fa10440d18017015236dc08091c48153005c09281db1b8602a478241db802e07fc73c821f0ffe07c444d88b5059a5bec6db81db1de50b3600b8ef0843f005c8e28db6824b5e0c09880170822) (q (ReplayFast.packedGroup 6 0x172400094e7100e226c176803916ee002c2d0800107090bb600686152d260bb21c2d6091c710bb617680688687118493893bc85db02347d24151a33601ba01cc31f1ced00360a8800d19da00e41c242c18daa49248e6422588a21dbc14b953a82a300e401f8384826b0a5cb4740cf834e033a056d2110895028e2bf819a8073028c01c80ab88a2185494840a3800242a400093df101607c48e28e3880730004854803927be201c8ce800127263d7201cc069001a00e409a40a18f0e444201cc02300e600ec2e8861508c249c423b827f08c201cc30a800120ca00e433a80a128a6067400f80a3016656cc810403982de00049ef8d1d017220348f2880f10b609fc03980bf0b92187c325829b058209c41b48039204202cc547801f221215e48d687432b46271201cc27f27be203c42d82730c261844217827102de213c432880b100e00040a885910072088417182e506860f6418886a1121e21ba01cc23d048600e43f580ad01560daa01cc89300720dac242840a82a34f7c40691e5101e213c3f8884d044a122424282430ff613c2060c24528165b640608816801b00048838447001a04d2018c6d50c5d00360068151070a00c41cb40c185da0142018c6150002122c1d58e1f273a1004447889908ba4df48ce889b100a42b48f08031018250421d5c61515b6115444883ab26490e5e0008fb32dc2379a0a8c385087a0084191815102ba23e20a8c00108aa0e5c5748150872f1154038861508ba0ebc2588151852e122ca9d91cd0e8615fc969410f87b2155c0fb40318966558c28a956e801b1854000800d21563b9452380311c7500360a88409070a0e5c000800d1e8e043c6e7400d80d20c24000800d021e0e0a006c61508c249c422a85e709162eb46fd8e0d014e4cfc71e800d099a100a1cbc61500023ecc6f38031848a00c422a8397075715fc1d54409948e0e12185c0210dad05460008151087a0c2c204878f1eb910260008f5d08aa01a430a84610bce49c426984d500021024828810f1c19102622a800128ca2eb4201d24907570a5c321430b800239dc18580011b6a519475941518002054473b8323804200720a8c00102a23b8a034c069026b000488340cbaaa653f47fe406980d2023420883ab0806102420b8429063e0c8c0008189088a032c0b4960b1bf5032e30a8135233a4f8c8f0843f0195111603c8c1f15dd105e20483ab1736102420183ab00d2105c191c615052604d48ce93e323c210fc22e938d033a15fc98d940f08e20c8a204c403000210246768ee88813100c034846d081209a40008444881310442368429080601a430a8ced081111c601b80012832478c8124409806e00046da8eb308122a7c3ff888f189911b620183ab00d200dc30a80012aee11b47599371111e46749f191e1087e11740ce8ee7265e4ebc74f446daaee185409a8409806e00048ce93e3283211747734403875601a40468403063e100c1d580690812105e44588152342104e14d891088130a4c30a8001276a364403c940f0812201a201c3ab00d218540008413082e3f4c774848b08020a5422e8faf174a501488e857f0e8605742598402888b582c6da4417882e080c30a8001088a4e74200889908ba11b4a3394771c791116b058de6882f0a4c30a80011d1a122c200843308ba2e942548ee70e864efc7774413800255dc77143ab80d2105c00090af0756582c70f43ab8002105c85780690756104cc3c8384882700dc000845515b241449b8888f233a50648f190ad0bca40221d5c001082e01a401b84451f660e1401086d7003a414447a900880d3187c0348417075600047b190af16ee002c27e8e3e8757187c03484170896104c1d58293021600042c59371281e22640b7846d900a504c70644138526187c03480010016162c209974304763572225c0012151111e00093b51f99111600093b51f6510f60008fcc882f0004453910a80fb05bc03e880f101a2194423841587b20b9ca1c81f688273d7c5de8f388637067418d440589ae0eba03ac0750166007a200d3e30ab507d65f2867480d301a40fa8f70874f125c55241f5880207d422a8615052a190c2bf957700d20e9a200c0691ede01a44538f4887634e7444a91e51052223c8cc848b28ee42647b085e51e5907d673c806980d20004886406983ea01a41d88455052a2fea1d8c00b000236d41d88ee880d307d4034838487f30fe471f88a71c3d01a622a800108220a5c537842904ca2c0c1fc8069114e38fa1ebcef10713122c747438580023b8a0fac385071207d433d83d68757162c1d341f5801607d433d83aa83eb002c168800114e60ecc77481f51b690e261c2800107123d941c28ced070a0e2413e8e728713037413d838908aa009404343f9848a092c85743db848a362a1c4c00104fa3b121c2c27b070a00041c48f6504f60f5cabb8455239a15fc1d3c0011ec60e9c6e743d7800239da1c4c0010822002c1c481390852365c89243ab9b7e3c3c1258031179a0e5a1c4c00b05a200040858a73076636d45948eb2870b00041c48384872f4f042064389809a0004208842904fa013413290af0496297a1c2c27b04fa01a21c1cfb328da41421b6cfd328da41aa034d0b11c3e01a4762434f8d1e2b4a166c749219d026615f809884bf08448258214849f084410a904b05ed08b6acf84e51271) (ReplayFast.packedGroup 6 0xe3c4ae89650dba0f4c1ec95a901422622236c0610146085c00a8323a7a211b477142178146441c03080a31286442c2c58323042e00540518f5d2042067c6c78ced1f990c8e191821688e305bcb88446da2123d746579020842f028c88380a300c2250c88580150146085c0b78ee2842f162ca0780a31dc505c63598216802b005483280a3814600845dc817100c2250c2388f6e889715547b54171814600845dc80611286112c238817122663394819417180c2250c238844b014611542f2846d229e153c232844b014611542f28061128611c4236914f0a9e1854038887308b222c48ce88ab02e111b603080a308aa11c44a185e52276112ca6a846d116111c622580a32aee5e8c496820088db112c2aa88ab233a028c22a80610c2a01c4439845902e1112e0308943002a41dc0519577002a5e8c82941718962069c04a852305361dc4a5340a380c2250c00a817127a2028c225846d17023dbcad381612e2111b679f9371113220449ef8b811e6d112e0518e78888b114494840a3814602ac0b840a380c205c44a18015014617742228ef517025e8c00340a380c205c49e88943002a075c222844b1e0e33fc2a78a510ada028c622444b802a01844a18171088a2e042c597a3188a3b2a222cebb2f462e04757417180c2250c0b8844b088a3bc2225d50129aa111e459889119250fd6a29842082e301844a18015088e05c484097a30b164dc482a974511261a6445a908708ca0fd43b287870a8a1f920b8c1711d69111e00a9073002a01844a18157128605c621e907682af3ae410f8eba80c310440b880212aee1154038861f0262055c006861519da0a5c19194af239a54ec84f85950b2619bc0304417a33a102614e8094862715642a790fc82e3003400a861502e2003430a831308a24a4476a431385720c4a0b8d69302e20c4e04890e10aaa24e476a42ed89160bb4a014157801a43540068f5502ae003415990e504fa00540ab82b301220034123831300420a5c5d48bb92f2a15bc582924f053a2c6a189c2470d3a32b476a42b9850609f476142b3801a427a12cd0a119ca401a0b8c2831da9055eabb800d082e3b5200ac30b002904b6bd1913280c343847aa90191f822d748714031a64a235427640158062055c00a8ee31702367c9e88943062642bc7b19027223a0a249ef9557100e216c8ce968d22e100560188f5d0062055c0b880151dc6250c88590a90566444200ac157006205c44a184590c2a0b4414989112e8629cc93882bd057208ec12c8933233604b400a80611aba442a0b8c94308b2185493881711dc6250c88583138b1642a41238289109905c648381708567091c204417185265d0c0b882bd1265017e2c58ca916b100c60ab803108a2250c020804d001a18546cf876f17020acc02f831322761854228876f17020c4c22390b9051218dc2a6980c888f2e0485c869f30190c4e02483ab170a5d1202fc2b31dea2e0402f42b38ede06446cf93d1033615941fb95ab0fca1fa42cd859f0f1255d4b66820e80bf0124bd040318c3e04c40ab803100be0acc189431989663452189cf6b12863dbc9da83190626162c9f98d11281d0c669f98f1c85670c640ab405f8062187c0988157001a0c644a1804d00be111c1599132888f112c85c903327be02140b48807301a45c4223444b8b165e8ca07821382d2402a02fc61f0262250c026831300be44ccbd186cb1b06567a02fc21321723f7c042848b301a017c223c3972275084e9da8212862705dc01181292c3e616c8f880b327f606f40dc8313172e4e14025833e8633250c22c861505262444ba19271057a0ae48cd8933002a0a4cba1825907e60b440f081711456159c06f9803155e28f45468aad092e1efc18c8aa32bae2222222c28301c110f6141858b08e50eae02494ba84275e8c7da40e1a7e244ca024c69d276100c6018815712863b1cbd18ef48063187c098815708b21854938829312225d0c15e82b904b224cc8cd812d002a0a4c15e97431222055c4a1817100c1005622c861524e2081c0e184a70b7619b40248543002a10dcaa8876b006101864a1920904b20fcc22c80410ace084cb668107258e108403094530cda3bec00f80e1135d05c614982bd2e8657ec1d598812d560624bd4415782ae00340558ed482af1044006843d02e23b54026800d21c200347aa85c9213e0a249ef8085101e201cc06885b233a0e5c871815730a640620abc7651a06187c0988177053a09c404a8369033a055c26984d52492568a0b8c00d087a05c484e8ed327e6436a0b8c00d087a111400690e50b164dc49f9940f112642840b88169116a3ec480396fb29ea428a222cedb2f463b0a21ec43d001a17245cd8ed4887b0034212829314da3b52096c3f30259105e141807b1016224c9b890e48823003486a44098d3632b2201c07b101222ccb7d90e2857b0af41f482f688033b146ae90ae82cb404474d858b050605949f743ab87e60a4cbd88765070e29acab0412d82ee0ae409643978eca4c021c2c4510996179a034cd831f6e3b246d3807e8073008c039846100764a3c93885d125aa460a006c00d0c2a00e4b498068807300e422a800d052a54ec03891cd0dda0b4453986150b2619bcabb80010822109cb498ced1752080c2b4849714565fc45a942ed96fe13ca01cc0011dc6003430a969300d2))) (q (ReplayFast.packedGroup 6 0x41dc135c397228d09665b1829b1a9642dc6a7824527be0a249da91d72b3e16442c28915101e204426d848510ca213c45782e30442184c1a587fb0621085e29b8420836f5a5400f41b3803e00a400a811d2caa2d8c14d8acb1c410476a65801e81e305a425c9278814705a4807401f9de203c42598547003e00a4051804708b25bec45888ab1dea16d408e934481e3007c051802901e2154c0ab8ef31dea3bec2da888281e300a4051801f00d200540d982170052028c00f861f026201a400a81b301e207849dd8047011a1164006864b1dea4f342da82c3268a108477981c71106081c3c6852b0a661294a2385e7249209645808b170bee2c541b083670ae22c1c56485a9075a03d44788843036d09668d283651d8e3bec13e869f266218f459840f181e2085e1228ec681e30054498804708b203c452f8a61085a15a42da8531268903c600a845904ca16d49a280f1084106ce22c8615057e5b1c33b92031e0e14dc831411d823a10820d6c49f0a3d007e00a80290146007c03441578aaa3ad200fc01f114e3b1a00fc4590c2a0afc00f920302ae19da0b2ceb90f0e3b020abc5c9085a578c078c5371de5028e0148069014639e4078861502ae00ac77a8efb24fe154c14d953d08c9055e22c8ef31dea1e1c2da934481e3582c73c40a380d2151c23288b11cf200ac030830717e200e2034c0151b6d00a6014800d21c100a60a08069002a003401480a3276a03c42aa909f048a4f7c14491d7122a110c407959f0b2200b44278221068a2c343fb882e81e300540a0806900520acc045c289127100a630f8131001a185401480f101160d0c085d5010121022e15f90f7011652dc2a98091100653f2078d4cb014500a62a395011272024413d810a803f007c014931680d300340348ed527be202c0f88015001a38b46028f54811743dc045910281630d8c6024069801a438400a800d1daa01a405880b9063e38747a28ccf200e09648ea40b18146003453f8f54814700347164069801a01a405190a1214654049da809129ea3ec2051c00d0146003418f93710b16224ca0788b502de446c04880b12c163d649938f5a816338c49938e3680d302e409d800d00d238747a290a1199e00e2034c00d00d2028e71785c51ead01a610f831e80c306bc2a394e0807300ac2a396fb29c222cc45a84fb036206cc44881f1081649bc2428249047e533200fc36323b500565238069002a007c01c806127be203c427894322160a248de4069803e3b8a030c00b215100e6208801f948e00540308039016201a40f093bb1286002c03980a327be202c404889311664dc413585dd1b1a40cc89993df1016224c9b8880d23ca211c407885b051202e430f813100761184039804d0c2a1554b6884b900fa57e468a9147091212147ef8d5701161e1c011801f0ce1028e051858b2171028e0f0940f188a0b6c0b085dd201d01a6058803912860054005806927f2414c9ef880b11264dc483b40698162005401c806100d24f7c4058809112622cc9b880a281c3462c04d40a3928641dc4a193bb0c3e04c401d846100e6541494793f7014644ccb7d913a80d302c400a803900c2002c82993bb1286187c098803b001611840399505251e4fdc05190b90b164dc407088971132213c408955300d1028e57884c907ce0dd405140698016360c03482230476460a070d371112e213c2c5800b0506088c0b2823b23063e3a058c039002a250c24a88a71de9028e57884c708a21854aba85d70eae18fc37a83f126a100e600a800d014618948708141001a00540308039014602849ef880d23ca211c407885b0512024405c861f026200ec230855500fa4064b718ce12ed2122424284610c2a49c4144803b00e6013430f8d011f8243ac011808b0f0e4d1400fd453003e02c4070407d8aaa1a7c03e40e182de0a6ca23827104e60d04397861101e1028e01c80910282055c05180148073018430f8131002a00ec0058461001a18549fc928f23fa0ae40ce829b01c206b456593df101222cc10b90e50c0e00e499a901a842f4fe430a821700724ed4b7d8fc4842f4fe4104d6fb21ed06b6230928f033a4fe400590a3200e334498a8fb108ee06b2070c00d002a01849fc861f0262002c5f18ed91d863a74070860708ee3b5cb2d8e8a81c3229c76d4061802a002c006838500c2085c0e79293053608244a1826f0646360c07043238aaa53f4407880b10b6224c9b890b9051209cc138842f06d234545478fde84df0e141378eff114e3b22137c5551d8e306477a42098536002c15c80a11daa4f7c407886510b65e9c14d81cf08c2134410490ea842f018400a8385042e0c8c1ca894307a609bc9ef43d392863bd21cac943001642e2191c58b26e222644498811116a0c8c34e93f3188a23f477e4323801649f4a7e800b2f39085e00a80610282028c0abc00d27be202445995dd21c505060068ed481470034050c00b213d018600a83850282002c04889430142073c949829b20a641dc56580608143050404889430016028483b93711132224c40888b527be0f8482a40a182ae3ada030c8a71d5d005600a80211772085a00ac01500c2085c9e880a3128602840ae8b810ede0c8c2ee80070876120c77181610512409c2c587f08143005410b80a308da177426c864b1dc62e043b78007129226141448955072a) (q (ReplayFast.packedGroup 6 0x1edc5a641f58e0e35c20dbc20d27461f820d9ca9f0f5a2a820cdca9115261e9454b4141971a5b3429b8936823b24dc1628676802b2bec3d28afc801f0ddc2ce400d801a1044007801500e21154a0384c90c2a31ac676829703321dbc32380f306ea03cc19283bd243a0e92079c3a307420d5490e4015801e01c422a9407001a005414b8ba901e6346c08e40ab84fa088a00ac015001a38e4007800d01560c246768141070642aa049c02b24de204c0494141914e0502055c00f05a229cc1d9800d19da080c055960b02830db488a40cd800a516a055c00d001e11547af8f1f07623ce2006c00f044a0032045c16d006100360078455002a00346768ba90116179406680ab1c5e379471b8df90aa656fa055c0cd001e187c0988297011604745d4800d0282066c87a90ef214230642ac80aa833733b4055819b009224ec47e419b90563f1a0a0c0cd001e187c09882970116047422a861500e211742f28ced002a003410183b3239a4e9c04884290a5205047e1901b28ae3d5a0a0c5551535033630f81310116003c14b80cd023b115430a807108ba0ebc26692710581033600784550c2a01c4045845d075e1b5414b861f02620054a9d876b0c5e16ec3388533085a1062045c00f17520a5c6768455002a00340458831019a38bc7188de509664734a9d857f0e8613aa045c00f17520a5c22a800d019a022c87690f50a9a4734061c57f2b9102ae184809081170334007829708aa003404591cd0afe02ac08e8c21018504760068297015611548e68ba90c2a11842f3830917be15ac49582310bc6427c1228b08811703340078ba9002a003421480ab04ca022c12283090ad624ac58440ab852e33b422a8203239a02442bf8c4501550336066800e81e7116430a85b517bd03360388455280e11645d482970c2a4734a9d8bdf0ed616d42dd859a81873d64b7090a2815720ac7e2403980c200e2045d0a1214a087c8514069a17e154c85a4055a486151c57a4051804a05ecb6a404b8aaa5ed200fc02b050601ec407880710165a9442787eb03e20a6c15582a729320a0ca64822100a2030c1a280f32cc9003e00f800f0821007e0078ee30c2a11140348055001e005400f828308b218542da8927268a4f3414d861f058a1724325808b009501a602a84590b6a4d149e6829b0b92003c00a861f0c96011cb63806908420a0c045ce3900f6203c4058865109e07c444990a9048a304c48a924b05ca0b8c016802f06962134110808b062221bc913890f0d421e6c1ea83d923f220846528e3900f6203c4058865109e07c44498059022221341108345215247dc17183d101163f34188818910de083c487852b0d421e6c2b3408b819a102a034c5b508b201cc02386070bba12aa02ac00f00aa3ba403488a71d8901a6007801500aa36d477496552c1639da02ac055002a003cc3c8e3e80ab005402a800f07f2442c9b8889910224f7c200402980f6110ca5d880705b25a8a007c0ab001e01a200fc5c90051003e05581410156007c30f81310c2a116408e85c9279a181c2da9345124e022c00788710842486c5c0829b001a185432581f512f225344b08227045e1bf42d7895111e6091412487112b8a39ca08ec11d0156007c00a81b317020f6c0cd97a32c1639ca0d9c11d0156007c00a965507b6066c9b88893116a2d642c597a30772474a0cdc6151d9a066c13d8ae51e26191c34f854d2529066e8e9857f03363c4c34f980f2aaa22cc45a8483109607c41108059061a033408895d91d25047608e80ab003e00545c0826507b625442ee8ecb1cfa08e4783411d8156007c03985dd1de502ae055801e811718549388451075e174c246819a80ab5954a65831e803f0054045801f1c8d00a6b63831e803f022c00f802908b218540d985c904960154015926f08861ffc13d919d24e60a6c33a85bd1b060054b8b4055803e06cc02a808b216a022c08e80288367007c04581b701163dac014801f011606cc10380b90a1a116400a804704b24f342da829b268a10846c18771093e01ec49c959f101e201c25f90b51a8e2194427885b115609cc1228915278e0b8c110842f005a00bc06682df0a4d096636090c327be0a2448a93c723ae203c49c959f005a213c2a78221068a03345869663105d081eb2a831e8367007c04581b32c1606de01593c7011a0c7c85a41b3811600a408e81b31ed6007c045802916c60a6c56590b4836700a400f808b023a5a548988f6b0a8a007c0458029002a2d8c14d8d8300f6203c4048865116606cc89c84670d3e42d20d9c4590f0e4d142da86c121860b8c1e887650fc90476b2a8f6a8117022c21e801e8117047400f8029002a081c0d98547011506ce22c8e4b0b6a4d1471080851c921e1c728411d823a007c0db801f036600a422c820704de4f342da829b268a0964939918f27d909be7b7802b278e42e2135c245051200ac22142599eda1e1c7a48f75048a1a7c8fb420783660c7c00f41b3803e06cc0dbc5472d2906ce00f8029002a06cc0db96551c92022c2aa8553040e16d470788831ca1081e1358e148117022c71041b7836600a49dd801f08b2187c0989655036e15542a982592ede2d8c14d826f0b6a4d141038787288e41f485f8d6d068209149ef8289276a475cacf85910b0a110c4078fe5090a00b4017885b29ea09c41b5903884df) (ReplayFast.packedGroup 6 0x421422a829528b60224012815d06963eb20d9c16d0695066e22d80470ee6153445881ad2c5622ac14d85a12406565421040df8d122ab2051c54d1559007e0d980a3003e066c0069121215a1a2c06f8ee7255a09c206fc00d224242b4228876f04fe318c5cf91ed096247aa00fc0a30366007c006822506120cdc3b78f0b1d961a2418e8dbb0f360d0c7858689000209bc1188ed907e22d8421180de844b028c112819127be202c449876f06aa102a112c0a3001a0cdc0d990b6814706cc884801f014606cc112878f1de508961128cca814706cc05190252226003489083091dce05a4153939f21590a9e1848ee7001a4484488829b11c1028e0d983091de606cc00680a30d3e09fc9ef880f1012219448488b3227e183c14f8435174107160b48a868147071411281b30f360034307831b05260fcc15380a3065d0c6e8608bb3201d028e3cd87af150e0a0c051856716610a9e15382831646028e14980a321810a9e1418b2300fe0a4c403933d218107160d9800d038908960d9800d0d1207168a985532d2906ce0d981c504431a2c3b9829f0635071611081c5215108860068337038a42a411281c503660884153430f95d212f481142a786122444772829b0c1e12cc1874221803e06cc0e28a73054e002c11287730f36003448882212d7610a45b442a7844a07140d98773003e011c22d8377054e42ac259860f12090dde02387730f36003498e8797157508960e28225001a0cdc854422583661a0c53981c5003e0c241128beb1dca3b147748293122246e415b82bb184a073444793d72719089600f8a73038a06cc11290a904430a4c48891b905360adc15d82211a4a07341418d8927190c5623f829323710896341879b001a089488a8221922212cc14d8314838b06cc00f879b001a1a24110879703a24914b5d8343038a480c324842716ca2d9c3da8b44835b116c02386890a9a1dcc45c88b12c56242445585a12616108421781ac86db22c4c074221844206ca1abd6bb16c50d0e3cb96bb038a1e9a197cabb03a25aec17b41b3868206cc00683090d3e15341ab41b3801a06cc88743238a9a5a5212ac00d217906ce2a6800d03360c24b4a8ed083371e6c006829307e62444b5d82fb0f36066c24e81b2803f0cbc12a801f06123b9a138c31d1c79007e1978255001a448400f90ad159e3d8212ac309065e007c12a877304e21a2c07f831b8c1e0c8c6314271803e0cbc7628f4719060956197801f001a42cc7b38eed05124f7c403919d04e2003414e938b27fa180412a902a84e300349ef8807233a203c42d828922320d0c2598d151fae0a7413893fd012a0da418d902a865f0c241974361801a3dca197c32f1de6007c197800d227e0d841b2cf0927bd0d867a68c831d950cbe00f800d0a9a0d841b2832e86d72dbc0e88b4686cb1a24315432f803e3b1c006801f06c21a242a6832e86c7082c45943618a9a42f434f8357a61a3be21aac445090626f21a6c3572a51007e101801e869712cc46943459d1201ea1a0c00d221d007e006801f066f1e6c3b7969303220a4c1f995610e764f2c5604323ac921992110c689191d007e00f879b30de0882132d19d2d3221d200fc265001a007c6da8ee51cee3bb41918ee6803f0034132801f1c86320c6e7401f84ca0a4c05c83371a56007c7b04337801a0a4c05c833706821cac7af4341801a0a4c05c8337184a260219bcd3d003e3d9a191c4b30557183ca52938e84cb09942e4800d06460c7c6db82ab308609ec45988b1116a0cdc42b8c25232639ea155c6890f360034ba2857f0c82491477986890f36153415543379cfa00ac5fa834c865f53ac23443258c1e5f12191cd63063e3a0c6e08c0f1e0600e478542ab8ee6159c5b742658f360886110826507e60034922834084cb0fcc1498221001a0d12110c309044108961978337069642ba110c361001a088411281d106aa09ba110c85f001a0d84192835504f60c8c110856704c908861aa82c904420d0c07f8b3d0f760aaa192d22d0c820e1c373871920be0c941ce83e507490d86006829307e619041c387910e2e2b021aac32f066e449c7b18ee9159e42ba1a5c68b224d005600a87bd0f562bfa1a2d221248228521a1d1190a9244821a0ca2b0ace2e3a19dc68921790b0652e833b27220b0219dca9105ae29f219bc6830d3642ca197c69f00921a2486843238f2e1e4419286b10e310c462198440859b31c416642db80ee0b6a183c6f7060d081e3dc8206860b1c1c18242d9865e0b62186c5db245509063698240860f065c70042e587fe4c8a16cc3391b250b0e19d82c2858b100c86a42c3866e0b1428342c185b229e20d9c1b315150ace4e4811c85572cdc3d08b38801f003c15582b3311241a215cc0cf30da3ce2113cb6b044e2db2112c22505721ee43df8abc85732a4c3d88a94801f003c2619070856715442a4906685571564495854d20fd0a9e15385490aa642b2125c24b14b10a9e860854d2155092e1258a6505a629f20fcc54b0a9e07e2137cab715761e7455c426596de2db43d18b4684b32a3455687ad1561092e16e82d514b508c654886511571089e3ce8b6e8337066c11387bf0f5a2afa113cab70f522aea112cab9156e1ed4548422384fe0eaa110c5530a9a3bf41d5914e841b4cc41068b710f7e2d2a106c7b90f6e1ec45a442078f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x92c0c296c929ed07760ee928d06660832197c299149d08ae5e08eb2843f0714058820b043d086614e976d0431087e1aa80dd045658dc15c834a841b0f2c160420b84165f0c71c420b8162037410592ad1dc502c6106913501ba08340e2836b0162087c19796fa843f03741068f71016207141b58547041a0cdc10f894305df41e48a482ef17410dde34e8a9e816307141b5820d06ee03747b880b11c990dde0e2836b041a0cdc10f83438082250c21192a7092e0324bd98aa6843f087c8a140138686004a1b5d10d041b5e0c1064367954e051c96e43578d2e07f2106c20d220d0d5606e8f5c841b03747ae81c5096608321a5d705053a205404a42278b1e089a1a1c7e907861f7a19bc00121cd0cbe458919d20f23934b7b8f708643153c83c431b848a091c732431980023b52187c54f1d690bceaf1954f24050b1e5ed874306190b0e30197c48567151c72342a78aca06441fb82512ab259f410a427185861b3422c92b50f0216dc15987e484b30f241cf40ed93de45e407642518aca1d9c163422b97823b8a112c2251dc9089e304976d10ed04de2b2819107ee1d9cbf982150fd20d9c09b422597823d7a110d7cd1c71083630482810419086640d8094841b0a7499c420b97823d72103c00110c63b620fec58f2fdd07ee241955883cb47d411d82a5051a19842bf85f90b42048c9f5890283a3037473e41c5838a42da0e6c17b016632fa0e2d13d2f0644220d9c6970516163c128417d854a048a0a9c021084607f2090c28b00d9043e00090e280670a343408603054a19848fa91c913ee4624a3f96750cc608ac2e7803307760c8207dc28d26824b6206fd7bd053a4aa2022c0450399028e16c81cc802b00348a2400f8f36003400f80a3002a014406f912120d242b434583d9021e41a4007856b22262d1c67682971fa205b457c818107262ba4320857f0061037e3cd801f00a209640d94051802a028c00f800d00a244848348ee7215a1a2c1ec829f04fe082c950405180a206cc00f80fa80a30034051801502a601440d9876f165e22cc4048857112208946318eca80a315648668f0b20921a7c0b08a86802b028c884800d014600548c0857f227e1a24ba240158146007c3cd800d001e15ac09084552aee0a54802815301be444c71e817d00a23f440b6848b022e06043cd8af9002a2bcc3758ac682fb55dc71e8ae9204a05f45c88fd082fb058c27694492751037e5c8957701be454c730882b1fe1048600f879b0ad6003c051812102a606cc8898ee702de0a4c0e2817d1fa107160b794fd23ce0bb20bec29302fa0a0c56f41b38146007c3cd800f0ad6003406f913e82a7007c05190748243003400f80a302421e6c2b5800f0526054c89091131dce2ba40b781c503a207940d9833683cb1e6c00681d105262cc457c8393071619041138b43176e086458c41c582de00348908293038a08340f287b911ad07961498283164107160b781b3168e1e8c46b41b38f3e193c94b4153a27e1a240a98efd1d4a058c25c84652e8a22cc2bf88d11649054e175816f1afd04863cd800f1d724234834907f1ffa1a240e2410f8f360962051c10f003e028c07dc0fb0ee9028e051827102420d0430787730aa206cc11090088243043c13880a3003e1e6c006855102421dcc2b68152836712f40d0936482a711443cd8293200a1dbcaa89181041a14045ba86f30f62081c32c8b72824346042bf82930ede55440068d3f060e3f5c2b6876f08a200343ba85012056120ca1a8837081d043e00f879b0ad609c42a880a3001a0a9c0878773024211546768297200a2dbc34590ab03663eca090c0a304e2007c3cd856b054e003408787730aa204841b583d921560c8c76241218f3615ac08787730aa21a2c8558ec502de048413d807f184a201a090cec5096605bc00683191f664bcc46d851f0a46127c0ce81a1201205f44d9851c821f15440069119216612cc1ec81211dda05bc9b98d1529fa1d0c7eb880d108e497c08781fb20560674088817d01664c6c0f2815306f25542090c4b3001a34fc22a8ced052e3f5c0b693770062233c2bf91990c82190ca1a876b20560604090837d15cd0a9e00f879b0ad609c42a880a3001a0a4c153820d0ee644641798eed19da0c6a179c4b30ee615440b78af929fa345446b880d1fae1e8c423817d03ee0684815420d8f360dac5b783d1248a5aec10692c905e50a9e14982710aa2028c153845519da0c6c3b9960f02ba0604187832f1f9e0f1c811432f91a649a47c988db16810c6e006911928ee3f5a153c01f0f3615ac13880a3001a0a9c18d832f01aa3b8c2a8879b001a0c8c86b835705260cde1418b32865f1544307832f1dca39dc25981a726c90cbe6418f5f06473094393431b801a0a4c2a891191dda12cc0b794fd1a2a235c4068fd70e861ee4423955103ee06740d0931b20550a9e2a887730f3e446477684b326e509c600f80a320c909be9dd8d12844b114403d807904f6057432095512d5d028e00f82250d3e028a118d191075d089600f822501471e6c2b680a2844b0894191801f0f3608c412cc56d08a24002118c00d0d123be2112c01f0f3615ac051801f0f3615ac191800d0d1208948638ed120ba115414b8ced14de3efc4158e2a844b1a242a68225052615343cd8c450afe19049228ef92c1e0e4c12c42259d7e) (ReplayFast.packedGroup 6 0x5cfc0d841b98ec615940c596832d5a53b20d8cef51cf23be4750869d054a5ad42334019817e3bcc05d80bf025a003400c414d83ba3c4a00ccef51cf23bc477c869d054a2374750955500320e22096cee3017f02ec0a680bf036204b485f861f02620bbc85b861f0262336485a8d79045e3ed2096c14d017602fc0d8812d0002187c0988243042643aa096c0010c3e04c40dc80010c3e04c4121812d21d5090e01d842327765f820dcc03b1aa2438c21197e0825b000400681b9025a08f634693ff04335d140e0c27b0afe57ea0dccc9d0846438414482c4836306c40dc82a7217d06e605d800d036207040a641b1817e053405d800d036242fc07690b70d96102c44988b5217242d485e854718dd06c600681b901da06c412b41b99456159c8b78aac836304b434681b116c60a6c61f8acb226506c6000842506ee439205fc0bb029a02fc0d88213217d06c60a680bf05c602ec00681b9017602e42e48001001a0c5c7ba914d1ada0a94346828927be4c34994880f100e090c11e886512124674173947f075a144428b81b104310c5e30f813105df15940c885c685c7053405f80bb001a07060e08213183a451a109c56503d102fe05d80bf001a42f46418f48837b42d454381bd042502fe05d800d017e06e212bd131276a3f720dccf6d159e44fa0b9c68d261902fe0a680bb001a02fc0b98129004600040dc868d187e3dac8709329047601aa0ded79f23e106e60948023000235a47b990e9226e01ac9ef8257100e614c81b8bc930b606f40dc83e2817f053405d800d017d05ce096868d064a2b3c7b5412d9fc635e489b40bf83821a3461f812c803304a401180bf009a05cc8f880b330b662049fd969f270a006413bc68d038100665548a43156e006455941c1af4645120a6d0a9029a070405d91110aca1d8c2ed8d1b04ed07060a682e3017607048918d291a5a444c11793b51fa108be0948c9d25b617c496a822e8383070405d422f8076026c3b2831083830034883910f09662e7a0a6d10905c6070405d8341029a0a9c81684bd173d053666084cb02f2116c5e3814c838302ec171834105de0c5a076c03b00e6008c0948c9d25b6174421293bb08b62d8c498852f045e07041f19257240a58a407480ed0d6645ec2104317a20e40848858169193d0bbe0dd8bc91262125c212910722163f34343848b16ad0b8e05d90a904e33d740068251959e443a10cc87b10ea199c47985ac83bb5e8c77741c5a5ea54c203fc07f23e60b8a0a6d0df001a44bc89486871801051e71490b119de33cc01c83a8817702ec05890ba8177071405880bb01d607748549053019e053406e90b51e92069c0a394e11c41051e0679613043209444a1900b217a12f40a34251a022577425e966884330084067967304f642e44a190bd00ce01b20eec1c5016233a485441079e9e464c86840eb838a02c485f80bb2152053467490a901ba01c453996132f0a1194b7584670a8a42f407590b908a60fdc3b3825109ce4b9cb9f87e5098e041c138414d849642a209bd0b90d1e4d0a05dc0b11d8e02ec0e282190162033c0a68464819f153c82940bb81623b1c0ee80bb016229cc85f82ef01ba0944aac86e90ece0fdc2b287e50b9a064406782a7026e0844bf9837106e650f438a84912a564e0ca0f9575145d0bbe05d8219038a02c485a80dd0a8e38847a489391d3230820eec2190162092a05dc1c5043202c485f8ec703ba092c153894301750776125961305de4cac0ee42efac2612cc2a38147058342e44a190bc8573062410a42b188660ac2135d0531c42045c7da42598e0a107a125c001213d086605890a883bf18d403d41dda186250c8634107aab21ba422984e709920fdc3b38565031e1e241ba839f2b620d6c107871d03be56dc19c924c81b31594aac82512de659f438a80d8819f06442b2876707ee0844bf987e5079e077a05dc1910aca1d9c1fb8251242a1f9418b82588163086435482190176041c05881c5049609ac0ee920b019e0ae419094e08573385c70295bb1be1092e10c914b020e07140588219017609ac15c868d0aca063c1258001058239348e0840b09065434685824526b6024c0d7829b24fe4132160d6e11c650ae6b6e8e4c84d7086405d8e4d04d63bda125c31b2dbe5e8c73240bb8432037405d8f7083f71a740fd95548177092c0e280b1020e086405d82b912860c8417742b9820e086419b4261af4645b2125c107038a086405880bb2ef25e8c19084691162467484881a7081102ee8a5822b01761a3419b8943229102ee95683370846250c77b914901764f7c98682a50866203c4039647121246742d0947f0a2e199a05dc565255a3bdc8a4828927be0a94407880710ca4674173947f27fa0f440ce903525ce02eca87422baf46450a10fc0dd1ba10866bc18106841b51447b9420b80025e8cc068efb265645320eec0dd03b9041e88683550416037410f80b1038a041c8388e452dee2054404883925b23bbc9058fd9286a077481641078416087c05881c501ba041c0ee81d7057229543b38a570c4e08620eec45328f2060c004808929ee2dec96081dd067209841bc96c90581041e06e828b020e075c15c8a550ece295c311820d045632bca9b802b1b6908ae74f83451bf5083670683451d65041e14580dd0456069c19792c103ba0ce408382610532)) (q (ReplayFast.packedGroup 6 0xf60198019003e367c00c803d0d1600cc00f93f9001a016c22a8ad9059203fc24b97f11675016e0198019003e4fe401e8ee3159e3d7201ec3410067016c85d805b007a00cc95680190f3601a405ac69303e5016e02d803d00664ab419b83430455016e01e801900664ab4544805b1ed61a7c2a981f280b71a7c5344033806642ec0198ec71512077401e4033806600f477b801900b62a247b8800121ce250c567914880b71e6c1119142806700cc5448e791d6200f2019ca89007a006434f930900b604dc2118943051a01ec4078541041a0a3431b80b50a8a0644019405ba5862a240e1403da152443400c8695007a4ab402d84972fe22a9a02dca8900321a5401e92ad0042061c041827b00b61d1c5348f5e80b71a549a1403da21a00f45448f5c807b3b8c00c803d0e8e1d0c8838019051a1a5403d880f10ca216c14e827505ce0da41e882992b9d00f600c869501bd00ce2c781de803300649fc803d1eea00640748033007a042495690bf04a2115c020802100e24fe40dc800d08aa2f2c164808704f603ec21193f52cba591cac680bd28a6016a0dcd2ad092e094489c818d22961a5c0fe8a4d154e250c27084e506cd04261288041241a4a9c22a8423217e3ac4130403d8066008436b803c81f7125c07d829d14fa1a340ff40fb8362122c13b8aa6807b00642b18033004206e407d826d0082115c211965d083a07d401e40fb81f600649fc80330ac6042411292ad01d2034c0008f56837303ec01992ad003208949fc81b903f6082c0698f7b293a3de2069cf2f01a63c820fdc56302ea06fcae541b981f600cc9568019044a158c07493f9021210947a484971ed607ec34e92df16ad03ee00c85630066008407d826d0082115c0fa8243037100f6117803c837306e407d820b80664ab400c82250d96125c0748aa7059a192c160868f217506e6074801900664ab411281b90d3a18a20dcc497154e0d5c06440fb81d200cc9568019044a158c084820b01f61b2c2b194a9113a351485a81b92176402c7da86031785082e1058697066d082e000846711662244870939d1f8107ee79980d31e4906e67df8735202903ee85090071f62034e1fb80d28067006401980fb1df600349fc8f75217e2b3c8a640fb837203a4019861f0262003400c824b01f63b1c69190bd21721a14a9888b3112207ec365840a83f753d423388b3101242d40f2d553201506e600c80e9006600340f281b91df21a34af088b311225554241857d06f506e6a7a8ef92bc222cc44881b91d421b4477841e5803200cc074861f0262079407d8457001a07ea07dc04108ae07d42b180fa83f74fe40fd823d1ee507ee2b181fb0d1a0a94af093ff2e8a5ffc459827b0afe067440495110c8201e429f87cf2e6907ee0f182192975079607480011daa03a401980bf801a0d2405f4033806642ec01980e900323b1c9fc81dd9e92077458e90bc83bb092c3258256806703a400c803303ba1be48a583370ac6010422b81f5226a13140fd95c32286108c9fa841d094e12940f241dd81d2082c00c80e903ba4fe473c831917da584c77a894303663be20eec0e9003200cc0ee41e58b7216cc0f241dd851a4fe4961807b101e15040ee84c5026e115cae18bc108ae01042b193f9184e3dbc21193f5128610742538f730b720b1a0f2d257061a4b9cb3341dd844e053421189431ed602d60f29136806702d40198b511ded00ce074820b016a03a434b80331b5a3a3a019c3f70032158c07493f9026e115c146807b101e201c4328909233a077421193f51286591c25384a50b7216cc10782fd170e309c0198d64841f5fdc38441dda586070e5e08f6e826f00045e08f54816b00640ee90bf0ac6335409480e903120fdcbfb820f0386072400080b5026e431485387672ab20ac461792cf09060b34aaa4137a60a3b1a05ad0bb09b204a42b1818907ee083c0e481c32fee33541258457016a30bc3f487431b4604da12bd6130581094600090ea83bb03a400c81dd2296082c0eec56303b9082e026820a844f4b0c89940e981d242a2112c5630252061cab340e981d20c2c00c822527f23da4896829d2f21089600c856301d24ab40c683f702ee089488392ad092e5fb452582272052059c7ea4227844e059c81042279f2612e411342438846597401e9647045f1e2c1f685e90fcd04260ba8a8309a206fc084926281d303a485440fb88464fd4117964681d303ec77140b588ae008c094820f038630bcb4f80e90dd202d207dc01901f64fe4138422f894e12942d985b924ae0cd418040138b2a004a07dd0a901f63b8a0eec3f7044903ee888801927f23d7407d825082ef06fc0bb82108213042429d40fb803203ec9fc83f7259e1d9c0ee40fb803208bc4a183f7259e1d0c886910b0d22161c07d422fa64e4fe41178f6521ba40a40b4939a845f2f049fc8f5c844b04a415c41dda22e0894855411da56a047200cc0bb061600620d8cfe31f2a183c14f87f8829b0004870412d897212cc80e40ed80023b7a05fc00121d1006605f8ec7003202fc05d812d01da187c098819117e64bdc77d40ed817e3bcc05f80bb025a00347788ef90d1a0c9200cc0bf1d8e04b405f80bb001a006407682a71df503b67798efb1dea3bc4076869d2c4e56147474019817e04b405d800d029a00640d897a31e0d06c63b184510aca) (q (ReplayFast.packedGroup 6 0x3f820e6c02b001a009415a82c705fa3394a6a8c85039a411a17ec0250056422c03096fb1ffa073645981cd11690b1e116800d0212339483c42b5804a58e2121c24300350ac609c842d15390aae05e801b1ed60034121913484cb0a440c99610845b540c0ce896d2626044440a978d0855037e2c791df1d0e223c449919d116a60b2062c893112222d4c029302817b031400d80bd01be3dca0d8c465045a22ca06fc0df0362098e79d95871e4106c667681b0845b234425c9225297106c605b8f7081bf19ec06f940502ea3c8436c8f2e81bf19ec06f92df2aa9037e33f8f70817b031400d802b04c6099405e80df211a0184b7d8ffd116622d444881f1273a0ac47d640df8056561c67294d5190a412445988b5235e3fc205ec22d017a037c7d1802b091655540d8907481bf4a7c06f8ffc845b08b401582ab19ca53546429047116622d444881f10562561c7f742b1804a51a2155c22d197232f401c908a84cb006c062826300ee099483d95871fc5099600d80c504c6099403b82ab253e41ec67290368557425cac38ce529ae3fdc61d904c851b41e4ac38fe084cb08b48ef8893116a535483d426380ee090c8a4829504d249ac9ce8fe28487477c148926a845b19fcb7597612aaa5d1445984df020a3a64bdb40c59ed644dc03bc02b0861006e539801b018a4c14c3d822d00ee0034a809078845b4c141464209ac263aea09dc68f0b0e1554c26403d88c20afc023803d24050316062801b1de2003477b82ad1d69031600d80c51de2003477b8ce91de5042ebc38ef6818b3bc400d800d1dee031409d9327056a06d46d640c58e623a8200dc0c5056229cc132824305fa042c00d820904c608b4155816f2996424a155c079281e202445996fb0b16458a131c001012211c4880422d8d7e032c4058809112622cca6a93712125082600d8001045a43a200dc10b2a02082400d831704c60aac4594263aa62098a155c8910555006ea8080910d7e006a104c10b045a0c3c10488b31012224403c82ab858e102a104c0012a620822116c2ab021708b418d810b045a0c6c1908051064a53f4846909b05523082192c80911665bec89f4321845a0c6c35f80cb1016224c206857f20f65a6c81b85550972235c3a18a368637000418a90e8845b0c5c141822c862f01e49328807101222cc1cd84648037006c7fe430f95020c3614d860f11510bf6121950120f200048739601188e0bf445988092aa640d217ed6fb2279090e89a9137029a090c17e805100aa11944598891081a15fcbd8913885fb183c17e81cf24060c2e14d88a885fb41cc1c697b1050649dc49c42438002090c879831529964562171d601062a09da132c0c505623bc477b826505c63be2177cc1d1de90b8e75a85552b0e535474788b311622344448840d0afe0b8c6128ef285c73ad414996330c823a843a184b902c613ba132c0c505623bdc0008a7304ca0982166cc251e0d09862168ed52c020982132c00114e60c5476a40c5818a09942e28f7284cb3be4062c0c5063e54c434288b32aaa202403c8265058f13849ec4265863e0d447b540c59de2031473c80bd1d6906c625996fb04ca22c2062ce790362183c448840b17da2fc401c8ef300560b1c0628464858f22cc27d94b905690b160ce811112d90ae66238eb4856b3a3ca7a8ea08567000405b8ede85634c142744027950a10b42cc80272bc50aaeb00827684e309c48c0429fa3fe106a14cc2b31ca50a36006913481b700ac7798c851d69009e228845b008e01cc26284a5075e185c33492030a5a08f422780db028a009c2264277885a0982138c45b008e01cc2ec84a504db5f3caf1426188fe1b14af18329064e4f4a12cc3f3052606448c0876f23720e94183921c84af06441f9856129dd09462b283ff008e580423f931d0e2a1cfa124c56525ee0ffcbfb42438c1e0a0c03d880f10b6104c139423d898a129429685d70ed21402117c55f07d60c02115c2490569089e3838258844b32448a4410182023c52111c2230d0a17ea111c00f1e25086678186851dfd085e1e489b30eca0e82057c509015e07d4977420f861e3bca106c3212279066e59786890335082e10596fb03fa432a103c811040d082eb1390b6840f01e476341ffaeee42ea0fec693017506ee8ce81ba83f7000471641df801a39320eec00d1c9d06ee0d381bb2641070e2aa8e0e837f05bc70741bd8a8e39220ddc65d012906e6498845b008e01cc0708339021a10842e0857b080906c640a938e81f7595400080fa80ef018ca5b96550362000403b828300f6202445990e52df6081a0d8c001253a06eca5b9655001a43e480f81192aa504de0068ef68213003481a40fb801a439a074c00d1ee1037e25c82aa817b49b49c7408788ba06fc268928502ea0fcc148808905f60af421b97ba810b045caf7405b973a5304637403d8b6a085c3394031814e12e40b18031264a363c0f59212806712e40b495892aa500660198019003e367c0198a47007a3b1c02d8033003200f4006833b007a00643cd805b00d242d4b1681bd1f69016e854803d8066006400f8d9f003200f4019801f27f2003402d802108aa2f2c56c808704f61a7c24b80851ee63dac16481b109160a7c59d408585922b3202dc03d0066003400c801f00b602141a68ef0810b4fe456780851ed5016e77c8085226d) (ReplayFast.packedGroup 6 0x3360068051019a305412c40cd88a21d8c2b283ff04920b942ed92e70fca062c38a9389087e0c4428085ef09320be436182bb0f31016601e800d00b2033405a827701ae424c84d869930c25d1206bc00d007a016406680b504ee15b421695e320fa1144c21893111660f9cbad40cd80a202d483e847f2372096c13d959f00f624e4241880b0a8a224c9eb845b277611440398c870c724b841d785b309ea45cc2fb40b58ec607a42a292f908c9016601e80591d6a003413b40999d7e307475d4059807a0034028805904a23ad202cc3151d8100f601e80591a46009c000979500eb119449c8063916609ec41240598002009c76a403d898a11440068027012248f47c685611502099c9308501057615f41654027801a4eec1388026805b011400d8a73005a00f4000805900c643e441f8edc80c7000498281091db10166539801b008a00b401e80591dee20fc89e4059acaa120498281091e1500f601e8337007a0244031930500b2026477a91e9111e1824071406380c64c1415940599df23b542c48ef4809f06b4c21403d807a013c02c80751d7900f6027803d00ea116c660965516c60a6c8a4913d0a4240d201ecebd2caa094478a8101007901d610691a31271013e982804f04120166b2a8276809f4c1415c8047009e5bac30188b100b23ae4a258ffc80b319fc01e404fa62e3afc3048eab1e160944a258075024900f65b1829b2caa094477d8ef3035a603a016c0b500020114027803d005a3f2476e93b9237e045c02c403d809e02d401e8ef703c2025c7f093b9237e01660b58283101e202ca07884f03e2209c9d9821d00b1013e05a8001008a013c873802d80020234982848117c22f74016404f8036011401e8ef7009e59548a4404f832e192c141807b297656043b38224807b011405a808d260a120401e8c0f181600b614291df005a1d3c44b888f022a046c027823f10b61aba01ec03d2f0d02d602280b5019a41e205ac001296e580405a90e6819b024498280b5007a2a148c28eba816b4c141599601016e3afa022c01b2a920112059c1990a050116c3d80451cf101d6349836c808b011406d8075001a01dc77c4075821601140ed831900363bdc77c807517e22fb40da835280eb16d42b2976500ea0674989935b102a08ec77988912912102c20684bd090615fc750950f0bee05e492d87cb0a0901d60158ef30c1254dc75084cb02f203640aa4045b0f639e4022807700e9028e0068ef880eb04dc77c4045a60a011473c402d8b1e477c14297912b9a225c8e98229005a216c11540458036011403a93052f021a4c05193050a1a037c7608165023d028e06f8ebe80eb011403a9305028501d600d858f23be3a1c4478111233a4c4c1f9819d032258c2022d3052dd622c48ce938f1cf1006e05a80a301f6028c000801b016a29cc02280b3019a01d4048958729aa22c406b945b004a03a46128fc481af000406b910480eb02cc0228075052a1154044815d28b600945b182b70302011c22d852f12620764086841b084215a402a849707be2a8c0d88d8480eb02cc02280750256071a03ac04500e904ae163958729aa13fc7f7407596c60adc22d8047277601c401280d300ea0bfa066ca73003602d405180b3008a1e3c0668171000204b488290fb08aa0a54134940502ba04aa0b8c20301ad04ae000854718424e1c2bf81b11f21035e000815921f10336539801b016a028c23f8045052246e413b40b3808a000405980cd21e202448768455052a516c2a78c452bba022400280250afe22ec0ae8fc31092045c9c691fa819b2d8c15b845b008e14bc49880b3008a0a4489a84552c1e06040ec81b9021a106c210856900aa17ac1ef8a7081670004059820321e102ce23f82910406457460e91b922ad01160598045019a0244ac380010cf606a407480d71f2103365b182b7008e4eec4e180b3008a0a4433d83ef0256033454293952a9a1b1c0b881c79fee20ac84b412ba776011c4e180b3008a0fbc33d829116c60adc0668a85272a5534363812b02e311549f3412b983a0ad2066c45f008e14bc9dd82672df90116b0094f1008a109c24b80051532516c06440b384ce117c000846b016643c4879829528b6001429789c3183a0fbcb7e90ee8167000423580471386117c29780b304ce0a4433d83ef019a42147f696fd022e456459385a4819b0004235804713860fbc1488b63056e0a6c22f852f04ce01c489a84552dfa2a1430785a1272a15ecbd883af22b63562059d60129e2033487840a3803602d453980a32caa138c30f864480eb011c012817b01660d640b880748213163c62240d3808e116c49880e1021a0fd42f640a38146006c05a80d30cf602dc8d980e980020244ac38fca81a702dc89b40a394e6006c05a80d301461e3c67480e9016e4122074c381227d028e000846b052258e40c68089000a10cc98e80a323720d3cbc040d3a9e20014b1c4045a9e2001454082bb038e117c9068187086e04ac62e8044817b10b424b8b54816b02f408480e914e6006c05e82ab0212090c05a800d2baa0ac205ac1cd04c6021c06985530169034e0698f748487099400d41cd99d23db2084c2ab017a003400d8243039a042414642c79f561c8484542b5a122561c7f94109801a0424b059142821329cc084800d227a356c6af80388213021c00681090db2)))) (q (q (ReplayFast.packedGroup 6 0xb402d96012caa09dc18a82512c0202045b1829b2caa013c9828daf00a63702027ce6b009e39b2016c01b000e00b4b2a805a805b006c003802d00c202ecb00808100c25bec61088b30b1e20240548dbe805b006c0038a7305c600b472740bbb0f637f46e083811b7d00b660e802c816b36cc9828e328097561c0258dc51bda06ec45840b38966536c9904085a60a385a025c04b08c901160228e592a023862040cdbb260a397a03bc60329225eba03ac457053d01866dc93051cad016ec3d8db6808b071418f402d863e36da00dce21000f006c003802d01b242ea016c01b008a42fc003805b005a0374030920b00ea1a4c1358c031e9101d61d4905b1f7a1564042406180b6006c02290bf000e0184349978080c33b3c1d4905b30461564232405b805a131400d800701ba29cc2b0805b08ba4a0c030807108a6063c6218945075e120c3b692b5081611e444792fd233a06749898f4880c3001c00d8045217e42ec34986c91d8d016e00d800700e9011600d800700b600b400d800701ba01dc022920b08a601c453984c50abe0184040845d111a101c3c384f72506043423c90450c36546c3f1820507824b5a040c0610906102c44988b511322014016801b000e037403b8045241609aca08808080c300b4262804508a6157c05940458036001c3cd80bb0036001c02284831d8e5ac485d4045805a011400d800701ba01dc203888d021a1e1c2af8b350ece07541e087e4808b01dc00d800701ba011403084830816499444988b508ca02040f7905d016e416a030c02d0abe570400d8007008a057403040778f36006c003802d00ee02ec229849a80ef1e6c00d80070176001c00d80dd005a29cc03b8483016a101c23c84c50aca11749418787111a1b8c061875f0239030e23c93270f0e117496787df07fa1ba495a8140816b102c44988b501ba0114932815d018a02061d496eb1ea501deaac802c80d3117425285b525d9018603c8809116607fc23340459da202dc76740078036001c034801b005a01140308007016a02040228061003600b405a876308a25d7c030800703ae00b4022801b241609ac09990b700ee57bc51a8f2b03423cda05ac763001a29cc0c785650a0a120c205889710b6171c09e827b020e582c39940618036001c0308069801e42fa030c01b005a001c02280610002427c03480818906102c44988b508ca01de06790b680d31d8c03b818300d101de3b189bd0a0a4e842a280c280d301c422880770afe103444988b508ca151428080692aa101de038864100d3020406940618612011600d8007005a0114034405988a2132c0bf82311a11011605a8ec6800f00b4174801b04aa0164016801b008a031c003807701be39cc78e8d2302d60182063c0011d8602440668f44800f1314228845700ee001c1d780c701bf3b1c066cd2330462cbc85f40c7898a11445398c23028a031a03bceaf0e563cda022c01b00b20004016804500ee3b0c0488fb11a4605ac9878559217d01de00d802d00b20114262845108be01cc1d78617001a29cc9dd8931008e221cabf8421029e09ac29b823d1482291424186532aa90116006800114e65d3c0228ec30122401c691816100c30bac85f4045898a114422f8073075e185c9dd8931008e221c0a28039847a1082016c02d008a006c03090b501ba01dc0fc8465116622c4448919d273a00e40718fb9019a5bdc7cf40399122103406e80391e6e037c79540e3804a05ec1fd8083086e039203bc07701ba414c071822d1e91038ea6a88b31122103480580df91a2155425c8ce502c652e430283a880c3006c85a802d0036018403bd0532b0e3ed2030cced008900b6016801b216900b6016801b00ee018406cc1fd2f0101860a390ca807301848078c7918f600e2030c02b00c2338c67390cb03fa337203bc02d003601da066cf4d0e423c7203bc00d216e056485e402d808a006c02c824b00ea03747a490bb2c2642e42da802d0d96102caaa888f0d26467485f9313033a2462016c02b19ae334ca7a900b005a42fc34981ab06b900b60c3856307ee00b203ad0bd016e42ea02cc001003601647a4800d00ee42f202cd601213d011600d80451d8e42d4a809052808b006c85a80590036011410588b31122019c206404580360164022806980a242fa02cc01b1d8e006c0228069216a4ed423288b31f6a2024a7a81e4808b016400d80451d8e42d485b85471842070449c404580363b1c02c80450002003400d80752142431c1868b6280eb011402c801b276a092c5b1829b001a42f47da94f51aee402a022c059003601147a48ec7017242d485b8cd70071016600d805900b71e6c05d405980360374022c56307ee3d24016815d03121b2c2058207113100b610882c50429006e00d9549005900f62f582fa805b011400d8a73005a00f402c800100b601d418980d680eb000405a8ed480b7016401e800d01b202d406f805b0c5a01d202dc05b019a2cba02dc05b11665774a98916481bf4eec02881e108a215b406f88b310125d6c03d8449091a4f1206fd5dd2281036601e805903c2083c06bc465019b22cc02dc89130d1016601e800d00b2024402d80010426033487482130002035c23380632975035e3428689220503360288d1704b1016e006805901da003401e8059012203341538efb1de6153477a805b04c1) (q (ReplayFast.packedGroup 6 0xc60038093004200c48018045012e024415680070042400c0a640318272163c00380930042011404b80a90522020c058813b0326001c7ef84b7091600c481940b1800e00840418193092e2cfc1428b2c8153584c8994097800e1754049c093008a00b43674093808a025c003825d0002024c1eb84971532108c76a4097800e01145e68139153a1094020845703ea00441eb83a68127001c0c48011172e5c22008c2d117de008c0084045810a001c022831912862f34ba2868f1de901160428044806b584c00380930b421bf4b238423196a00d2049c17d2e72240a042d2b7000d017633f82a502fa242c4848867103a22e4173947f03da565a022c0451df2037473c8ec717da06ca022c007076e3be4003804500ba0bbc159804108ae108c9fa81f52c8e129425385b90b661d6c117858f1d6a3bec2ac85be808b001c00c80450082115c0fa82d117de158404284232c8e16e40a883e9039206441084085800e4ab4bc34081800e0064496905480230fcc5e9818902520724b5c801101f90116000804480ff1d8c2b2850080970b241194045800e4ab476a403f830a03ca017d789174100b60ab8ef08053112c79d40279de2151c7794017848e005a00dc68d2549005e13e883a800f001c014869714d2005a003c007002e00040138029003600b4046987b067a36ca013c029003600b419e8026805b001c7238029005a001c0e186ce805b005c0168eb1005300a400381de8053001c0228e4e802f005c003802f007e001c00d802d0052012c6e880698522118498b929d000a010c0418181013e0762025c03f005200b400d8007008a005c7308e191cd619ecaa48df301ee1824ba8403f803600a4aa48007003600a4000802d007e373471781a90e3619ec6fc95bf1bc900fe003801b008a00a4000803f2caa001c6e8403f9c6a376c02381a92c5e19ecaa48e07033a37cc95580f6805300040038027002e02d2003c045002e001c01f8069009600a4905802b2cd61a5c04b829d2b8900a601480db00524704206802b0a1a3bdc34b953f2e525904601846705420a8c16b88b9116223348ce9313033a3be4446869701ea09345f882411d6a3bec43d81eb0f921f1c4a087450efd012e01f8017000e01a403f808100965b72040c02b2cd647042058697019208b483c913519ca40d203fc007002e00fc758807e80d3001c01f802b002e01a4025966a80ff3bdc014c02b00fe00a2034c03f000e3ac400b800121ce001c01f8239002e450c00b8045000e00fc8a496dd0b6a1be48e0840d0afe1a7c8a587870ac6246461a860b033a01a49ad87131149013e2aa854f1eed00fe0039783007d012e168869f016100fe00b803f000d011605b8017008a393201fc2d10d5100d615296130d1a0004af0832d2ec2605445c803512125d14aaa89f70b1a1604b0e846f266500be168821e802f005c01781fa802f0214040803f002d00f63b79181174a5f4200bc02f1c8e020400b8ced005e1a3423388b311224e746f44017805e005c027802d0ad20204676801b0126119445d8849007a012c723403d8522116c02389310a5e583c54d819d02ba060421681f703b20f44086803d22e9005e017802d015211944598891005a0204038845508ae005c00d82910c3e04c4006840d0afe5ec42b784570c82190ca88876b0c2e0cc494194588153070c7234093805e383a040c00d005e393c040802f1b6d021601781dc81030d24013402f805e001c000800d170643a2017c0850102187c098802f03320a5c3b781350c824afc30b86f30b36011c22d93bb00e6176423c826c810300340229137008a00340178ced061202047f1402f808a00ba042c045000e0034372402f805e028a040c82b20f5018e006913680c3003483d40459706001a017c007005e02fa01cc00d21d100be003802f04fe01ec403919d101607c4030834906c100be003827f000e00bc022893116c6567c241804708b64eec039845105a2187c098800d03461114a3888870c2e00e40704045800e567c24191d70afe011401794bb001a1a7c247914c808b00bc00395e100c64ffa017c007005e0d24022407f80fe119cb2088b105a65a8a03fc2d505ba024a030d4bb01ce49ca022c0b9001a09fc89b93b51ace619c7b9402f810200bc003827f001a018403d402f808e001c006802f1262349c0ce8349226e0d24065880d108e40dcb4d907b01e2155458f82e103ed00be040800716c60a6c006913704fe4ed40f080b9001a01ec40380451ace4664a7a903702d212e41228915278e59bc03f80f1005e0b7a040c349000d018640488b3227e5bec89b4045a26e4ed47f14027805a006c0038027008a36dc0308085260a20fc72f40619b6e1dbc1498e0f001a18ec45995dd1cc22cbc23284ad1cc5016e2ec9180808b001c6db8007003600b40138045010a391c013800729fa04647244053915602ca022c00d00a6016c0228db880b715a402a831f1536172421640539b6e003470795011ca639640cd8e531cb60aa46224027805a006c0038a7300a6009cc318db6804f009c6db876f0526003418f863b1a4622cca988e1903ce39ba029c007005a014a022cdb7037e0112029ce471c1e54046db402d800e00b40fd404f837a0a62016c01b000e00b4148818d04065844726402d8036001c0168c4700b500b653980070036) (ReplayFast.packedGroup 6 0x42d2022c02d0022003c5c18029000e3b1c01090b50d4e0074805402d990600b2017d30d27be0a24407880710ca4674017402d810a0a3c008c011000e00a4abb804f1906011400380292aee003c0f0802d08d222cc45c88b110ae2244484919d0632010464984230c1e0abc9ed82790cc619940cf81a7034a1cb41b785a110fe107449e845700a20ed2022cc8300890156007805d1e0d011600380292aee003c0008c1d003e11a445988b910ae242477a8ed50846183c15782730cc609ec2d0876f174a591a00fc007005255dc0f0861f0262083c51f8bf31dea3b54211801e806b01840144031800e108c02080290c3e04c4011891d284201aa013c00704ba108c02080290c3e04c422b93f5083a129c25285b307d60cfc38a85ff020606da007c00f004e00a40068c8320f5009e00780271906001c00c808d0052187c098800d063e4dc434c858b1132224ca078811116a057403d846504f615148a683ff29ca5fdc1274027800e00640078011811a119c45988911ffd003e008800f0052003483d8011001e001c0148eb52aee0e42007c027001e01140038029003255dc0068ef90052003410c8685059a223c649400f8052009c0078007003255dc0188efb005211440038019001a0ffcc0f85650ec6485497387e5079a1e64361873d093201fa018c029004e001c00c9577001a0a9c1114027800e00a400c9577001a3be403b80450d121a140038029003255dc006821919263c4c307888f07fe158c43a84b902ee3a9a00fc0410061005e241857d1df5004600f8011002e00a4006802700aa11a4459885720f6318c8294027800e009c0108bb90051009e00880171d69007e0088017000e00a4abb8eb4802f001c014801930de001c01480192aee005c0138080802f001c01a804100520064abb808d0c3e04c40068017084601bc00f8127025e3bec3b183ff303e15943f283cd0f320b3c11b86c32536500200bc00700520064abb800d002e3c2c788805f054e3c6200bc00700520064abb8017054e3bec3b9980f1172183c157964c802f001c01480192aee3bca008c029001a001c036804108ae0044211841d002e3ad483d8007005255dc2d092a50105005e22b80070082108c20e85b90b4207d4014861f02620064abb825d02a20fa417c82fb053609ec09f804e802301b40088007005200340329577002e4174bd19092802f414c00b907680cb00a400680988023001c020845703ea00a400c957700ee0fcc00883d70816224c45a84630a8a057cbd8876500ca2bb2040c44708c501de6cf802880db00d4048404f814600a2022c007003261bc0144035800e00a400c986f000e00a400c9577001a3b5477a97031df100a60228029000e00d4bd1914312862e0c8a4404580520cda01ac0292176001c544987b005242ec01a8007151200a4027804500da339481a84b71ded01b6740867b1e4d013eac38045800e00a477b83b7226900d601a8007151261ec01a8029000e01142ea9078808b00a477b40358052001c00c905a8063115c20e85a7083500a69828028805f0a94a3f81ed05cd00a6014803503fa001c00c8031005e011403b8081009e31fc4598105090d013e014802f0062001c01a8019008a01b403b80811512013c000809730d50206003809102a63cea03bc06d005200d40fe8007003207e40f9406d810a00c2022c029006a07f4017804500da1ddc00380190122250c534800700324174161905480db0114014803503fa1ddc0038029006a07f400c802f0122250c0368a6920b901b600380311b4209ec022858f284601dc288806c80bb069c9ed4045805200d4017800700ba250c022405d805200d40fe800114d2428a022d13f216e352c0d94035800e00c40178021200600a4022803502120242022c0070042400c0874031805e00a40038a89006200640fe8001008a39c473981d11cea31fc4a188b32e723a0a022c029005e00c40038019008a07f402e8109000e02444a18ebe80bb1ddc00380191d5e2f5c0d940458002001c5fc8ecb1db2250c0d98f0a8063001c544802f008a00c473c8081063201740034081834e153c9f0961a80bb250c77c40459d6a001c017825d07e65e4c17c402f80525e1c01781fd000e2a242c7804500ba02041a38c7e8103001c00c905914d23cfa02ec045005e07f43bb8092808b00bc0fe80071512584c8648a691f0100beb098035000e2a2409c858f008a0174040867b000e022c0178f24811719ec7d440818102153c05484b3011502a6003804d0d5600be0d3802e8103001c8408f3f0a8e365425b8ffc80bb0edc0034045ac2644ea01ac5d5000d00c60148ef2805f294c25b81d6805300c404080dd000e00a401a8697008a155402e804108ae250c211841d0b420cac0178f72812f163c090405d80020cac7aa4045805200d401880450102037400380970082115c4a18423083a16847b591370502017204bc001012d00d60148031008a020406e892d04963d2422b80070846010420e85a10b920b04b0d88b912120abc09140298062011404080dd000e006404884571286020c0148f3b0122115c0038423008210742d089432b2e22e4484817d20f500a60488029006a41ea04bceb11ead02060188045000e00640409783055a414a049d7a30107001c00c905281030204bc190c281031a3cbc180812e39))) (q (ReplayFast.packedGroup 6 0x440098029001a0074028800104de003c00b84230d8a578c2dc849f005a009c0b794fd100e202445588b3004615a489f84b31f420bcc089851f0e8645343b887df0fca17a41df80308047006c00e80270026001c00a803b002e108c016891d0d8a16e42d995e308b6003c0088029001a0004137801f00a2187c09884a7094a510c617920304fe48ec1e283bf00fa2a3c8a69037036e008cb71402d800e005400d801d003e0044028803b0052003410d8079101e203442d91e5004e3f8c9bb8d1519c244fc21790370dc20bb414d8738804f007c008802680471c4c3a186cd27d2010200fc015000e004c00b84230d8a16cc016801f0046207a00fc015000e004c00b84232bc600b44f7801d0022011424f86c50b72006c00782d1005211440068fe3227e05ac1788a87206e1a7c265914d0ec6007c0e581850b4500b60098017000e108c00a86c50b66578c22d801100520034000826f00e6187c09884c5094a175c0168197282900b6014800d0022007400b802d07320054003845b003600ec0078fe304fe4f7c0b5880f101a2194423914d0d3e1052016c029002a0044006800104de004c00384230d8a578c25284a70b7200b200fd2032ee2056a00ec00f000e0b4400c80110069006e0088015005200340038013002e054c77c4017802200ba00ac0110039003e0148011001a42f4008800f0052003401c401180220d24008801b002a001c009801f0846578c24f8017001624b4019803f216a53f40298806807f001c00a800b0022006c00b8b1f216900ce00b8007002a002c00d80110026007c21186c50b7216ccaf1845b0076089c00c80290c3e04c4006803f094e1294019891d185e510c91d920301de5dc454782db05d642fc0db87130d9a4fa43a88041899e1d02019c03f002e001c00a800b003624b4008803b0d9642d4019860f20160c2c370403f800e005400590b6803f00441a4803e802f00441a48015000e004c02084232bc6127c008801b003e066c22d803b044e03442a7802908a2002c039861f0262402c85f84cb0ec60ebc02c86011f6a05ac8df8a87100e22ac00b88a88083006c00f8011007e1a341b18c7e807f000400380a10029007e5c18011003600040038015001601cc00980290c3e04c485b909f19b2117c26284230d8a578c2d985b9094e12942eb801f05d600b485f401f82ba05aca0a8fb48037001c00a800b0032144c00840178536195c2929202802b004400b80150036153c00781731e91006e008800f002e006c1b28f4c8037001c00b8013003e108c020800f08ae10742d0801b1e9100b601484510026187c09887630abe341c180838f2965007e000800f005200347a2868d0095005e0088fa50025005600b8013000e00a4007986f1e7500460088029148e001a008c011170612540034011801e004400f844b005a00547a48f6b1eda13fc5d0402d801e004400f844b0026001c00a8f490d1a00045d08f5511720104211845712125cca008c007005214d4008401f801e001c00a80191e750056014800f000e55dc73c401380260054009802d003e0124014800d000e002c01f8051217a305cb0c4049803e004c0168007001600fc024804504010126003800b007e00a40068d2307320124b8e403f800e006401a403981f2001a016c013003e229c003800b005200345238ed0803f004c00ec00f06c200a2009c0130692001c0148a4705dd005e0038019001e3cea009c00f000e013460e9380802339e4007c017001e540400b80130022003c00f869f005a00740d393df082e201a016c029001a453200ec013002e00a400691371a4644fa00bc0130052003401c800f011a078400b8555003a13642b4802d059229ea01cc0130052003489b8029000e14d4009804e803f00a400b801304a9007600b8013002200a40068007005a1a7c00e802f0082115c0fa93f5094a3be48a6802908aa187c098801e802b0054014401d8022004c00b8029001a078c0164017802e003ca808013001e00e400e804501ae00a201cc013004f018c014401d802e004c0078029001a348c1cc9694802f001c01495770146004e00e801700221a340078013046a42da00ecc830039004e00980110d1a005c85a401d80221a343448017217e00a430f8131000e0074763824b08aa010422b8423044e4fd4252801f852e341a00ec01700221a3434290b8802f320c0098007005255dc008800f002e3bcc11a8ef0802f001c01495770632010400886890d0a187c098845703ea3bd421193f5083a129c25285b31df616e41f580270f1606dc2f097b08027320c01480070a6a00443468ec7000e00a4abb80110d123bec0078013002e001c01495770ec6007412e84230bfa183c1578ef3034e4f6ca11881504f6215c43c86b904f212f41838369007e3a8200ec0110d0a003c7838c8d00a9005e00380292aee000476c81a727c25772009cc830052114400886890d1a1a1430f8131000e005cabb90bf0afa157c3b185db1f2e065485c824b0082115c21193f500ea129c8228012802f00443468ec700221a24342800f000200a400f84651166224400b840a8023332c01c8011001e00a40068007009e008489b86a7003a40da028c029001a49d2022c029001a1a9201ccccb00220214027402f800200e4014402d84aa00a2008c011001e00b40228b1f005e) (q (ReplayFast.packedGroup 6 0x1a00fc009001601a200ec009001600441688a7300320074011801b88c24a7498b809d0036010c19f8291013d00760048013acaa0002003c0090032001a005c0010012117c02a801105a229cc0098267067e0afc004800b05ea0a44b8b401b865250da00cc0090002006498b81810522593a00cc001001a019c02940118012004406a860d00c1005e0188008802b00d4000401383a64f72008d3bb00390006000801e8013000400b4007805a035401440038002003400f400180020054010803b0002023401b80028003000401b800e8003004418480530002004c33d8033000e12cc020848b0071001e0198d8710ba3262000c011002658e4004867b00661364181800100ca12e40034011802200f40158019004e00fc02284b9014e067c0a4883d10324c4c00d40458056019201fc02b007a004c019957700a6180c04b8064807b006401f402b802200640c08013096e136401f813300ee125c0b6848b1589006633d80138032004c6768052802700cc03a8012803300f40088013003200fc00d802b018100f60198013054a0084046803f02da00f403280a7033e615c8cb947e807b060499d4039a91e215464c4037990600ce010803a806301b406a805c8047012401c80570045009e0b68030803f005c01d8037008a007c02995490901007e0228037007600cc06a801f0c1e024c008805f0506002c00d876f0526116c023845100e6018c03d94cb11522034013829b108e016c8c0803d24061ad436186c7098e0c1c182819d015e140403b957c8067011401b805f04ae09641f982930ede06441d2813d042e5a7c5608032808b00dc01d80450096014c142804d01aa46cc00f404d802a1e3c032818d052219ec01f849700020242025c0150016006c22a945b052a0094044803f0612004406a801f126206740c0835f00c9011601d800f008a12040294045806e00ec025801101aa007c00a94fd0506203c42d94310536480c3078807064601140e7931f00c9012e00a80370506002c00d806300be35d401383f3052624448dc82bb056e283c5c48e1b007d00de06e803b006e003c523801300360914631831d10b21a2c8c68033015615fc14b95fa806f00ec1b280128063058c0184021804200d6006805280434c14025802105a2006400d802b14710086025800f0022014400d9161009a009c010920b002a00dc304829d05022e9c019936707f600d40324051806e250c47f8026809701440074037801a014c03380210096007c01b800d00a60094b1c8a390025019e982800e8097007c025800f015a487c007404b80de004400f8037001a014c010804b002601fc03291e3102a04140388067002901c6038845d00c6017c00680530116065422984c50c02187403c92d100fa00ca03fc013004200dc00680532a0613440ce8ca106d201fa033c60900cd01be008801f006e0034029804500de0a1c007406f801a014c02680518096004a026c01101020112025c67b004100d60cf91cb011d00860068053007e4c1401a8021009a003c01391610b0e004caa48050806b4c1401a80212f86004a01ac04b05a229cc01a802100de003c04386d900c901be24584d9009a004424b813300de28ea025c093002900d6982803f008a00840158a390106008402680350096161c028c001027202f2025c095009500d601a8083002a004c0288065035e4aaa028c095010a014201ac045010600842f98035012b12cc392939c81074c1401097c300260cf400740218036008404180950026484400f4095a43e008604180210129025e25c819f11f502560298013117e007a010c093001e014c01f80150b1e0082049d549001d020e00d80531286020c013921f293a004a041c01b1286014c013803f001e2d3c0498013048e020a049c3b7002a0086992888f112a466441491e50baa12dc008802100c902460b38adc811701c422984f6810b05d41688a7305220fcc15e82fb011210cc21b84392c6a49c48bb40838516094cb80934a81030a740d380952e0a205203fc29d295609d203ec695247d01e626280a480eb1a045344067a9722054a0e403d852600f202ac32705b100862459098800f180cb43948e8007001c0078021000601949058183003601dc033801306fe002402a8b7a8007006c015819f28aa205403a803f014e000a02ac19d00a901d6675827b28450086010837f1772004c03a974700a501560c1942300aa09ec1b49673001253da033c02b048a4cda02ac60f055e2efc04a4007802a0044003800f002e006c02a94f9115a004a02ac01b2bb609ec45680792a920154033867d01d501e6aed827b08a6063c4a287432a920154301863280030004bf840778002088203ac00101fd01be00097cc80db0004895406b800234da032c0012041018e0008d1a80c3000469f405f8002347a02ec00121b901660008fd480ab0004858405380024432028c0011dc9013e00091168097000488a4049800241a2022c001221101060008fd0807f00047e6403b8002443a01cc001224100d6000906680670004888403180023e4a017c001205100b6000902a8053000480b40278002442a011c00121b1007e00090d4803b000467e401b800238e200bc0011eb90056000910680270004854401180024192007c0011dc5001e0008ee3255a4192000c007002a002c00c801b003e) (ReplayFast.packedGroup 2 0x800d0012037400193050029000e001800f000e58e4004800705a229cc00c8005004a55241f9818d05220bdc17d80890866026c0ce801100d600bc02c800b009d004611d829b0295002e12f854507b9001e00480130012002c00882d114e60064003801b002d001e00e801f10a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39132 : (runProg 6 (evenMask 217) (s39132,get4 s39132 0) p39132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h36 h38 h39 h44 h72 h82 h85 h94 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s39132 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z7302,(R u1 Z9 1)⟩,⟨Z809,Z4596,Z809,Z809⟩,⟨Z1657,Z6088,Z1657,Z1657⟩,⟨Z2700,Z6774,Z2700,Z2700⟩⟩,⟨⟨Z290,Z3595,Z7475,Z290⟩,⟨(R u21 Z1099 21),(R (R Z4832 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2112,(R Z6262 u104 104),Z2112,Z2112⟩,⟨Z2863,Z6898,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z544 91),Z3818,Z7792,(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5201,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2376,(R (R Z6575 u44 44) u108 108),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7024,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4038 u8 8) u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1533 94),Z5890,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u34 Z2547 34),Z6667,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3239,Z7163,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3408,(R (R (R Z7370 u44 44) u104 104) u108 108),(R u65 Z62 65)⟩,⟨(R u18 (R (R Z904 u2 2) u17 17) 18),(R Z4696 u120 120),(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨Z1817,Z6109,Z1817,Z1817⟩,⟨Z2754,(R (R Z6822 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z352,Z3649,Z7654,Z352⟩,⟨Z1154,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1154,Z1154⟩,⟨Z2188,Z6304,Z2188,Z2188⟩,⟨Z2880,(R (R Z6925 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R Z590 u44 44),Z3859,(R Z7810 u104 104),(R Z590 u44 44)⟩,⟨(R u27 Z1377 27),Z5457,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2404 u39 39),(R Z6605 u104 104),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3105,(R (R Z7046 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z728,Z4164,Z728,Z728⟩,⟨(R u94 Z1550 94),Z5968,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2594,Z6698,Z2594,Z2594⟩,⟨Z3267,(R Z7194 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,Z7386,(R u65 Z118 65)⟩,⟨Z995,(R (R Z4746 u8 8) u72 72),Z995,Z995⟩,⟨(R u101 Z1896 101),Z6174,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2801 u120 120),(R Z6860 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z460,Z3716,Z7673,Z460⟩,⟨Z1193,(R (R Z4903 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u37 Z2296 37),Z6341,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2939 121),Z6945,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z631,Z3886,(R (R Z7826 u44 44) u108 108),Z631⟩,⟨Z1394,Z5619,Z1394,Z1394⟩,⟨Z2433,(R Z6625 u104 104),Z2433,Z2433⟩,⟨Z3155,Z7080,Z3155,Z3155⟩⟩,⟨⟨Z755,Z4312,Z755,Z755⟩,⟨(R u91 Z1585 91),Z6014,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2642,Z6729,Z2642,Z2642⟩,⟨Z3283,(R (R Z7258 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z183,Z3545,(R (R Z7454 u44 44) u108 108),Z183⟩,⟨(R Z1036 u82 82),(R (R Z4792 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z2000 101),Z6221,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2827 u39 39),Z6876,(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨Z498,Z3757,(R (R Z7776 u44 44) u108 108),Z498⟩,⟨Z1219,(R Z5098 u120 120),Z1219,Z1219⟩,⟨Z2336,Z6472,Z2336,Z2336⟩,⟨(R u57 Z2955 57),Z7008,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z673,(R (R Z4002 u8 8) u72 72),Z7843,Z673⟩,⟨(R u91 Z1427 91),(R (R Z5779 u36 36) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2465,(R (R Z6644 u44 44) u108 108),Z2465,Z2465⟩,⟨(R u94 Z3197 94),(R Z7147 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z777,Z4468,Z777,Z777⟩,⟨Z1631,Z6067,Z1631,Z1631⟩,⟨Z2675,Z6749,Z2675,Z2675⟩,⟨(R Z3312 u120 120),(R (R Z7275 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R Z7335 u104 104),(R u65 Z21 65)⟩,⟨Z822,(R Z4636 u120 120),Z822,Z822⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6092,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6778,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z297 u72 72),Z3616,Z7479,(R Z297 u72 72)⟩,⟨(R u18 Z1107 18),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u34 Z2134 34),Z6270,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨Z2867,Z6902,Z2867,Z2867⟩⟩,⟨⟨(R u91 Z554 91),Z3824,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5375 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2380,Z6580,Z2380,Z2380⟩,⟨Z3052,Z7028,Z3052,Z3052⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4046 u8 8) u72 72),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1537 94),Z5930,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u18 Z2554 18),Z6674,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3246,Z7168,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R Z7374 u104 104),Z88⟩,⟨(R u27 Z941 27),(R Z4720 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6145,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2766,Z6826,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z415 1),Z3665,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u1 Z415 1)⟩,⟨(R u21 Z1161 21),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2217 u108 108),(R (R Z6321 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2923 57),Z6929,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z602,Z3863,(R Z7814 u104 104),Z602⟩,⟨(R u91 Z1381 91),(R (R Z5469 u36 36) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2411,(R Z6610 u104 104),Z2411,Z2411⟩,⟨(R u57 Z3112 57),Z7052,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z734,Z4204,Z734,Z734⟩,⟨(R u27 Z1554 27),Z5994,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2615,Z6708,Z2615,Z2615⟩,⟨Z3271,Z7198,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3475,Z7390,(R u65 Z129 65)⟩,⟨(R u18 Z1003 18),(R (R Z4754 u8 8) u72 72),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1901 101),(R Z6201 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2805 u120 120),(R (R Z6864 u44 44) u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z471,Z3722,Z7678,Z471⟩,⟨(R Z1197 u85 85),Z4945,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2310 101),Z6348,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2943 121),Z6976,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3978 u8 8) u72 72),(R (R Z7830 u44 44) u108 108),(R Z640 u5 5)⟩,⟨(R u27 Z1399 27),Z5735,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2438,(R (R Z6632 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3179,(R (R Z7111 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨Z760,Z4348,Z760,Z760⟩,⟨(R u91 Z1592 91),Z6019,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,Z6733,Z2647,Z2647⟩,⟨Z3290,Z7262,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3563,(R Z7463 u104 104),(R Z190 u72 72)⟩,⟨Z1040,(R (R Z4800 u8 8) u72 72),Z1040,Z1040⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6225,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2845,Z6880,Z2845,Z2845⟩⟩,⟨⟨Z508,Z3784,(R (R Z7780 u44 44) u108 108),Z508⟩,⟨(R Z1227 u8 8),(R Z5144 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2348,Z6476,Z2348,Z2348⟩,⟨(R u121 Z2975 121),(R Z7012 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z680,(R (R (R Z4010 u8 8) u36 36) u72 72),Z7848,Z680⟩,⟨Z1447,(R (R Z5785 u36 36) u120 120),Z1447,Z1447⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6648 u44 44) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3201,(R Z7151 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z783,Z4524,Z783,Z783⟩,⟨Z1640,(R Z6071 u104 104),Z1640,Z1640⟩,⟨Z2682,(R (R Z6757 u44 44) u108 108),Z2682,Z2682⟩,⟨(R Z3316 u120 120),Z7279,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,Z7339,(R u65 Z25 65)⟩,⟨(R Z827 u72 72),Z4664,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1765,Z6096,Z1765,Z1765⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6787,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3633,Z7483,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1135 94),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2150,Z6278,Z2150,Z2150⟩,⟨Z2872,Z6911,Z2872,Z2872⟩⟩,⟨⟨Z565,Z3830,(R (R (R Z7802 u44 44) u104 104) u108 108),Z565⟩,⟨(R Z1330 u30 30),(R Z5379 u36 36),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2386,Z6594,Z2386,Z2386⟩,⟨(R Z3076 u44 44),Z7032,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u94 Z713 94),Z4080,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1541 94),Z5956,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z6681,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨Z3258,Z7179,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3436,(R (R Z7378 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z4730,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z6153,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨(R Z2777 u38 38),Z6851,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3689,(R Z7664 u104 104),(R u65 Z434 65)⟩,⟨Z1167,(R (R Z4888 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2276,Z6328,Z2276,Z2276⟩,⟨(R u121 Z2931 121),Z6937,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z612,Z3874,(R (R Z7818 u44 44) u108 108),Z612⟩,⟨(R u91 Z1385 91),(R Z5490 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2418,(R Z6617 u104 104),Z2418,Z2418⟩,⟨(R u57 Z3124 57),Z7062,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z742,Z4246,Z742,Z742⟩,⟨(R u27 Z1564 27),(R (R Z6001 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2621,Z6719,Z2621,Z2621⟩,⟨Z3275,Z7229,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3496,(R Z7426 u104 104),(R (R Z162 u2 2) u8 8)⟩,⟨Z1014,(R (R Z4777 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u101 Z1939 101),(R (R Z6206 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2810,(R (R Z6868 u44 44) u108 108),Z2810,Z2810⟩⟩,⟨⟨(R Z480 u2 2),Z3743,Z7683,(R Z480 u2 2)⟩,⟨Z1201,Z5028,Z1201,Z1201⟩,⟨(R u101 Z2317 101),Z6460,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2947 57),Z6980,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z648,(R (R Z3986 u8 8) u72 72),Z7834,Z648⟩,⟨(R u27 Z1403 27),Z5750,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2445,(R (R Z6636 u44 44) u108 108),Z2445,Z2445⟩,⟨Z3186,Z7115,Z3186,Z3186⟩⟩,⟨⟨Z768,Z4428,Z768,Z768⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨Z2652,(R (R Z6741 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3296,(R Z7267 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3570,(R Z7467 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z4806 u8 8) u72 72),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u57 Z2074 57),Z6230,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2853 u120 120),Z6886,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z512,Z3791,Z7784,Z512⟩,⟨(R Z1248 u72 72),(R Z5154 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2354 u38 38),Z6482,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z7016 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z689,(R (R Z4020 u8 8) u72 72),Z689,Z689⟩,⟨(R u94 Z1476 94),Z5850,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2490 57),Z6653,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3211,(R (R Z7155 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z793,Z4544,Z793,Z793⟩,⟨(R u94 Z1644 94),(R (R Z6075 u44 44) u108 108),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2689,Z6761,Z2689,Z2689⟩,⟨Z3322,Z7285,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3386,(R (R Z7363 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u18 Z894 18),(R Z4680 u120 120),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1812,Z6102,Z1812,Z1812⟩,⟨(R u101 Z2734 101),Z6791,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3641,Z7487,(R Z347 u72 72)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z4859 u8 8) u36 36) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6286,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2876,Z6917,Z2876,Z2876⟩⟩,⟨⟨Z579,Z3840,(R Z7806 u104 104),Z579⟩,⟨(R u27 Z1363 27),(R Z5399 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2395,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2395,Z2395⟩,⟨Z3100,Z7036,Z3100,Z3100⟩⟩,⟨⟨(R u94 Z717 94),Z4124,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1546 94),Z5963,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R (R Z2590 u82 82) u98 98),Z6693,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3263,Z7184,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3443,(R (R Z7382 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z985,(R (R (R Z4741 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨(R u101 Z1892 101),Z6166,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2788,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z447 65),Z3694,(R (R Z7669 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1181,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1181,Z1181⟩,⟨(R u37 Z2285 37),Z6337,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2935 121),Z6941,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z617 u108 108),Z3880,(R (R Z7822 u44 44) u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1390 91),Z5541,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,(R Z6621 u104 104),Z2429,Z2429⟩,⟨(R u121 Z3138 121),(R Z7074 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z751,Z4292,Z751,Z751⟩,⟨(R u27 Z1571 27),Z6006,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2630,Z6725,Z2630,Z2630⟩,⟨Z3279,Z7233,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3521,Z7430,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1032,(R (R Z4784 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1996 101),Z6212,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2817,Z6872,Z2817,Z2817⟩⟩,⟨⟨Z489,Z3750,(R Z7771 u104 104),Z489⟩,⟨Z1208,(R Z5078 u36 36),Z1208,Z1208⟩,⟨Z2329,(R (R Z6468 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u57 Z2951 57),Z7004,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z669,(R (R Z3994 u8 8) u72 72),Z7838,Z669⟩,⟨(R u91 Z1423 91),(R Z5768 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2455,(R (R Z6640 u44 44) u108 108),Z2455,Z2455⟩,⟨(R u94 Z3193 94),Z7140,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z773,Z4452,Z773,Z773⟩,⟨Z1626,Z6043,Z1626,Z1626⟩,⟨Z2660,Z6745,Z2660,Z2660⟩,⟨Z3303,(R Z7271 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3577,(R (R Z7471 u44 44) u108 108),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z4815 u8 8) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u121 Z2093 121),Z6245,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2857 u120 120),(R (R Z6894 u44 44) u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u27 Z528 27),Z3811,Z7788,(R u27 Z528 27)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5174 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2368,Z6488,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7020 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z701,(R (R Z4030 u8 8) u72 72),Z701,Z701⟩,⟨(R u94 Z1528 94),(R Z5869 u120 120),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u121 Z2523 121),Z6662,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,Z7159,Z3233,Z3233⟩⟩,⟨⟨(R Z802 u8 8),(R Z4564 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1649,Z6081,Z1649,Z1649⟩,⟨(R Z2696 u120 120),Z6770,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3337,Z7291,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3353,Z7303,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z810,Z4604,Z810,Z810⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6089,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2703 37),Z6775,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z294 u72 72),Z3613,Z7476,(R Z294 u72 72)⟩,⟨(R u21 (R u18 Z1101 18) 21),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z2117,(R (R Z6265 u44 44) u108 108),Z2117,Z2117⟩,⟨Z2864,Z6899,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z546 91),Z3820,Z7793,(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5317 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2377,(R (R Z6576 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7025,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z706,(R (R Z4040 u8 8) u72 72),Z706,Z706⟩,⟨(R u94 Z1534 94),Z5894,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u18 Z2548 18),Z6669,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3240,Z7165,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3410,(R Z7371 u104 104),(R u65 Z63 65)⟩,⟨(R u18 (R (R Z906 u2 2) u17 17) 18),Z4700,(R u18 (R (R Z906 u2 2) u17 17) 18),(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,⟨Z1854,Z6124,Z1854,Z1854⟩,⟨Z2755,Z6823,Z2755,Z2755⟩⟩,⟨⟨Z406,Z3651,Z7655,Z406⟩,⟨Z1156,(R (R Z4869 u8 8) u72 72),Z1156,Z1156⟩,⟨(R Z2193 u44 44),(R Z6317 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2881,Z6926,Z2881,Z2881⟩⟩,⟨⟨Z592,Z3860,(R Z7811 u104 104),Z592⟩,⟨(R u91 Z1378 91),(R Z5460 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2406 u39 39),(R Z6607 u104 104),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R u57 Z3106 57),Z7047,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z729,(R Z4176 u120 120),Z729,Z729⟩,⟨(R u94 Z1551 94),Z5969,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2600,Z6702,Z2600,Z2600⟩,⟨Z3268,(R (R Z7195 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,Z7387,(R u65 Z125 65)⟩,⟨(R u18 Z1000 18),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1897 101),Z6176,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2802 u120 120),(R Z6861 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z462,Z3718,Z7674,Z462⟩,⟨Z1194,Z4910,Z1194,Z1194⟩,⟨Z2299,Z6344,Z2299,Z2299⟩,⟨(R u121 Z2940 121),Z6973,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z634,Z3891,(R (R Z7827 u44 44) u108 108),Z634⟩,⟨(R u27 Z1395 27),(R Z5634 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2434,(R (R Z6629 u44 44) u108 108),Z2434,Z2434⟩,⟨Z3158,Z7081,Z3158,Z3158⟩⟩,⟨⟨Z757,Z4320,Z757,Z757⟩,⟨(R u91 Z1586 91),Z6016,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2644,Z6730,Z2644,Z2644⟩,⟨Z3284,Z7259,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z187,Z3546,Z7458,Z187⟩,⟨(R Z1037 u82 82),(R (R Z4793 u8 8) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z6222,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨(R Z2829 u39 39),Z6877,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z501,Z3760,(R (R Z7777 u44 44) u108 108),Z501⟩,⟨(R Z1222 u8 8),(R Z5123 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2341,Z6473,Z2341,Z2341⟩,⟨(R u57 Z2956 57),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z675,(R (R Z4004 u8 8) u72 72),Z7844,Z675⟩,⟨(R u91 Z1428 91),(R Z5780 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2471,(R (R Z6645 u44 44) u108 108),Z2471,Z2471⟩,⟨Z3198,(R Z7148 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z778,(R Z4500 u120 120),Z778,Z778⟩,⟨(R Z1632 u30 30),Z6068,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2676,Z6752,Z2676,Z2676⟩,⟨Z3313,(R (R Z7276 u44 44) u108 108),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R (R Z7336 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R Z824 u72 72),Z4652,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z6093,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u37 Z2712 37),Z6784,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z298,Z3619,Z7480,Z298⟩,⟨(R u18 Z1108 18),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u34 Z2135 34),Z6272,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z2868,Z6908,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z555 91),Z3825,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5376 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2381,Z6582,Z2381,Z2381⟩,⟨(R Z3073 u44 44),Z7029,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z710,(R (R Z4048 u8 8) u72 72),Z710,Z710⟩,⟨(R u94 Z1538 94),Z5943,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z6676,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨Z3247,Z7169,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,(R Z7375 u104 104),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),Z4722,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6146,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2768,Z6827,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z417 1),Z3666,(R Z7661 u104 104),(R u1 Z417 1)⟩,⟨(R u21 Z1162 21),(R (R Z4883 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2219 u108 108),(R (R Z6322 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2926 57),Z6930,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z603,Z3866,(R Z7815 u104 104),Z603⟩,⟨(R u91 Z1382 91),(R Z5470 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2414,(R Z6611 u104 104),Z2414,Z2414⟩,⟨(R u57 Z3117 57),Z7056,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z735,Z4220,Z735,Z735⟩,⟨(R u27 Z1558 27),(R Z5997 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2616,Z6710,Z2616,Z2616⟩,⟨Z3272,Z7199,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,Z7392,(R u65 Z130 65)⟩,⟨(R u18 Z1005 18),(R (R Z4759 u8 8) u72 72),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 Z1902 101),(R Z6202 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2806,(R (R Z6865 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z472,Z3724,Z7679,Z472⟩,⟨(R Z1198 u85 85),Z5005,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2311 101),Z6457,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2944 121),Z6977,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3980 u8 8) u72 72),(R (R Z7831 u44 44) u108 108),(R Z643 u5 5)⟩,⟨(R u27 Z1400 27),Z5736,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2439,(R (R Z6633 u44 44) u108 108),Z2439,Z2439⟩,⟨(R Z3180 u30 30),Z7112,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z761,(R Z4356 u120 120),Z761,Z761⟩,⟨(R u91 Z1596 91),Z6021,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2648,Z6736,Z2648,Z2648⟩,⟨Z3291,Z7263,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z191,Z3564,(R Z7464 u104 104),Z191⟩,⟨(R Z1041 u82 82),(R (R Z4801 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6226,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2847,Z6881,Z2847,Z2847⟩⟩,⟨⟨Z509,Z3786,(R (R Z7781 u44 44) u108 108),Z509⟩,⟨Z1228,(R Z5148 u36 36),Z1228,Z1228⟩,⟨(R Z2350 u38 38),Z6477,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2976 121),(R Z7013 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z682,(R (R (R Z4012 u8 8) u36 36) u72 72),Z7849,Z682⟩,⟨(R u21 Z1461 21),(R Z5847 u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2485 u104 104),(R (R Z6650 u44 44) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u94 Z3202 94),(R (R Z7152 u44 44) u108 108),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z784,Z4526,Z784,Z784⟩,⟨Z1641,(R Z6072 u104 104),Z1641,Z1641⟩,⟨Z2683,Z6758,Z2683,Z2683⟩,⟨Z3317,Z7280,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z7340,(R u65 Z27 65)⟩,⟨(R Z828 u72 72),Z4668,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z6098,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6788,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3635,Z7484,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1136 94),(R (R Z4856 u8 8) u72 72),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2162,Z6280,Z2162,Z2162⟩,⟨Z2873,Z6913,Z2873,Z2873⟩⟩,⟨⟨Z567,Z3833,(R Z7803 u104 104),Z567⟩,⟨(R u94 Z1345 94),Z5384,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2388,Z6596,Z2388,Z2388⟩,⟨Z3089,Z7033,Z3089,Z3089⟩⟩,⟨⟨(R u94 Z714 94),Z4088,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1542 94),Z5958,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2568,Z6682,Z2568,Z2568⟩,⟨Z3259,(R Z7180 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3437,(R (R Z7379 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z4732,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),Z6154,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2778 u38 38),Z6853,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3690,(R Z7665 u104 104),(R u65 Z437 65)⟩,⟨Z1168,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1168,Z1168⟩,⟨(R u37 Z2278 37),Z6329,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2932 121),(R Z6938 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z613 u108 108),Z3875,(R (R Z7819 u44 44) u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1387 91),Z5493,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,(R Z6618 u104 104),Z2420,Z2420⟩,⟨(R u121 Z3132 121),Z7064,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z744,Z4250,Z744,Z744⟩,⟨(R u27 Z1565 27),(R (R Z6002 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2623,Z6722,Z2623,Z2623⟩,⟨Z3276,(R Z7230 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3512,(R (R Z7427 u44 44) u108 108),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1021,(R (R Z4778 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1940 101),Z6209,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2811,Z6869,Z2811,Z2811⟩⟩,⟨⟨(R Z481 u2 2),Z3745,Z7685,(R Z481 u2 2)⟩,⟨Z1202,Z5065,Z1202,Z1202⟩,⟨(R u101 Z2320 101),(R (R Z6465 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2948 57),(R Z7001 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z665,(R (R Z3988 u8 8) u72 72),Z7835,Z665⟩,⟨(R u27 Z1404 27),(R Z5754 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2449,(R (R Z6637 u44 44) u108 108),Z2449,Z2449⟩,⟨Z3187,Z7116,Z3187,Z3187⟩⟩,⟨⟨Z770,Z4436,Z770,Z770⟩,⟨Z1614,Z6034,Z1614,Z1614⟩,⟨Z2654,Z6742,Z2654,Z2654⟩,⟨Z3297,(R Z7268 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3572,(R (R Z7468 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z4807 u8 8) u72 72),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u57 Z2076 57),Z6233,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2854 u120 120),Z6889,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u27 Z515 27),Z3792,Z7785,(R u27 Z515 27)⟩,⟨(R Z1249 u120 120),Z5158,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2355 u38 38),Z6483,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z698,(R (R Z4022 u8 8) u72 72),Z698,Z698⟩,⟨(R u94 Z1483 94),Z5851,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u57 Z2493 57),Z6654,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3219,(R (R Z7156 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z796,Z4546,Z796,Z796⟩,⟨(R u94 Z1646 94),(R (R Z6076 u44 44) u108 108),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2693,Z6762,Z2693,Z2693⟩,⟨Z3326,Z7287,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,Z7364,(R u65 Z32 65)⟩,⟨(R u18 Z896 18),Z4684,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1813,Z6104,Z1813,Z1813⟩,⟨(R u101 Z2738 101),Z6792,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z348 u72 72),Z3642,Z7488,(R Z348 u72 72)⟩,⟨Z1148,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1148,Z1148⟩,⟨(R Z2168 u98 98),Z6288,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2877,Z6920,Z2877,Z2877⟩⟩,⟨⟨Z582,Z3841,(R Z7807 u104 104),Z582⟩,⟨(R u27 Z1371 27),Z5424,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2398,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2398,Z2398⟩,⟨(R Z3101 u108 108),Z7037,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z719,Z4140,Z719,Z719⟩,⟨(R u94 Z1547 94),Z5964,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R (R Z2591 u82 82) u98 98),Z6694,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3264,Z7185,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3445,Z7383,(R u65 Z115 65)⟩,⟨Z989,(R (R Z4742 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 Z1893 101),Z6170,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2798,(R Z6857 u104 104),Z2798,Z2798⟩⟩,⟨⟨(R u65 Z450 65),Z3696,(R (R Z7670 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1182,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1182,Z1182⟩,⟨(R u37 Z2290 37),Z6338,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2936 121),Z6942,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z618,Z3881,(R (R Z7823 u44 44) u108 108),Z618⟩,⟨(R u91 Z1391 91),(R Z5555 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2430,(R Z6622 u104 104),Z2430,Z2430⟩,⟨(R u121 Z3142 121),(R (R Z7075 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z752,(R Z4300 u120 120),Z752,Z752⟩,⟨(R u27 Z1572 27),Z6008,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2632,Z6726,Z2632,Z2632⟩,⟨Z3280,Z7234,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z175,Z3524,Z7431,Z175⟩,⟨Z1033,(R (R Z4785 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1997 101),Z6214,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2819,Z6873,Z2819,Z2819⟩⟩,⟨⟨Z492,Z3752,(R Z7772 u104 104),Z492⟩,⟨Z1210,Z5091,Z1210,Z1210⟩,⟨Z2330,Z6469,Z2330,Z2330⟩,⟨(R u57 Z2952 57),Z7005,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z670,(R (R Z3996 u8 8) u72 72),Z7839,Z670⟩,⟨(R u91 Z1424 91),(R Z5774 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2456 u44 44),(R (R Z6641 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u94 Z3194 94),Z7144,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z774,(R Z4456 u120 120),Z774,Z774⟩,⟨(R Z1628 u30 30),Z6054,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2662,Z6746,Z2662,Z2662⟩,⟨Z3306,(R (R Z7272 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3579,(R (R Z7472 u44 44) u108 108),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1095,(R (R Z4819 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z6247,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2860,Z6895,Z2860,Z2860⟩⟩,⟨⟨(R u27 Z531 27),Z3813,Z7789,(R u27 Z531 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5175,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2371,Z6490,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7021 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z702,(R (R Z4032 u8 8) u72 72),Z702,Z702⟩,⟨(R u94 Z1529 94),(R Z5870 u120 120),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u121 Z2525 121),Z6664,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3234,Z7160,Z3234,Z3234⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4576 u36 36) u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1650,Z6082,Z1650,Z1650⟩,⟨Z2697,(R Z6771 u104 104),Z2697,Z2697⟩,⟨Z3339,(R Z7299 u104 104),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7304,(R u65 Z19 65)⟩,⟨Z813,(R Z4608 u120 120),Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6090,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2706 37),Z6776,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z295 u72 72),Z3614,Z7477,(R Z295 u72 72)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R Z4835 u8 8) u72 72),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u34 Z2122 34),(R (R Z6266 u44 44) u108 108),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨Z2865,Z6900,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z548 91),Z3822,Z7794,(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5320,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2378,Z6577,Z2378,Z2378⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7026,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4042 u8 8) u72 72),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1535 94),(R (R Z5926 u44 44) u108 108),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z6670,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨Z3241,Z7166,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R Z7372 u104 104),(R u65 Z66 65)⟩,⟨(R u18 (R (R Z908 u2 2) u17 17) 18),(R Z4712 u120 120),(R u18 (R (R Z908 u2 2) u17 17) 18),(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6141 u44 44) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2758,Z6824,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z408 1),Z3661,Z7656,(R u1 Z408 1)⟩,⟨Z1158,(R (R Z4870 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2207,(R Z6319 u104 104),Z2207,Z2207⟩,⟨(R u57 Z2915 57),Z6927,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z593,Z3861,(R Z7812 u104 104),Z593⟩,⟨(R u91 Z1379 91),(R Z5467 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2407 u39 39),(R Z6608 u104 104),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u57 Z3110 57),Z7049,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z732,Z4180,Z732,Z732⟩,⟨(R u94 Z1552 94),Z5981,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2606,Z6704,Z2606,Z2606⟩,⟨Z3269,Z7196,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3469,Z7388,(R u65 Z126 65)⟩,⟨(R u18 Z1001 18),(R (R Z4750 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1898 101),Z6185,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2803 u120 120),(R Z6862 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z463,Z3719,Z7675,Z463⟩,⟨(R Z1195 u85 85),Z4912,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2304 101),Z6345,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2941 121),(R Z6974 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z637,(R (R Z3974 u8 8) u72 72),(R (R Z7828 u44 44) u108 108),Z637⟩,⟨(R u27 Z1397 27),(R (R Z5713 u36 36) u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,(R (R Z6630 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3160,Z7109,Z3160,Z3160⟩⟩,⟨⟨Z758,(R Z4332 u36 36),Z758,Z758⟩,⟨(R u91 Z1590 91),Z6017,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2645,Z6731,Z2645,Z2645⟩,⟨Z3285,Z7260,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3550,(R (R (R Z7461 u44 44) u104 104) u108 108),(R Z188 u72 72)⟩,⟨(R Z1038 u82 82),(R (R (R Z4795 u8 8) u72 72) u120 120),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6223,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R Z2830 u39 39),Z6878,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨Z506,Z3762,(R (R Z7778 u44 44) u108 108),Z506⟩,⟨(R Z1224 u8 8),(R Z5134 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2342,Z6474,Z2342,Z2342⟩,⟨(R u121 Z2973 121),(R Z7010 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z676,(R (R Z4006 u8 8) u72 72),Z7845,Z676⟩,⟨(R u91 Z1429 91),(R (R Z5783 u36 36) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2477,(R (R Z6646 u44 44) u108 108),Z2477,Z2477⟩,⟨(R u94 Z3199 94),(R Z7149 u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z780,Z4512,Z780,Z780⟩,⟨(R u94 Z1634 94),(R Z6069 u104 104),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2677,Z6755,Z2677,Z2677⟩,⟨(R Z3314 u120 120),(R (R Z7277 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,Z7337,(R u65 Z23 65)⟩,⟨(R Z825 u72 72),(R Z4660 u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z6094,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u37 Z2714 37),(R Z6785 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z300,Z3620,Z7481,Z300⟩,⟨Z1111,(R (R Z4852 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u34 Z2137 34),Z6274,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨Z2869,(R Z6909 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z557 91),Z3828,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u91 Z557 91)⟩,⟨Z1307,(R Z5377 u36 36),Z1307,Z1307⟩,⟨Z2382,Z6590,Z2382,Z2382⟩,⟨Z3074,Z7030,Z3074,Z3074⟩⟩,⟨⟨(R u94 Z711 94),Z4052,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1539 94),Z5946,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u34 Z2558 34),Z6678,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3251,Z7173,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3432,(R Z7376 u104 104),(R u1 Z90 1)⟩,⟨(R u27 Z954 27),Z4724,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6147,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2771,(R (R Z6849 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z424 1),Z3668,(R Z7662 u104 104),(R u1 Z424 1)⟩,⟨(R u21 Z1163 21),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2220 u108 108),Z6325,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2929 57),Z6931,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z605,Z3868,(R Z7816 u104 104),Z605⟩,⟨(R u91 Z1383 91),Z5475,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,(R Z6612 u104 104),Z2415,Z2415⟩,⟨(R u57 Z3118 57),(R Z7060 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z738,(R Z4240 u120 120),Z738,Z738⟩,⟨(R u27 Z1559 27),(R Z5998 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2618,Z6712,Z2618,Z2618⟩,⟨Z3273,Z7200,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z7395,Z141⟩,⟨Z1006,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1006,Z1006⟩,⟨(R u101 Z1903 101),(R Z6204 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2807,(R (R Z6866 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z475,Z3739,Z7680,Z475⟩,⟨Z1199,Z5024,Z1199,Z1199⟩,⟨(R u101 Z2313 101),Z6458,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2945 121),Z6978,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z3982 u8 8) u72 72),(R (R Z7832 u44 44) u108 108),(R Z644 u5 5)⟩,⟨(R u27 Z1401 27),Z5737,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2443,(R (R Z6634 u44 44) u108 108),Z2443,Z2443⟩,⟨(R Z3181 u30 30),Z7113,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z764,Z4364,Z764,Z764⟩,⟨(R u91 Z1597 91),Z6022,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,Z6739,Z2649,Z2649⟩,⟨Z3293,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3566,(R Z7465 u104 104),(R Z192 u72 72)⟩,⟨(R u21 Z1044 21),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2067 57),Z6227,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2850,Z6882,Z2850,Z2850⟩⟩,⟨⟨Z510,Z3787,Z7782,Z510⟩,⟨Z1229,(R Z5151 u36 36),Z1229,Z1229⟩,⟨(R Z2351 u38 38),Z6478,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2977 121),(R Z7014 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z684,(R (R Z4014 u8 8) u72 72),Z7850,Z684⟩,⟨(R u21 Z1467 21),(R Z5848 u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6651 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u94 Z3203 94),(R (R Z7153 u44 44) u108 108),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z787,(R Z4540 u120 120),Z787,Z787⟩,⟨Z1642,(R (R Z6073 u44 44) u108 108),Z1642,Z1642⟩,⟨Z2687,Z6759,Z2687,Z2687⟩,⟨Z3319,Z7281,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3384,Z7341,(R u65 Z28 65)⟩,⟨(R Z829 u72 72),Z4670,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z6100,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R u101 Z2729 101),Z6789,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3637,Z7485,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1137,(R (R Z4857 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z2164 u98 98) u108 108),Z6282,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2874,Z6914,Z2874,Z2874⟩⟩,⟨⟨Z570,Z3835,(R Z7804 u104 104),Z570⟩,⟨(R u94 Z1346 94),Z5397,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2389,Z6598,Z2389,Z2389⟩,⟨Z3096,Z7034,Z3096,Z3096⟩⟩,⟨⟨Z715,Z4104,Z715,Z715⟩,⟨(R u94 Z1543 94),Z5961,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2578,Z6690,Z2578,Z2578⟩,⟨Z3260,(R (R Z7181 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,(R (R Z7380 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u91 Z977 91),(R (R Z4734 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),Z6158,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2779 u38 38),Z6854,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3691,(R (R Z7667 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1173,(R (R Z4893 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u37 Z2281 37),Z6333,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2933 121),(R (R Z6939 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z614 u108 108),Z3876,(R (R Z7820 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1388 91),Z5508,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,(R Z6619 u104 104),Z2421,Z2421⟩,⟨(R u121 Z3136 121),Z7065,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z747,Z4256,Z747,Z747⟩,⟨(R u27 Z1566 27),(R (R Z6004 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2626,(R Z6723 u104 104),Z2626,Z2626⟩,⟨Z3277,(R (R Z7231 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3517,Z7428,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1022,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1022,Z1022⟩,⟨(R u101 Z1941 101),Z6210,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2813,Z6870,Z2813,Z2813⟩⟩,⟨⟨(R Z484 u2 2),Z3746,(R (R (R Z7769 u44 44) u104 104) u108 108),(R Z484 u2 2)⟩,⟨Z1205,Z5066,Z1205,Z1205⟩,⟨(R u101 Z2322 101),(R (R Z6466 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2949 57),(R (R Z7002 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z666,(R (R Z3990 u8 8) u72 72),Z7836,Z666⟩,⟨(R u91 Z1421 91),(R Z5755 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2450,(R (R Z6638 u44 44) u108 108),Z2450,Z2450⟩,⟨(R u94 Z3188 94),(R (R Z7138 u44 44) u108 108),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z771,Z4444,Z771,Z771⟩,⟨Z1615,Z6038,Z1615,Z1615⟩,⟨Z2656,Z6743,Z2656,Z2656⟩,⟨Z3300,(R Z7269 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3574,(R (R Z7469 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u57 Z2080 57),Z6234,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R Z2855 u120 120),Z6892,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3799,Z7786,(R u27 Z518 27)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5165,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2365,Z6484,Z2365,Z2365⟩,⟨(R u121 Z2981 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z699,(R (R Z4024 u8 8) u72 72),Z699,Z699⟩,⟨(R Z1499 u85 85),Z5852,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2499 57),Z6657,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3225,(R (R Z7157 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R Z799 u8 8),Z4548,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1647 94),Z6078,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2694 u120 120),Z6763,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3327,Z7288,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3390,Z7365,(R u65 Z33 65)⟩,⟨(R u18 Z898 18),Z4688,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1814,Z6105,Z1814,Z1814⟩,⟨(R u101 Z2740 101),Z6820,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z349 u72 72),Z3644,(R Z7652 u104 104),(R Z349 u72 72)⟩,⟨(R u21 Z1151 21),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6289,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2878,Z6923,Z2878,Z2878⟩⟩,⟨⟨(R Z588 u44 44),Z3854,(R Z7808 u104 104),(R Z588 u44 44)⟩,⟨(R u27 Z1374 27),(R Z5439 u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2401,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2401,Z2401⟩,⟨(R Z3102 u108 108),Z7041,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z724,Z4156,Z724,Z724⟩,⟨(R u94 Z1548 94),Z5965,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R (R Z2592 u82 82) u98 98),Z6696,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3265,Z7186,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3446,Z7384,(R u65 Z116 65)⟩,⟨(R u18 Z990 18),(R (R Z4744 u8 8) u72 72),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 Z1894 101),Z6172,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2799,(R Z6858 u104 104),Z2799,Z2799⟩⟩,⟨⟨Z455,Z3708,(R (R Z7671 u44 44) u108 108),Z455⟩,⟨Z1183,(R (R Z4901 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u37 Z2291 37),Z6339,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2937 121),Z6943,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z621,Z3882,(R (R Z7824 u44 44) u108 108),Z621⟩,⟨(R u91 Z1392 91),(R Z5582 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2431,(R Z6623 u104 104),Z2431,Z2431⟩,⟨(R u121 Z3143 121),Z7076,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z753,Z4304,Z753,Z753⟩,⟨(R u91 Z1580 91),Z6009,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2639,Z6727,Z2639,Z2639⟩,⟨Z3281,Z7235,Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z181,Z3525,Z7432,Z181⟩,⟨Z1034,(R (R Z4788 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1998 101),Z6218,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2821,Z6874,Z2821,Z2821⟩⟩,⟨⟨Z496,Z3754,(R Z7773 u104 104),Z496⟩,⟨Z1214,Z5093,Z1214,Z1214⟩,⟨Z2333,Z6470,Z2333,Z2333⟩,⟨(R u57 Z2953 57),Z7006,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z671,(R (R Z3998 u8 8) u72 72),Z7840,Z671⟩,⟨(R u91 Z1425 91),(R (R Z5775 u36 36) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2458 u44 44),(R (R Z6642 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3195,(R (R (R Z7145 u44 44) u104 104) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z775,Z4460,Z775,Z775⟩,⟨(R Z1629 u30 30),Z6065,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2665,Z6747,Z2665,Z2665⟩,⟨Z3309,(R (R Z7273 u44 44) u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3589,(R (R Z7473 u44 44) u108 108),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R u18 Z1096 18) 21),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u121 Z2102 121),Z6258,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2861,Z6896,Z2861,Z2861⟩⟩,⟨⟨(R u27 Z532 27),Z3816,Z7790,(R u27 Z532 27)⟩,⟨Z1254,Z5177,Z1254,Z1254⟩,⟨Z2374,(R Z6572 u104 104),Z2374,Z2374⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7022,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u94 Z703 94),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1530 94),(R Z5871 u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u121 Z2529 121),Z6665,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3236,Z7161,Z3236,Z3236⟩⟩,⟨⟨Z804,(R Z4584 u36 36),Z804,Z804⟩,⟨Z1651,Z6084,Z1651,Z1651⟩,⟨(R Z2698 u120 120),(R (R Z6772 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3341,(R (R Z7300 u44 44) u108 108),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7334,(R u65 Z20 65)⟩,⟨Z819,Z4632,Z819,Z819⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6091,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2708 37),Z6777,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z296 u72 72),Z3615,Z7478,(R Z296 u72 72)⟩,⟨(R u21 Z1105 21),(R (R Z4837 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u34 Z2126 34),Z6269,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨Z2866,Z6901,Z2866,Z2866⟩⟩,⟨⟨(R u91 Z550 91),Z3823,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5366,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2379,Z6578,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7027,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z708,(R (R Z4044 u8 8) u72 72),Z708,Z708⟩,⟨(R u94 Z1536 94),(R (R Z5927 u44 44) u108 108),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u34 Z2553 34),Z6673,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3245,Z7167,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3415,(R Z7373 u104 104),(R (R Z87 u82 82) u98 98)⟩,⟨Z936,(R Z4716 u120 120),Z936,Z936⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z6142 u44 44) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2764,Z6825,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z411 1),Z3663,Z7657,(R u1 Z411 1)⟩,⟨(R u21 Z1160 21),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2214,(R Z6320 u104 104),Z2214,Z2214⟩,⟨(R u57 Z2921 57),Z6928,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z596,Z3862,(R Z7813 u104 104),Z596⟩,⟨(R u91 Z1380 91),(R Z5468 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2408 u39 39),(R Z6609 u104 104),(R Z2408 u39 39),(R Z2408 u39 39)⟩,⟨(R u57 Z3111 57),Z7050,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z733,Z4184,Z733,Z733⟩,⟨Z1553,Z5982,Z1553,Z1553⟩,⟨Z2613,Z6706,Z2613,Z2613⟩,⟨Z3270,Z7197,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3472,Z7389,(R u65 Z127 65)⟩,⟨(R u18 Z1002 18),(R (R Z4753 u8 8) u72 72),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1899 101),Z6198,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,(R (R Z6863 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨Z465,Z3721,Z7676,Z465⟩,⟨(R Z1196 u85 85),Z4914,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2307 101),Z6346,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2942 121),(R (R Z6975 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3976 u8 8) u72 72),(R (R Z7829 u44 44) u108 108),(R Z639 u5 5)⟩,⟨(R u27 Z1398 27),(R Z5734 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2437,(R (R Z6631 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3172,(R Z7110 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z759,Z4344,Z759,Z759⟩,⟨(R u91 Z1591 91),Z6018,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2646,Z6732,Z2646,Z2646⟩,⟨Z3289,Z7261,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3551,(R Z7462 u104 104),(R Z189 u72 72)⟩,⟨(R Z1039 u82 82),(R (R Z4799 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z6224,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R Z2831 u39 39),Z6879,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z507,Z3763,(R (R Z7779 u44 44) u108 108),Z507⟩,⟨(R Z1225 u8 8),Z5141,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2345,Z6475,Z2345,Z2345⟩,⟨(R u121 Z2974 121),(R Z7011 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z678,(R (R Z4008 u8 8) u72 72),Z7846,Z678⟩,⟨(R u91 Z1430 91),(R (R Z5784 u36 36) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6647 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u94 Z3200 94),(R Z7150 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z781,Z4520,Z781,Z781⟩,⟨(R u94 Z1635 94),(R Z6070 u104 104),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2681,(R Z6756 u104 104),Z2681,Z2681⟩,⟨(R Z3315 u120 120),Z7278,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,Z7338,(R u65 Z24 65)⟩,⟨Z826,Z4662,Z826,Z826⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6095,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6786 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3632,Z7482,(R (R Z321 u5 5) u8 8)⟩,⟨(R u18 Z1114 18),(R (R Z4853 u8 8) u72 72),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R Z2140 u44 44),Z6277,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2871,(R (R Z6910 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z560,Z3829,(R (R (R Z7801 u44 44) u104 104) u108 108),Z560⟩,⟨(R u18 Z1321 18),(R (R Z5378 u36 36) u120 120),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2383,Z6592,Z2383,Z2383⟩,⟨(R Z3075 u44 44),Z7031,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z712,Z4072,Z712,Z712⟩,⟨(R u94 Z1540 94),Z5954,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z6680,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨Z3257,Z7176,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R (R Z7377 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),Z4726,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),Z6150,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2776 u38 38),Z6850,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z429,Z3670,(R Z7663 u104 104),Z429⟩,⟨(R u21 Z1164 21),(R (R Z4886 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2222,Z6326,Z2222,Z2222⟩,⟨(R u121 Z2930 121),Z6934,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z608,Z3873,(R Z7817 u104 104),Z608⟩,⟨(R u91 Z1384 91),Z5489,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2416,(R Z6616 u104 104),Z2416,Z2416⟩,⟨(R u57 Z3123 57),(R (R Z7061 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z739,Z4242,Z739,Z739⟩,⟨(R u27 Z1560 27),(R Z6000 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2619,Z6715,Z2619,Z2619⟩,⟨Z3274,Z7201,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z149,Z3495,Z7425,Z149⟩,⟨Z1008,(R (R Z4769 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u101 Z1904 101),(R (R Z6205 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2808,(R (R Z6867 u44 44) u108 108),Z2808,Z2808⟩⟩,⟨⟨Z478,Z3742,Z7682,Z478⟩,⟨(R Z1200 u85 85),(R Z5025 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2316 101),Z6459,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2946,Z6979,Z2946,Z2946⟩⟩,⟨⟨Z645,(R (R Z3984 u8 8) u72 72),Z7833,Z645⟩,⟨(R u27 Z1402 27),(R Z5747 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2444,(R (R Z6635 u44 44) u108 108),Z2444,Z2444⟩,⟨(R Z3184 u30 30),Z7114,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z765,(R Z4382 u36 36),Z765,Z765⟩,⟨(R u91 Z1598 91),Z6026,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2651,(R Z6740 u104 104),Z2651,Z2651⟩,⟨Z3294,(R Z7266 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3568,(R Z7466 u104 104),(R Z193 u72 72)⟩,⟨(R u21 Z1051 21),(R (R Z4804 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u57 Z2070 57),Z6229,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2852,Z6883,Z2852,Z2852⟩⟩,⟨⟨Z511,Z3789,Z7783,Z511⟩,⟨Z1232,(R (R Z5153 u36 36) u120 120),Z1232,Z1232⟩,⟨(R Z2353 u38 38),Z6481,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2978 121),(R Z7015 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z686,(R (R Z4016 u8 8) u72 72),Z7851,Z686⟩,⟨(R Z1470 u30 30),(R Z5849 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6652 u44 44) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u94 Z3204 94),(R (R Z7154 u44 44) u108 108),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z790,Z4542,Z790,Z790⟩,⟨(R u94 Z1643 94),(R (R Z6074 u44 44) u108 108),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2688,Z6760,Z2688,Z2688⟩,⟨Z3321,Z7284,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3385,(R Z7362 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z878 u82 82) u85 85),Z4676,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z6101,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u101 Z2732 101),Z6790,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z346,Z3639,Z7486,Z346⟩,⟨(R u94 Z1141 94),(R (R Z4858 u8 8) u72 72),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6285,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2875,Z6915,Z2875,Z2875⟩⟩,⟨⟨Z576,Z3837,(R Z7805 u104 104),Z576⟩,⟨(R Z1357 u82 82),Z5398,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2392,Z6600,Z2392,Z2392⟩,⟨(R Z3099 u108 108),Z7035,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4108 u120 120),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1544 94),Z5962,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R Z2588 u98 98),Z6692,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3262,Z7182,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3441,(R (R Z7381 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),(R (R Z4739 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),Z6162,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2786,Z6855,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z443 65),Z3692,(R (R Z7668 u44 44) u108 108),(R u65 Z443 65)⟩,⟨Z1180,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1180,Z1180⟩,⟨(R u37 Z2284 37),Z6335,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2934 121),Z6940,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z615 u108 108),Z3879,(R (R Z7821 u44 44) u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1389 91),Z5540,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R Z6620 u104 104),Z2427,Z2427⟩,⟨(R u121 Z3137 121),Z7070,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z749,Z4264,Z749,Z749⟩,⟨(R u27 Z1570 27),Z6005,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2627,(R (R Z6724 u44 44) u108 108),Z2627,Z2627⟩,⟨Z3278,Z7232,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3519,Z7429,(R (R Z165 u2 2) u36 36)⟩,⟨Z1025,(R (R Z4782 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1995 101),Z6211,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2815,Z6871,Z2815,Z2815⟩⟩,⟨⟨Z486,Z3749,(R Z7770 u104 104),Z486⟩,⟨Z1206,Z5072,Z1206,Z1206⟩,⟨Z2325,(R (R Z6467 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u57 Z2950 57),Z7003,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z668,(R (R Z3992 u8 8) u72 72),Z7837,Z668⟩,⟨(R u91 Z1422 91),(R (R Z5757 u36 36) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2451,(R (R Z6639 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3192,Z7139,Z3192,Z3192⟩⟩,⟨⟨Z772,Z4448,Z772,Z772⟩,⟨Z1625,Z6041,Z1625,Z1625⟩,⟨Z2658,Z6744,Z2658,Z2658⟩,⟨Z3302,(R Z7270 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z247,Z3575,(R (R Z7470 u44 44) u108 108),Z247⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z4812 u8 8) u72 72),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u57 Z2083 57),Z6236,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z2856 u120 120),(R Z6893 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3810,Z7787,(R u27 Z522 27)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5171,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2367,Z6486,Z2367,Z2367⟩,⟨(R u121 Z2982 121),(R (R Z7019 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u94 Z700 94),(R (R Z4028 u8 8) u72 72),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1527 94),(R Z5865 u120 120),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u121 Z2516 121),Z6658,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3231,Z7158,Z3231,Z3231⟩⟩,⟨⟨(R Z801 u8 8),Z4550,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1648 94),Z6080,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2695 u120 120),Z6764,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3331,Z7290,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3403,Z7367,(R u65 Z34 65)⟩,⟨(R u18 Z901 18),Z4692,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1815,Z6106,Z1815,Z1815⟩,⟨Z2753,(R Z6821 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z350 u72 72),Z3645,(R (R Z7653 u44 44) u108 108),(R Z350 u72 72)⟩,⟨(R u21 Z1152 21),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2170,Z6301,Z2170,Z2170⟩,⟨Z2879,(R Z6924 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R Z589 u44 44),Z3858,(R Z7809 u104 104),(R Z589 u44 44)⟩,⟨(R u27 Z1376 27),(R Z5450 u120 120),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2403 u39 39),(R (R (R Z6604 u44 44) u104 104) u108 108),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R Z3103 u108 108),(R Z7045 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z726,Z4160,Z726,Z726⟩,⟨(R u94 Z1549 94),Z5966,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6697,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3266,Z7190,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3449,Z7385,(R u65 Z117 65)⟩,⟨(R u18 Z992 18),(R (R Z4745 u8 8) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1895 101),Z6173,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2800 u120 120),(R Z6859 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z459,Z3713,(R (R Z7672 u44 44) u108 108),Z459⟩,⟨Z1184,(R (R Z4902 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u37 Z2294 37),Z6340,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2938 121),Z6944,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z628,Z3883,(R (R Z7825 u44 44) u108 108),Z628⟩,⟨(R u91 Z1393 91),(R Z5611 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2432,(R Z6624 u104 104),Z2432,Z2432⟩,⟨(R u121 Z3144 121),Z7078,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z754,Z4308,Z754,Z754⟩,⟨(R u91 Z1584 91),Z6010,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2641,Z6728,Z2641,Z2641⟩,⟨Z3282,Z7236,Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z182,Z3539,Z7433,Z182⟩,⟨Z1035,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1999 101),Z6220,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2824,Z6875,Z2824,Z2824⟩⟩,⟨⟨Z497,Z3756,(R Z7775 u104 104),Z497⟩,⟨Z1216,Z5095,Z1216,Z1216⟩,⟨Z2335,Z6471,Z2335,Z2335⟩,⟨(R u57 Z2954 57),Z7007,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z672,(R (R Z4000 u8 8) u72 72),Z7841,Z672⟩,⟨(R u91 Z1426 91),(R Z5776 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2464,(R (R Z6643 u44 44) u108 108),Z2464,Z2464⟩,⟨Z3196,(R Z7146 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z776,Z4464,Z776,Z776⟩,⟨(R Z1630 u30 30),Z6066,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2670 u36 36),Z6748,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R Z3311 u120 120),(R (R Z7274 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3591,Z7474,(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u21 Z1098 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2106 121),(R Z6261 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2862,Z6897,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z541 91),Z3817,Z7791,(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5191,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2375,(R (R Z6574 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7023,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z704,(R (R (R Z4036 u8 8) u72 72) u120 120),Z704,Z704⟩,⟨(R u94 Z1531 94),Z5882,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2541,Z6666,Z2541,Z2541⟩,⟨Z3237,Z7162,Z3237,Z3237⟩⟩,⟨⟨Z807,Z4592,Z807,Z807⟩,⟨Z1652,Z6086,Z1652,Z1652⟩,⟨(R Z2699 u120 120),Z6773,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3351,Z7301,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39132 ok39132)
