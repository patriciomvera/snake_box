import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s31654 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 7231916398394055458848) (lf 90117)) (node (lf 3154485291) (lf 14362001452) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 9298077849736501100602) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 1044959920871243838) (lf 1958125) (lf 1958125))) (node (node (lf 1646737) (lf 3473791) (lf 8117423173124600873008) (lf 1646737)) (node (lf 1466531) (lf 15033172052) (lf 1466531) (lf 1466531)) (node (lf 51133264076869) (lf 9372081008709192351820) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507057660081) (lf 87970325725196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812127763) (lf 918829990421299246) (lf 1812127763) (lf 1812127763)) (node (lf 1548475) (lf 113255335444524) (lf 1548475) (lf 1548475)) (node (lf 6510321749) (lf 9372063005305799114848) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164280) (lf 103363622961166) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4093911053) (lf 1117005965339246597) (lf 4093911053) (lf 4093911053)) (node (lf 8486466154191170060422) (lf 9298122879135705120814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1022408385213284378) (lf 1892455) (lf 1892455)) (node (lf 3227927) (lf 7969714098252183502870) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3391845) (lf 107762877497376) (lf 1597575)) (node (lf 90673421184014633310388236) (lf 126455514972206) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027448463) (lf 8855401027962940342330) (lf 14027448463) (lf 14027448463)) (node (lf 8389501029) (lf 15235481688) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 12483354682) (lf 8560280143281303289912) (lf 13624369291)) (node (lf 846777896962130068) (lf 131956428636256) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 12618104419007622332438) (lf 9372026966613175435342) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 811059) (lf 7010609501709550452748) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 112155286749191) (lf 1237015) (lf 1237015)) (node (lf 12819341473) (lf 1135024762163740716) (lf 12819341473) (lf 12819341473)) (node (lf 15101255887) (lf 9372081028500401651824) (lf 15101255887) (lf 15101255887)) (node (lf 1040507) (lf 6789095454835348815892) (lf 1040507) (lf 1040507))) (node (node (lf 3422855203) (lf 136348502523988) (lf 3422855203) (lf 3422855203)) (node (lf 14564270279) (lf 9372080992216517935150) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 1022421579755667488) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 8117414151631694954518) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1613957) (lf 3506539) (lf 7231970443788607258660) (lf 1613957)) (node (lf 131403519221903) (lf 17046683702) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 9372080998813587701818) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 5903624713299868942348) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105863934074886) (lf 16107044869) (lf 8560262131081817030716) (lf 9961593105863934074886)) (node (lf 1405154423445192728) (lf 138555109113976) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 66526426882133) (lf 1135033558256894036) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 5903624714399380570126) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825475609) (lf 139646903238710) (lf 3825475609) (lf 3825475609)) (node (lf 13356277955) (lf 1135043453861691436) (lf 13356277955) (lf 13356277955)) (node (lf 15101305049) (lf 15234859020) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544902529086) (lf 8117306064141126238228) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811084653856798556166) (lf 1135030260326170720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 123151745450038) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 1022418281623388198) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277113) (lf 6936696432321592819738) (lf 3277113) (lf 3277113)))) (node (node (node (lf 204817) (lf 3424633) (lf 103365233573926) (lf 204817)) (node (lf 62125695672361) (lf 125358016593996) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609906966728) (lf 9298122895628379537484) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718383) (lf 82472767504396) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 8925921324) (lf 118760409858116) (lf 3288604689)) (node (lf 94905178115550791936065562) (lf 125351036895276) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570696) (lf 9298194958719975735382) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523800679) (lf 7674566188674247294990) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 112155823800325) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 8265060175009817395246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 1022438071625023508) (lf 1892579) (lf 1892579)) (node (lf 3211529) (lf 104463537258516) (lf 3211529) (lf 3211529))) (node (node (lf 3825541157) (lf 1117019160351539302) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114897932) (lf 1144037459110920246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 15235153968) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260743) (lf 104463939911706) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 8560081971703559094304) (lf 286731)) (node (lf 12550791339) (lf 16107044908) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 8412643141396086767674) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958115) (lf 1022431477910601798) (lf 1958115) (lf 1958115))) (node (node (lf 7379454317793767374980) (lf 8925921287) (lf 114361021104176) (lf 7379454317793767374980)) (node (lf 12685090995) (lf 16643981396) (lf 12685090995) (lf 12685090995)) (node (lf 51132995510293) (lf 8412679181188222074958) (lf 51132995510293) (lf 51132995510293)) (node (lf 8892402629997261095088) (lf 7010510422517748121612) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161191059) (lf 95666572001326) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 117653516222508) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 9371981942711529554020) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905775456473) (lf 108861181181966) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6241296397) (lf 117656804573268) (lf 6241296397) (lf 6241296397)) (node (lf 4899528773) (lf 9150593962542034059310) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 1022421579353014298) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 7231871356900223533078) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3359079) (lf 7969930276531855818784) (lf 1335443)) (node (lf 34637904994343) (lf 139649654702126) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893165199) (lf 8486511182484352008250) (lf 13893165199) (lf 13893165199)) (node (lf 8389500973) (lf 15571116136) (lf 8389500973) (lf 8389500973))) (node (node (lf 5167521805) (lf 688133) (lf 7969849227131725791292) (lf 5167521805)) (node (lf 1098981675118133396) (lf 126459138850916) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14564384919) (lf 1026943867054456916) (lf 14564384919) (lf 14564384919)) (node (lf 2007267) (lf 8117423153333391573004) (lf 2007267) (lf 2007267))) (node (node (lf 83573018345606) (lf 113258757996598) (lf 83573018345606) (lf 83573018345606)) (node (lf 12685090993) (lf 1080987063388209196) (lf 12685090993) (lf 12685090993)) (node (lf 2089175) (lf 1022401787203895308) (lf 2089175) (lf 2089175)) (node (lf 14020088513050675347516) (lf 8117261028144852451348) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476983971) (lf 1026938369496236039) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 1080966172666970166) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 1022435873407041568) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 104463671476246) (lf 3359023) (lf 3359023)))) (node (node (node (lf 581639) (lf 3441009) (lf 120957285662756) (lf 581639)) (node (lf 105015105872015) (lf 117660227125306) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461164236816) (lf 963882476215369804) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 6789068428839538032652) (lf 7449927727) (lf 7449927727))) (node (node (lf 927820697673220230) (lf 16643981319) (lf 7969885257028256448574) (lf 927820697673220230)) (node (lf 1515689) (lf 837765192095219756) (lf 1515689) (lf 1515689)) (node (lf 66526963769429) (lf 1144046255204073556) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852564565) (lf 8117234003248553295886) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780631) (lf 927843786745823290) (lf 10805780631) (lf 10805780631)) (node (lf 8338874188302428700867) (lf 963865983540707374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272225) (lf 1022420479036063758) (lf 15101272225) (lf 15101272225)) (node (lf 17114783983) (lf 91269397528596) (lf 17114783983) (lf 17114783983))) (node (node (lf 127005338427555) (lf 1080989263820882020) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663171) (lf 139646433132598) (lf 1663171) (lf 1663171)) (node (lf 132506789404873) (lf 1022425978204897318) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 87971265249306) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014184452) (lf 3219847) (lf 7969876236634862157862) (lf 79791760605869320014184452)) (node (lf 11216124826914660876304) (lf 138552156323916) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906933904) (lf 9298167931624653324364) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856716849) (lf 6789095450437302304780) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715087) (lf 8926167084) (lf 8560226107782356140102) (lf 10805715087)) (node (lf 103916399583387) (lf 963872580610506796) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 9298276023513268551766) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7986798647) (lf 7305649321597894688782) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813709) (lf 1026932874287022156) (lf 2214813709) (lf 2214813709)) (node (lf 1026932878649892996) (lf 8412643134799017001006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 1022405086409916438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 8117504222524730900500) (lf 3326217) (lf 3326217))) (node (node (lf 7046897705) (lf 1144046255673950320) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 1135032458745249846) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052578913616040) (lf 15235219512) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457357) (lf 8560262112390119358490) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 101165807632416) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 11677384750) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 43435743043599) (lf 963872580610719802) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859755) (lf 15235334214) (lf 1859755) (lf 1859755))) (node (node (lf 9597722763) (lf 1105964) (lf 7010609525898806263864) (lf 9597722763)) (node (lf 12013838485) (lf 125358687682646) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726246480931749908) (lf 8855446074954330406990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974965) (lf 7231916387398939181068) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 1116988374025961518) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672815) (lf 136347495596076) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 9372063007504822370404) (lf 15101305037) (lf 15101305037)) (node (lf 136904835801273) (lf 127552879132686) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6509830169) (lf 125353386082388) (lf 6509830169) (lf 6509830169)) (node (lf 5436416069) (lf 8855464071760653877294) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1022438072027676698) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 91269531746326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3539303) (lf 118757993938976) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 688182) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 9371954898024021098554) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177933) (lf 6124958620587021942796) (lf 16175177933) (lf 16175177933))) (node (node (lf 79174300680324) (lf 14362001415) (lf 8117450201319434911804) (lf 79174300680324)) (node (lf 34638441930775) (lf 139653278580836) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 1144037459110920276) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 108861046964236) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 123154362794038) (lf 1253401) (lf 1253401)) (node (lf 855787295642878112) (lf 1035953265466703916) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1843297) (lf 1022418279878557708) (lf 1843297) (lf 1843297)) (node (lf 14020088509751603462204) (lf 6789122476433113088020) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10773096719422698307588) (lf 1117010363385823237) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 1008918473160097846) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 15235022880) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 8117504223624242528278) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1630343) (lf 3359091) (lf 96768163708966) (lf 1630343)) (node (lf 8781505959783715651750) (lf 131953878499386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595473) (lf 1117004865827668044) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 7674512144379207122956) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 16912449543) (lf 118760007204926) (lf 1187857)) (node (lf 16711622825) (lf 1026916379263352876) (lf 16711622825) (lf 16711622825)) (node (lf 103972048106303450790821912) (lf 8412724221582542372950) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980549861) (lf 82472901722126) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393365) (lf 1035930177802911802) (lf 12416393365) (lf 12416393365)) (node (lf 55531042054213) (lf 1144009971319881774) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890896033) (lf 1022401787740766228) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162371) (lf 7969822183543728963604) (lf 3162371) (lf 3162371))) (node (node (lf 1035923583082487942) (lf 1117018059967332359) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132727140421) (lf 1080981565829988406) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803301) (lf 15235072038) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 91269800181786) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3441021) (lf 114360350015526) (lf 1384583)) (node (lf 16174686377) (lf 123159127523406) (lf 16174686377) (lf 16174686377)) (node (lf 5704933395) (lf 9150611993433217990732) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510992432) (lf 84671790792716) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 126452763508780) (lf 127556637229126) (lf 11879456909)) (node (lf 855787295844155546) (lf 1135009369000722476) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810587) (lf 8855464099248444571744) (lf 1810587) (lf 1810587)) (node (lf 16712130775) (lf 91268994875406) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093861909) (lf 1117004866834595916) (lf 4093861909) (lf 4093861909)) (node (lf 98530627489893313900199942) (lf 9371873826633658515502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 1022420479572934678) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244303) (lf 127553281785876) (lf 3244303) (lf 3244303))) (node (node (lf 15637749927) (lf 1144050653720461432) (lf 15637749927) (lf 15637749927)) (node (lf 130306960662733) (lf 1144046255204073526) (lf 130306960662733) (lf 130306960662733)) (node (lf 892971) (lf 1022431477239513148) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 6493992592248802672672) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 8117423164328507850784) (lf 1597573)) (node (lf 33538393350157) (lf 11677630510) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448519) (lf 1135009369000935482) (lf 14027448519) (lf 14027448519)) (node (lf 7584194661) (lf 15235416144) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403045515) (lf 1089590) (lf 104465953177656) (lf 10403045515)) (node (lf 12416491669) (lf 138552827412566) (lf 12416491669) (lf 12416491669)) (node (lf 65426915254295) (lf 9298185947122674466894) (lf 65426915254295) (lf 65426915254295)) (node (lf 974947) (lf 96766418878476) (lf 974947) (lf 974947))) (node (node (lf 5704425491) (lf 1144009971924451374) (lf 5704425491) (lf 5704425491)) (node (lf 140200551866543) (lf 1026938369496236076) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553499295948) (lf 9298276032309361573990) (lf 138553499295948) (lf 138553499295948)) (node (lf 9187586568371679461560) (lf 82473304375316) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15100813457) (lf 131950455947348) (lf 15100813457) (lf 15100813457)) (node (lf 7047094345) (lf 9371981913024715604014) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 1022408385615937568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 8117396137233185439766) (lf 3260711) (lf 3260711)))) (node (node (node (lf 565253) (lf 3342697) (lf 8560036937906308562980) (lf 565253)) (node (lf 105015240155303) (lf 15435874358) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412305) (lf 9371972912422530613306) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399366860) (lf 7674485122781442850828) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1171471) (lf 15301927012) (lf 108864268189756) (lf 1171471)) (node (lf 34638307581975) (lf 139653412798566) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1135032458745249876) (lf 135804116066455) (lf 135804116066455)) (node (lf 1728691) (lf 8560262104693537964044) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 131950455947318) (lf 5972893719) (lf 5972893719)) (node (lf 104465954111648) (lf 1117019159478976556) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332287299617) (lf 1022431474018287628) (lf 53332287299617) (lf 53332287299617)) (node (lf 139104060407996) (lf 7969714097152671875092) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1026913085091496068) (lf 1026943869269082208) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302214667) (lf 1008919572671742006) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642313) (lf 1022425978070679588) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260721) (lf 127553416003606) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598023) (lf 3539315) (lf 101166210285606) (lf 598023)) (node (lf 8781505959233624260750) (lf 113263388508236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 8412679180088710447180) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718439) (lf 6124994649384040972300) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 17046683655) (lf 7969885260326791331908) (lf 5435957263)) (node (lf 34638710399003) (lf 102258474139692) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043081) (lf 9371954913417183887446) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523817079) (lf 7231817309306648477710) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 1144016568860000314) (lf 14564139161) (lf 14564139161)) (node (lf 97926681115941660810297348) (lf 8412553062806469427246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843875) (lf 1022420479438716948) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 7674692292762348781588) (lf 3514795) (lf 3514795))) (node (node (lf 3288670247) (lf 1144039658134208519) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947140) (lf 1035951066443415606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 1022425978875985968) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 7674692296060883664922) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384581) (lf 3359103) (lf 127554489745446) (lf 1384581)) (node (lf 3959873587) (lf 136353267253326) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 9298194953222417596492) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 6936696424625011425292) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 138547525812268) (lf 127557308317776) (lf 14027202705)) (node (lf 4094124077) (lf 1008918473160097836) (lf 4094124077) (lf 4094124077)) (node (lf 120960373571738) (lf 9298194964217533874272) (lf 120960373571738) (lf 120960373571738)) (node (lf 1144050661371723990) (lf 8117360104038119899150) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 6241624091) (lf 113258623828046) (lf 6241624091) (lf 6241624091)) (node (lf 127008023044291) (lf 1144009971320127534) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 1022438071759241238) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277077) (lf 6125039690877872898070) (lf 3277077) (lf 3277077))) (node (node (lf 12416589993) (lf 12482723884) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 7896125300132025040954) (lf 121509793800333) (lf 121509793800333)) (node (lf 811083) (lf 1022438074309378108) (lf 811083) (lf 811083)) (node (lf 3391829) (lf 7010510433512864399392) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 7674638256163890004000) (lf 90119)) (node (lf 3959791659) (lf 15033172012) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 9371864826031473524794) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 15235268670) (lf 1941731) (lf 1941731))) (node (node (lf 1384601) (lf 3506559) (lf 104465416306736) (lf 1384601)) (node (lf 1466515) (lf 15301640276) (lf 1466515) (lf 1466515)) (node (lf 51133264076821) (lf 1008919572671791182) (lf 51133264076821) (lf 51133264076821)) (node (lf 132506789224625) (lf 7231862344203410636812) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 927837185984806917) (lf 10134659219) (lf 10134659219)) (node (lf 16980091067) (lf 963883575726948396) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 9372081019704308629600) (lf 68725987057741) (lf 68725987057741)) (node (lf 13872496543863466033208) (lf 8117423154432903200782) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6241394701) (lf 1117005966212005966) (lf 6241394701) (lf 6241394701)) (node (lf 8486466157489772093574) (lf 9371909855430677545006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 1022413882771505178) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277079) (lf 87970996813846) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3424613) (lf 7674737335355692335136) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 131953073193006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198023) (lf 9298122885732774887482) (lf 13893198023) (lf 13893198023)) (node (lf 7315693645) (lf 1044959922884509788) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 13691314252) (lf 120958627840056) (lf 7453250302387237781643)) (node (lf 1098981675520901284) (lf 136354475212896) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14564384979) (lf 9372081009808703979598) (lf 14564384979) (lf 14564384979)) (node (lf 679987) (lf 7231970430594467725324) (lf 679987) (lf 679987))) (node (node (lf 10256632912558071889926) (lf 112159246352438) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819308721) (lf 1144031961552699436) (lf 12819308721) (lf 12819308721)) (node (lf 17114603735) (lf 1022395190134030348) (lf 17114603735) (lf 17114603735)) (node (lf 1007675) (lf 6936669407425293664276) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 138547391594580) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 102260219002934) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 1022424878290599968) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457325) (lf 103364159832086) (lf 3457325) (lf 3457325)))) (node (node (node (lf 122887) (lf 3285391) (lf 103365099356196) (lf 122887)) (node (lf 105015105904807) (lf 112162668904506) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553310987325458780586000) (lf 8412643151291691417676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210991) (lf 6051198665889813790732) (lf 7584210991) (lf 7584210991))) (node (node (lf 96216999387275) (lf 16107233392) (lf 118759872987196) (lf 96216999387275)) (node (lf 11511308765289750265880) (lf 139654620758136) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 48934106603545) (lf 1144040757645852756) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131093) (lf 6124985643284297842702) (lf 8121131093) (lf 8121131093))) (node (node (lf 5972959257) (lf 139646432886791) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 1144050653250650156) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 1022398488803180558) (lf 15101305041) (lf 15101305041)) (node (lf 1720444884832141374) (lf 90169885884436) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88859811120682653817520134) (lf 1135030260460388448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198019) (lf 131948912214070) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404901) (lf 1022420480646676518) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309881) (lf 7010483408616565243930) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335889) (lf 3449251) (lf 7674701309857208188966) (lf 335889)) (node (lf 62125695672337) (lf 126457528238156) (lf 62125695672337) (lf 62125695672337)) (node (lf 8265082710607389065360) (lf 9371909871923351961676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040714415) (lf 5903651734897633214476) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436088337) (lf 102263507337260) (lf 120959433146436) (lf 5436088337)) (node (lf 94905178124557991190806554) (lf 136347495350316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 9371981935014948159574) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800663) (lf 7969714093854136991758) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627467) (lf 112159112200268) (lf 12550627467) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 9298077843139431333934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1044959918052671508) (lf 1859779) (lf 1859779)) (node (lf 3227913) (lf 8560172037099036901396) (lf 3227913) (lf 3227913))) (node (node (lf 7046766629) (lf 1117019160485757030) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301387) (lf 1035953265466703926) (lf 121510062301387) (lf 121510062301387)) (node (lf 8855486620552901755048) (lf 1022420481854636088) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293511) (lf 7969930273233320935450) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3227993) (lf 96767761055776) (lf 548875)) (node (lf 11745452171) (lf 16643981356) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 8855364999165921312826) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 1022435875957178438) (lf 1958091) (lf 1958091))) (node (node (lf 1006739467) (lf 113258757996549) (lf 118759067680816) (lf 1006739467)) (node (lf 12416606357) (lf 16912449620) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400632900) (lf 9298122896727891165262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919390896) (lf 7969741114352389636108) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403111059) (lf 1026916381478387758) (lf 10403111059) (lf 10403111059)) (node (lf 34638576148527) (lf 123151745450028) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 9298240002412830916708) (lf 6241820749) (lf 6241820749)) (node (lf 136905775325369) (lf 114358739402766) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6241624085) (lf 123154362794068) (lf 6241624085) (lf 6241624085)) (node (lf 5436416071) (lf 9298167915131978907694) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 1022425977399590938) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244321) (lf 7305658333195195957270) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3408231) (lf 8117504229121800667168) (lf 1597587)) (node (lf 26941189316623) (lf 12482723894) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714383) (lf 8855446063959214129210) (lf 16040714383) (lf 16040714383)) (node (lf 7315497005) (lf 5460875833932270125068) (lf 7315497005) (lf 7315497005))) (node (node (lf 5167751181) (lf 1089620) (lf 8117423179721670639676) (lf 5167751181)) (node (lf 1098981675520786580) (lf 131956697071716) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 119311441649815) (lf 1035951066443415636) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 104463000387596) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 5637586949) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685090977) (lf 1117015860944044076) (lf 12685090977) (lf 12685090977)) (node (lf 2089167) (lf 1022405085738827788) (lf 2089167) (lf 2089167)) (node (lf 14020088513050675216444) (lf 84672327663636) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013854883) (lf 1026938371845161046) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 1135009369000722486) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243913) (lf 1022438072430329888) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408175) (lf 7674737329858134196246) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1171591) (lf 3457393) (lf 127554355527716) (lf 1171591)) (node (lf 131404458746023) (lf 123157785346106) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178595533) (lf 1008918473160163404) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735119) (lf 6936642381429482881036) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 16644104312) (lf 108864402407486) (lf 7600842263877932630150)) (node (lf 1515673) (lf 95663149137964) (lf 1515673) (lf 1515673)) (node (lf 66526426865737) (lf 1135043453861691476) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980582645) (lf 81373390077966) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393367) (lf 102263507550266) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 1008901980485500974) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 1022431474152505358) (lf 15101206689) (lf 15101206689)) (node (lf 17114783935) (lf 7969786154746709934100) (lf 17114783935) (lf 17114783935))) (node (node (lf 783718705347707014) (lf 1080989262411497479) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663115) (lf 1008923970718318646) (lf 1663115) (lf 1663115)) (node (lf 132506789404841) (lf 1022435873809694758) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 90170288537626) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1106053) (lf 3375485) (lf 7969885243834116915238) (lf 1106053)) (node (lf 11879702697) (lf 139651667968076) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609772716176) (lf 9371954907919625748556) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722499121) (lf 6936669403027247153164) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879456911) (lf 123154228576300) (lf 114362497499206) (lf 11879456911)) (node (lf 105015911211163) (lf 1008908577555300396) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454455960) (lf 9372062999808240975958) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7986667575) (lf 90169483231246) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093911067) (lf 1035940073541779532) (lf 4093911067) (lf 4093911067)) (node (lf 1630279) (lf 8486430111093989425198) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 1022408384944848918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195149) (lf 114359142055956) (lf 3195149) (lf 3195149))) (node (node (lf 11342766245) (lf 1135043453861691397) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 1144039658134208566) (lf 121510062301381) (lf 121510062301381)) (node (lf 909421) (lf 1022421581634715708) (lf 909421) (lf 909421)) (node (lf 3490125) (lf 118757591285786) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 7674692299359418548256) (lf 1138821)) (node (lf 26941055131685) (lf 102266258800686) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920481182758551622) (lf 1008908577555513402) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1663147) (lf 1022435876628267088) (lf 1663147) (lf 1663147))) (node (node (lf 10403029131) (lf 11678031918) (lf 7969840217733447778360) (lf 10403029131)) (node (lf 12685090981) (lf 126458199326806) (lf 12685090981) (lf 12685090981)) (node (lf 102762974726248130400518164) (lf 9371954909019137376334) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958563) (lf 7674638245168773726220) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 1116988374160179246) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 138546787287084) (lf 12819325103) (lf 12819325103)) (node (lf 16980386013) (lf 9372081021903331885156) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 5903633724897170210836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6509830161) (lf 126452763508820) (lf 6509830161) (lf 6509830161)) (node (lf 5973286981) (lf 9298185929530488422446) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 1044959918455324698) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326245) (lf 96767089967126) (lf 3326245) (lf 3326245)))) (node (node (node (lf 106501) (lf 3178857) (lf 120957017227296) (lf 106501)) (node (lf 91277957943849737030778894) (lf 14362001462) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434573) (lf 8486529196882861523002) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 6493893502061884063756) (lf 16980484325) (lf 16980484325))) (node (node (lf 918813498284261508) (lf 14362402902) (lf 8560172059089269456956) (lf 918813498284261508)) (node (lf 31339772698647) (lf 131956831289446) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 1035953265466703956) (lf 16577650887) (lf 16577650887)) (node (lf 2023603) (lf 7969930265536739541004) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 125353251864630) (lf 1677910037) (lf 1677910037)) (node (lf 104466222612656) (lf 1080989262411497516) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332555800657) (lf 1022420478901846028) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104597410012) (lf 6936696429023057936404) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 88255274378863047984037892) (lf 1117010364258517078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 1135019264605519926) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227529) (lf 1022408385884373028) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178801) (lf 114359276273686) (lf 3178801) (lf 3178801)))) (node (node (node (lf 139271) (lf 3391859) (lf 6936804525309719674918) (lf 139271)) (node (lf 8781442908838841073806) (lf 136351925076026) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 1135019264605585484) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 8117234002149041668108) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 16912539772) (lf 120959030493246) (lf 1140973581)) (node (lf 16711622809) (lf 1116988373152940076) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297584074776) (lf 8486511197877514797142) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072821) (lf 5903651735997144842254) (lf 2072821) (lf 2072821))) (node (node (lf 14563877013) (lf 1080966174076698682) (lf 14563877013) (lf 14563877013)) (node (lf 55531042086981) (lf 837765193840148526) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 1022405086275698708) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 8117396136133673811988) (lf 3195139) (lf 3195139))) (node (node (lf 1035923583015338118) (lf 1135032459349426276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1117010363385823286) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 1022418282294476848) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178821) (lf 7969786158045244817434) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646727) (lf 3473789) (lf 8560262118987189125158) (lf 1646727)) (node (lf 16174686353) (lf 125358150811726) (lf 16174686353) (lf 16174686353)) (node (lf 1761491) (lf 9371972922318135263308) (lf 1761491) (lf 1761491)) (node (lf 111225344864161882050265136) (lf 6125039685380314759180) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14026940557) (lf 131950321729580) (lf 8117540284307098763344) (lf 14026940557)) (node (lf 846779546229620890) (lf 1144016568389681196) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832787611) (lf 9298185957018279116896) (lf 14832787611) (lf 14832787611)) (node (lf 17114783975) (lf 7305703364793423233038) (lf 17114783975) (lf 17114783975))) (node (node (lf 6241345557) (lf 1135019265209892940) (lf 6241345557) (lf 6241345557)) (node (lf 98531217821732469624815622) (lf 1008901980485746734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 1022421579084578838) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260687) (lf 6125012669280108625942) (lf 3260687) (lf 3260687))) (node (node (lf 11879653541) (lf 1144050653854679160) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 1144050653250650166) (lf 121510062301325) (lf 121510062301325)) (node (lf 909411) (lf 972880880249536572) (lf 909411) (lf 909411)) (node (lf 3260753) (lf 6789140497428692369440) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 104464342564896) (lf 1138823)) (node (lf 59927477755949) (lf 117659421818926) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967751) (lf 1144016568389894202) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389533805) (lf 1022438076188426328) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 442375) (lf 107764488110136) (lf 11476787339)) (node (lf 16443187365) (lf 139652339056726) (lf 16443187365) (lf 16443187365)) (node (lf 12618104419557713788998) (lf 9150621001731984375886) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974931) (lf 7969822179145682452492) (lf 974931) (lf 974931))) (node (node (lf 10182981044251920580612) (lf 102263507337270) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139650796044462) (lf 1035945568885194796) (lf 139650796044462) (lf 139650796044462)) (node (lf 1843415) (lf 9372063008604333998182) (lf 1843415) (lf 1843415)) (node (lf 1121531562716496056) (lf 5903651739295679725588) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 123156108083344) (lf 136347495596037) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047159881) (lf 9298239972726016966702) (lf 7047159881) (lf 7047159881)) (node (lf 8781695141208057757862) (lf 1022413883174158368) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 101165136543766) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3359083) (lf 91270471270436) (lf 1155205)) (node (lf 97318524477583) (lf 16107044918) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 9298239979323086733370) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 8117206980551277395980) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 15435874309) (lf 8117504244514963456060) (lf 9961448974183116652550)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1144039658134208596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1108019663920054450) (lf 118756651761676) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214797333) (lf 136348368306230) (lf 2214797333) (lf 2214797333)) (node (lf 103366442483872) (lf 1135033558256893996) (lf 103366442483872) (lf 103366442483872)) (node (lf 1585320401323098192) (lf 1022435872064864268) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1139544861982818492) (lf 8117288049742616723476) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1368103) (lf 1080987063388209157) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1026933971449659446) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 1044959919126413348) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309873) (lf 6125039693076896153626) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139269) (lf 3252619) (lf 7010609516003201613862) (lf 139269)) (node (lf 1450033) (lf 13690896460) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 8486466156383682871372) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911055) (lf 6936651388628737638412) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 17046757502) (lf 108864805060676) (lf 2214731789)) (node (lf 94905178124558541550665770) (lf 112155286749228) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043033) (lf 8486529212276024311894) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147495) (lf 84671925010446) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161576596) (lf 1144016568994218042) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115943860034904068) (lf 8855274920576303972398) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811075) (lf 1022425976996937748) (lf 811075) (lf 811075)) (node (lf 3547567) (lf 8117414150532183326740) (lf 3547567) (lf 3547567))) (node (node (lf 3825541159) (lf 1144039658738401380) (lf 3825541159) (lf 3825541159)) (node (lf 100344237589254090412032012) (lf 1080987063388209206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 1022431476434206768) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 8117414153830718210074) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3383707) (lf 101166881374256) (lf 1646725)) (node (lf 3691405347) (lf 138552290541646) (lf 3691405347) (lf 3691405347)) (node (lf 1728659) (lf 9371981929517390020684) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 7010483400919983849484) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252850316) (lf 139646903238700) (lf 120960775323736) (lf 7674638256168252850316)) (node (lf 68723570860077) (lf 1080976068271767596) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 9371981940512506298464) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 96766553096206) (lf 2039929) (lf 2039929))) (node (node (lf 2214764557) (lf 1026933971449659397) (lf 2214764557) (lf 2214764557)) (node (lf 127008023109831) (lf 8265105211006091182126) (lf 127008023109831) (lf 127008023109831)) (node (lf 8707908163813707907236) (lf 1044959918186889238) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326229) (lf 6789122477532624715798) (lf 3326229) (lf 3326229))) (node (node (lf 15637815465) (lf 13690830892) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 8265060181606887161914) (lf 130305886822541) (lf 130305886822541)) (node (lf 811051) (lf 1044959920737026108) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 7969741125347505913888) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 7969786161343779700768) (lf 155655)) (node (lf 3959808043) (lf 15301640236) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 927843783457488954) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941707) (lf 1022425980218163268) (lf 1941707) (lf 1941707))) (node (node (lf 1646745) (lf 3539327) (lf 107763951239216) (lf 1646745)) (node (lf 12550824099) (lf 15435874388) (lf 12550824099) (lf 12550824099)) (node (lf 64327403610181) (lf 1135020364117213262) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587536) (lf 6494001588452941152268) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403094675) (lf 95663149137925) (lf 10403094675) (lf 10403094675)) (node (lf 16980091067) (lf 1008919572671741996) (lf 16980091067) (lf 16980091067)) (node (lf 6510321741) (lf 9150621013826612281444) (lf 6510321741) (lf 6510321741)) (node (lf 113643491687329514818043960) (lf 104463134605326) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6241624097) (lf 1144027563506122759) (lf 6241624097) (lf 6241624097)) (node (lf 8486466157489704943750) (lf 8412724199592309817390) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 1022418280818081818) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293463) (lf 6125057705276382412822) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3457381) (lf 7969885240535582031904) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 136351119769646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197967) (lf 9371909862027747311674) (lf 13893197967) (lf 13893197967)) (node (lf 7315693613) (lf 14764761180) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 13825064965) (lf 127555697705016) (lf 1155085)) (node (lf 1098981675520901268) (lf 138553498501216) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14564384967) (lf 1135024762163740756) (lf 14564384967) (lf 14564384967)) (node (lf 111830139851395718072385586) (lf 8117414146134136815628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777027746147745798) (lf 113254932594693) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308705) (lf 1026943867054456876) (lf 12819308705) (lf 12819308705)) (node (lf 17114603727) (lf 1022398488668962828) (lf 17114603727) (lf 17114603727)) (node (lf 2072701) (lf 7010456383720266088468) (lf 2072701) (lf 2072701))) (node (node (lf 11476967587) (lf 139646903238740) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1008908577555300406) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1022425977802244128) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506477) (lf 7674701301061115166742) (lf 3506477) (lf 3506477)))) (node (node (node (lf 188423) (lf 3375473) (lf 118758262374436) (lf 188423)) (node (lf 96218744414351) (lf 113262180548666) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901283135817486237712) (lf 9150512914241415659596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735143) (lf 6124985642184786214924) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198697611) (lf 16643981317) (lf 120958896275516) (lf 113811198697611)) (node (lf 11511308765289750265880) (lf 139654889193596) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287348809) (lf 1117024657037197396) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566565) (lf 7010429358823966933006) (lf 8389566565) (lf 8389566565))) (node (node (lf 5973155865) (lf 139647037456438) (lf 5973155865) (lf 5973155865)) (node (lf 14161584323) (lf 1144052852273938476) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 1022405085873045518) (lf 15101304993) (lf 15101304993)) (node (lf 1720444884832075838) (lf 6789149498030877360148) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 88859811120685952419553286) (lf 1035953267547095140) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695947) (lf 136347495596086) (lf 1695947) (lf 1695947)) (node (lf 136904835916005) (lf 1022421580158320678) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359035) (lf 7674566195271317061658) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598033) (lf 3473785) (lf 8117423167627042734118) (lf 598033)) (node (lf 11215841098488869093392) (lf 131955086458956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855378520966094717072) (lf 8412724216084984234060) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9372026984762097385646) (lf 6125012663782550487052) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5436219409) (lf 112159112134700) (lf 127556503011396) (lf 5436219409)) (node (lf 105016045559963) (lf 138546787041324) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570648) (lf 9298239994716249522262) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523800631) (lf 8117288046444081840142) (lf 8523800631) (lf 8523800631))) (node (node (lf 102264984453258) (lf 963882479503720524) (lf 102264984453258) (lf 102264984453258)) (node (lf 1026930679425286276) (lf 9371864819434403758126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 15234924564) (lf 1859747) (lf 1859747)) (node (lf 3260681) (lf 107762072190996) (lf 3260681) (lf 3260681))) (node (node (lf 3825606697) (lf 1144040758250029158) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 1080989262411497526) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150634525732254580904) (lf 1022421581366280248) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 8117504225823265783834) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 7969822190140798730272) (lf 286739)) (node (lf 12550758563) (lf 16912449580) (lf 12550758563) (lf 12550758563)) (node (lf 44535523139599) (lf 9298086856935755857978) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958059) (lf 1022438074980466758) (lf 1958059) (lf 1958059))) (node (node (lf 1812062219) (lf 9060384773) (lf 120958090969136) (lf 1812062219)) (node (lf 12685041829) (lf 17046683732) (lf 12685041829) (lf 12685041829)) (node (lf 102762089264516544363790356) (lf 9371909873022863589454) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367650955440) (lf 8560036924712169029644) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013723795) (lf 1035923580733145134) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705591) (lf 125351037141036) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369941) (lf 9372026978707803340900) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238745) (lf 118756785979406) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6241624077) (lf 125353251864660) (lf 6241624077) (lf 6241624077)) (node (lf 5973286983) (lf 9371954891426951331886) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 1022431474957811738) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277089) (lf 7674593214670058078230) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3424615) (lf 114359947362336) (lf 1597603)) (node (lf 34637904994319) (lf 13690830902) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 9150593969139103825978) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177957) (lf 5534662810227242549260) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 1106004) (lf 8560145037491505184828) (lf 81000834017446539126980612)) (node (lf 31339772796951) (lf 136354743648356) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134471) (lf 1080987063388209236) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 8560172032700990390284) (lf 2007219) (lf 2007219))) (node (node (lf 117657945956486) (lf 8926167094) (lf 117657945956486) (lf 117657945956486)) (node (lf 12685025441) (lf 1135030259721961516) (lf 12685025441) (lf 12685025441)) (node (lf 17114521807) (lf 1022407284762116108) (lf 17114521807) (lf 17114521807)) (node (lf 14020088513050138345532) (lf 6125039689778361270292) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351717) (lf 1035945571099918422) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1144016568389681206) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755017) (lf 1044959918857977888) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440943) (lf 7969885235038023893014) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1237127) (lf 3482023) (lf 8117360117232259432486) (lf 1237127)) (node (lf 131404458745999) (lf 125356808634426) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178595529) (lf 1026932871938080844) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735087) (lf 7010429357724455305228) (lf 8523735087) (lf 8523735087))) (node (node (lf 927837190414786694) (lf 16912449541) (lf 114361960628286) (lf 927837190414786694)) (node (lf 2039993) (lf 963865983540641836) (lf 2039993) (lf 2039993)) (node (lf 66526426865689) (lf 1144050653250650196) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114405) (lf 6051207674188580175886) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563877015) (lf 963872583764852794) (lf 14563877015) (lf 14563877015)) (node (lf 55530505150531) (lf 1026916379263418414) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890961617) (lf 1044959917650018318) (lf 123709890961617) (lf 123709890961617)) (node (lf 17114718399) (lf 8117360107336654782484) (lf 17114718399) (lf 17114718399))) (node (node (lf 8486285992611741450374) (lf 1080989263955099748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 1026938369496236086) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1022438072832983078) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 6789149501329412243482) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187975) (lf 3391869) (lf 108862791794726) (lf 1187975)) (node (lf 11879702673) (lf 13825114190) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 8486529206778466173004) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 7674539165976971395084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 123154362794028) (lf 118760544075846) (lf 14026940559)) (node (lf 855787295844221098) (lf 1026922976333217836) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810643) (lf 9372081014206750490710) (lf 1810643) (lf 1810643)) (node (lf 17114800375) (lf 7305658328797149446158) (lf 17114800375) (lf 17114800375))) (node (node (lf 6241394715) (lf 1080976069681348684) (lf 6241394715) (lf 6241394715)) (node (lf 56630151028807) (lf 9150512897748741242926) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280612) (lf 1022413882503069718) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 118757188632596) (lf 3244301) (lf 3244301))) (node (node (lf 11879653543) (lf 1135043454465704056) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1117019159478976566) (lf 130306155323589) (lf 130306155323589)) (node (lf 893027) (lf 1022424880169648188) (lf 893027) (lf 893027)) (node (lf 3457359) (lf 120956614574106) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 8117414157129253093408) (lf 1204357)) (node (lf 24741897609229) (lf 112161863598126) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 1026922976333430842) (lf 114912858300615) (lf 114912858300615)) (node (lf 1071986468854513834) (lf 1022438075651555408) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 11476770955) (lf 11678048302) (lf 103366441533496) (lf 11476770955)) (node (lf 12685090965) (lf 131955757547606) (lf 12685090965) (lf 12685090965)) (node (lf 1761367) (lf 8855464089352839921742) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 7969786150348663422988) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 1135002772535476270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325179) (lf 139646433132588) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 9298240003512342544486) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933496) (lf 6789077440436839301140) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1297089471455625232) (lf 126452897726548) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047028805) (lf 9371972905825460846638) (lf 7047028805) (lf 7047028805)) (node (lf 135805189808295) (lf 15234973722) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162407) (lf 6936804516513626652694) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3228009) (lf 127554087092256) (lf 172037)) (node (lf 97318524510375) (lf 15033172022) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434569) (lf 8855464078357723643962) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676941) (lf 7010402336126691033100) (lf 15906676941) (lf 15906676941))) (node (node (lf 112159649513604) (lf 15033491552) (lf 107764756545596) (lf 112159649513604)) (node (lf 34638307680279) (lf 136354877866086) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430036119) (lf 1080989262411497556) (lf 14430036119) (lf 14430036119)) (node (lf 1859795) (lf 8117504218126684389388) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 126452763508790) (lf 2214797335) (lf 2214797335)) (node (lf 104466222612640) (lf 1144039658134208556) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332555800609) (lf 1022421578413490188) (lf 53332555800609) (lf 53332555800609)) (node (lf 139104597409980) (lf 7010483405318030360596) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 15369281699) (lf 1135024762768031830) (lf 15369281699) (lf 15369281699)) (node (lf 5167996995) (lf 1144026463994478646) (lf 5167996995) (lf 5167996995)) (node (lf 66527500738633) (lf 1022420480512458788) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211569) (lf 118757322850326) (lf 3211569) (lf 3211569)))) (node (node (node (lf 204807) (lf 3424627) (lf 7674674288259443916838) (lf 204807)) (node (lf 8781505959783715651726) (lf 138550948364346) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579145) (lf 1144026463994544204) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 81373255860236) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731791) (lf 17046683653) (lf 127556100358206) (lf 2214731791)) (node (lf 1531963) (lf 1135002771930857516) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297449857048) (lf 8855446079352376918102) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007269) (lf 6125012664882062114830) (lf 2007269) (lf 2007269))) (node (node (lf 12416458905) (lf 1116994971095728186) (lf 12416458905) (lf 12416458905)) (node (lf 97926090784102505085681668) (lf 7896044228741662457902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013430876934635680) (lf 1022413882368851988) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3416479) (lf 101165002326036) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 1135032459483644004) (lf 1384489) (lf 1384489)) (node (lf 51132727140365) (lf 1135024762163740726) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789388457) (lf 1022420481317765168) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 96767358402586) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187973) (lf 3506557) (lf 118758396592166) (lf 1187973)) (node (lf 1080961229026295952) (lf 126457662455886) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 8855473095452583051340) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 6493974566855176880140) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879587985) (lf 136348368306220) (lf 118761215164496) (lf 11879587985)) (node (lf 855786745484361882) (lf 112155823800364) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728667) (lf 9371972933313251541088) (lf 1728667) (lf 1728667)) (node (lf 17114783959) (lf 7674638246268285353998) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093861901) (lf 1144026464464650316) (lf 4093861901) (lf 4093861901)) (node (lf 98531217821735768226848774) (lf 1080959575597416494) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474179749) (lf 1022425977131155478) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 7010456384819777716246) (lf 3178773) (lf 3178773))) (node (node (lf 12416524453) (lf 11677319212) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 1144052852273938486) (lf 130306155323533) (lf 130306155323533)) (node (lf 909387) (lf 1022435875286089788) (lf 909387) (lf 909387)) (node (lf 3342673) (lf 90170691190816) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 7674728328156437577760) (lf 1204359)) (node (lf 33538124849165) (lf 123156980039726) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858267791) (lf 8265105217603160948794) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 1044959922616074328) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 1105974) (lf 114361557975096) (lf 13624270987)) (node (lf 16443187349) (lf 125359358771296) (lf 16443187349) (lf 16443187349)) (node (lf 12618104419557713788950) (lf 9298194954321929224270) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974899) (lf 8117396131735627300876) (lf 974899) (lf 974899))) (node (node (lf 10268876947) (lf 112155286749189) (lf 10268876947) (lf 10268876947)) (node (lf 12819341497) (lf 1080981565829988396) (lf 12819341497) (lf 12819341497)) (node (lf 1843407) (lf 9372081023002843512934) (lf 1843407) (lf 1843407)) (node (lf 1121530463204868280) (lf 6125012668180596998164) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1335331) (lf 136348368306260) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 9372026949020989390894) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 1022418281220735008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375405) (lf 7010609507207108591638) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3391851) (lf 96768029491236) (lf 1220741)) (node (lf 131403519221927) (lf 16643981366) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395921) (lf 9372026955618059157562) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211047) (lf 78074720927756) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593089371192508422) (lf 15435874311) (lf 114361826410556) (lf 9961593089371192508422)) (node (lf 66524279136297) (lf 138554572243056) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 1080990361923141716) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 120955675049996) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 138547391594550) (lf 3825410069) (lf 3825410069)) (node (lf 1597507) (lf 1144040757645852716) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098144) (lf 1022438071088152588) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 2089087) (lf 87970862596116) (lf 2089087) (lf 2089087))) (node (node (lf 56628540203047) (lf 1080987064797626464) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 1117005965339246646) (lf 13758980291) (lf 13758980291)) (node (lf 108807456308923179341512744) (lf 15235055652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178809) (lf 6493974574551758274586) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335877) (lf 3375481) (lf 7969840207837843128358) (lf 335877)) (node (lf 26941189365801) (lf 117661435084876) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353737) (lf 8855401037858544992332) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911023) (lf 7010438364923710062604) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 95666437472300) (lf 8117504248913009967172) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 5637586988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930377) (lf 9298185951520720978006) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147479) (lf 6125039686479826386958) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 927853678659469317) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 9297996778346138517550) (lf 125907840311491) (lf 125907840311491)) (node (lf 811043) (lf 1022431474555158548) (lf 811043) (lf 811043)) (node (lf 3383707) (lf 103364025614356) (lf 3383707) (lf 3383707))) (node (node (lf 7046766631) (lf 1080990363332509798) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947084) (lf 1117015860944044086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 1022435874480783408) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 103364428267546) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3408255) (lf 7231970450385677025328) (lf 1253521)) (node (lf 3691405331) (lf 139651802185806) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369477) (lf 9372026965513663807564) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856721) (lf 7674566187574735667212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 95666437537838) (lf 127557845188696) (lf 1543675923)) (node (lf 8389107771) (lf 1117004865827602476) (lf 8389107771) (lf 8389107771)) (node (lf 53332555767885) (lf 9298240000213807661152) (lf 53332555767885) (lf 53332555767885)) (node (lf 66527500640313) (lf 101164599672846) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4093911061) (lf 1026933971449659399) (lf 4093911061) (lf 4093911061)) (node (lf 7896134315035445444742) (lf 8412679163596036030510) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003056068993060733092) (lf 15234940950) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162391) (lf 7010483406417541988374) (lf 3162391) (lf 3162391))) (node (node (lf 15637881001) (lf 13825065004) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 8412634134196832010298) (lf 130306960629901) (lf 130306960629901)) (node (lf 614443) (lf 15235252284) (lf 614443) (lf 614443)) (node (lf 3473749) (lf 91270202834976) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155659) (lf 3490135) (lf 8117360113933724549152) (lf 155659)) (node (lf 11745452195) (lf 15435874348) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 8265069188806141919290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 15235317828) (lf 1941675) (lf 1941675))) (node (node (lf 1646761) (lf 9060139013) (lf 108863462883376) (lf 1646761)) (node (lf 12550824083) (lf 16107044948) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1144027563506171982) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587504) (lf 6936723446222775697420) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 95666437783598) (lf 12013707411) (lf 12013707411)) (node (lf 2072765) (lf 1117005965339246636) (lf 2072765) (lf 2072765)) (node (lf 8389402717) (lf 9298194966416557129828) (lf 8389402717) (lf 8389402717)) (node (lf 13872496542763149099064) (lf 107761669537806) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4093812749) (lf 117656670355540) (lf 4093812749) (lf 4093812749)) (node (lf 1646665) (lf 8855446057362144362542) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 1022420479841370138) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326231) (lf 6936723451720333836310) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3506533) (lf 108862389141536) (lf 1597579)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 8412724206189379584058) (lf 16040714439) (lf 16040714439)) (node (lf 8389501005) (lf 15235514460) (lf 8389501005) (lf 8389501005))) (node (node (lf 3020005387) (lf 13825531982) (lf 7231979464182001549372) (lf 3020005387)) (node (lf 1098979476094877844) (lf 139653010145376) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 16577667287) (lf 1144031961552699476) (lf 16577667287) (lf 16577667287)) (node (lf 2023669) (lf 103363488743436) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 113258623778870) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819243169) (lf 1035951066443415596) (lf 12819243169) (lf 12819243169)) (node (lf 1761487) (lf 1022399588180606988) (lf 1761487) (lf 1761487)) (node (lf 14020088513050675347548) (lf 7674539170375017906196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013838499) (lf 139647037456468) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 1026922976333217846) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498665) (lf 1022431475360464928) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522861) (lf 8117423158830949711894) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3408241) (lf 8560280132286187012132) (lf 319495)) (node (lf 105015105904783) (lf 12482936890) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461298454544) (lf 9371873843126332932172) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 6493920523659648335884) (lf 7449927759) (lf 7449927759))) (node (node (lf 783705509597364358) (lf 16644087928) (lf 127555966140476) (lf 783705509597364358)) (node (lf 1405189058262794264) (lf 95661135872044) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526963769431) (lf 1135039055815114836) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566549) (lf 7231790287708884205582) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893333) (lf 918836587491065914) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 95663149203502) (lf 13624729795) (lf 13624729795)) (node (lf 15101272273) (lf 1022413881966198798) (lf 15101272273) (lf 15101272273)) (node (lf 14093884496544902529086) (lf 7010510426915794632724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 96218610196643) (lf 1035953267681312868) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893197963) (lf 138546787287094) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 1022424878693253158) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 8117288053041151606810) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598057) (lf 3187075) (lf 104464745218086) (lf 598057)) (node (lf 11216124826914795094032) (lf 136353133035596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609906966672) (lf 8855446073854818779212) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 6493947545257412608012) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 113254932512773) (lf 8117504250012521594950) (lf 9731956877)) (node (lf 103916399648923) (lf 139646432886828) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117012018962432152) (lf 9372026971011221946454) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986798679) (lf 87970459942926) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813717) (lf 1026932874152804428) (lf 2214813717) (lf 2214813717)) (node (lf 1026932878448541828) (lf 8265069182209072152622) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 1022401787874983958) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449))) (node (node (lf 7046832169) (lf 1135039056419192944) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 1117018059967332406) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579047833768) (lf 1022435875017654328) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440973) (lf 114359544709146) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548883) (lf 3342681) (lf 8117396142730743578656) (lf 548883)) (node (lf 12550758539) (lf 17046683692) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 9371873833230728282170) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859787) (lf 1044959921408114758) (lf 1859787) (lf 1859787))) (node (node (lf 5033287691) (lf 360453) (lf 127555160834096) (lf 5033287691)) (node (lf 12685041813) (lf 123159664394326) (lf 12685041813) (lf 12685041813)) (node (lf 102762974726248130400632852) (lf 8412724217184495861838) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085497268139327664) (lf 91268860657676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161207443) (lf 1080959577006932014) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705583) (lf 131948912214060) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369933) (lf 9298276031209849946212) (lf 8389369933) (lf 8389369933)) (node (lf 136905641107641) (lf 120955809267726) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1318945) (lf 125351037140999) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 8486529190285791756334) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288199) (lf 1022435873004388378) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227941) (lf 8117315072439892623382) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 8560262115688654241824) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 13825065014) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 9298167921729048674362) (lf 1712209) (lf 1712209)) (node (lf 16980517101) (lf 5903597691702104670220) (lf 16980517101) (lf 16980517101))) (node (node (lf 112709673787531) (lf 14362001413) (lf 104466221613116) (lf 112709673787531)) (node (lf 34638441930791) (lf 138553766936676) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134423) (lf 1135030259721961556) (lf 14430134423) (lf 14430134423)) (node (lf 2023651) (lf 107761535320076) (lf 2023651) (lf 2023651))) (node (node (lf 117657878806662) (lf 117656670355510) (lf 117657878806662) (lf 117657878806662)) (node (lf 12416589985) (lf 1144037459110920236) (lf 12416589985) (lf 12416589985)) (node (lf 139653010866382) (lf 1022408384273760268) (lf 139653010866382) (lf 139653010866382)) (node (lf 114852565098911132447113276) (lf 6493974571253223391252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528357404707) (lf 1080981567373705302) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638143177) (lf 963882476215304246) (lf 15638143177) (lf 15638143177)) (node (lf 66527500754985) (lf 10738229280) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 108861718052886) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1368199) (lf 3539313) (lf 8560081975002093977638) (lf 1368199)) (node (lf 7010555477762724118670) (lf 126456320278586) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353743) (lf 1035940071327039564) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 7231790286609372577804) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837190347636870) (lf 16912523388) (lf 8560262132181328658494) (lf 927837190347636870)) (node (lf 16711622809) (lf 1008901980485435436) (lf 16711622809) (lf 16711622809)) (node (lf 103971162662587912732344344) (lf 1144052852273938516) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2040053) (lf 7305586271203111387150) (lf 2040053) (lf 2040053))) (node (node (lf 10805780629) (lf 1026922978548154426) (lf 10805780629) (lf 10805780629)) (node (lf 55531042021443) (lf 1135002771930923054) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 15234875406) (lf 123709890961569) (lf 123709890961569)) (node (lf 140204243271870) (lf 96766955749396) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1035920284480454790) (lf 1117018060839911524) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132458688581) (lf 1035945568885194806) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835915945) (lf 1044959919260631078) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 7010510430214329516058) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 3416479) (lf 7969930279830390702118) (lf 1253511)) (node (lf 16174686383) (lf 117661569302606) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 8855464088253328293964) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 8117261023746805940236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 125353251864620) (lf 120959567364166) (lf 10805715085)) (node (lf 855787295844221082) (lf 1116994970222805036) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810635) (lf 8486529217773582450784) (lf 1810635) (lf 1810635)) (node (lf 16712130791) (lf 8117315068041846112270) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111373) (lf 1117004866700378188) (lf 1812111373) (lf 1812111373)) (node (lf 56630687948871) (lf 9298086850338686091310) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 1022418280549646358) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162383) (lf 120956211920916) (lf 3162383) (lf 3162383))) (node (node (lf 12416524455) (lf 1144050653250650117) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1144040757645852726) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 1022425979681292348) (lf 893003) (lf 893003)) (node (lf 3178833) (lf 127553684439066) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 103364830920736) (lf 1335429)) (node (lf 26941055082509) (lf 113261375242286) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 1080966172667183162) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 1044959922079203408) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 442373) (lf 7674701319752812838968) (lf 13624254603)) (node (lf 16443220153) (lf 136353804124246) (lf 16443220153) (lf 16443220153)) (node (lf 48934106488855) (lf 9150611994532729618510) (lf 48934106488855) (lf 48934106488855)) (node (lf 958515) (lf 8117360102938608271372) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 1144009971790233646) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 1008923970718318636) (lf 17114325167) (lf 17114325167)) (node (lf 139103322218701) (lf 9372026979807314968678) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521802424) (lf 7969669061156398088212) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15100813465) (lf 131950321729620) (lf 15100813465) (lf 15100813465)) (node (lf 5973352521) (lf 9298194936729743179822) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 1022407286104293408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 7674674279463350894614) (lf 3227943) (lf 3227943)))) (node (node (node (lf 303109) (lf 3309929) (lf 7969741127546529169444) (lf 303109)) (node (lf 97318524510351) (lf 15301640246) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 9298185936127558189114) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484301) (lf 7305550241306580729868) (lf 16980484301) (lf 16980484301))) (node (node (lf 112159850864772) (lf 15301640197) (lf 8117459208518689669180) (lf 112159850864772)) (node (lf 30239992635415) (lf 138553901154406) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 1117018059967332436) (lf 16577650839) (lf 16577650839)) (node (lf 1859763) (lf 114358605185036) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 131950321729590) (lf 3825410071) (lf 3825410071)) (node (lf 104466222547104) (lf 1080990361923141676) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332555735073) (lf 1022425976460066828) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104597278908) (lf 7674566191972782178324) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 15369314469) (lf 1144031961552699399) (lf 15369314469) (lf 15369314469)) (node (lf 5167996939) (lf 963883575726948406) (lf 5167996939) (lf 5167996939)) (node (lf 66527500738601) (lf 1022424878559035428) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244337) (lf 120956346138646) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335879) (lf 3506547) (lf 8117396146029278461990) (lf 335879)) (node (lf 8781505959783715618958) (lf 139650460008506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353741) (lf 8265105227498765598796) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194287) (lf 5682272791614206427148) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 17046741118) (lf 7674737355146901635140) (lf 3288473615)) (node (lf 34638710399027) (lf 1144009971319816236) (lf 34638710399027) (lf 34638710399027)) (node (lf 136904298930391) (lf 9298167937122211463254) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 7010456380421731205134) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 1135009369605242938) (lf 14563942553) (lf 14563942553)) (node (lf 97926681079912863791333380) (lf 8264979110216524578862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 1022418280415428628) (lf 827491) (lf 827491)) (node (lf 3482023) (lf 7010609506107596963860) (lf 3482023) (lf 3482023))) (node (node (lf 2751782949) (lf 1144039658604183652) (lf 2751782949) (lf 2751782949)) (node (lf 51132458639373) (lf 1144031961552699446) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899593) (lf 1022424879364341808) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 101165404979226) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253509) (lf 3539325) (lf 120957419880486) (lf 1253509)) (node (lf 1466419) (lf 131955220676686) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 9150621000632472748108) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 6789122472035066576908) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 138547391594540) (lf 120960238452816) (lf 14027071633)) (node (lf 1548349) (lf 963882476215304236) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 8855473106447699329120) (lf 1663131) (lf 1663131)) (node (lf 16577781975) (lf 7969786151448175050766) (lf 16577781975) (lf 16577781975))) (node (node (lf 6241345549) (lf 113255335444485) (lf 6241345549) (lf 6241345549)) (node (lf 127007486189767) (lf 1135002771931168814) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041039229124) (lf 1022431474689376278) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195157) (lf 84672461881366) (lf 3195157) (lf 3195157))) (node (node (lf 15637749925) (lf 442412) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 7600977394952135344186) (lf 130306960629957) (lf 130306960629957)) (node (lf 909355) (lf 990895278759051324) (lf 909355) (lf 909355)) (node (lf 3375445) (lf 6789149504627947126816) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 7969876233336327274528) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 125356003328046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040730831) (lf 8412679170193105797178) (lf 16040730831) (lf 16040730831)) (node (lf 7584194605) (lf 14496325720) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476885643) (lf 12483338298) (lf 118759604551736) (lf 11476885643)) (node (lf 12684927125) (lf 126458870415456) (lf 12684927125) (lf 12684927125)) (node (lf 103367511405016791359471638) (lf 9371981930616901648462) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811091) (lf 101164465455116) (lf 811091) (lf 811091))) (node (node (lf 83572884127876) (lf 112159112134710) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819341489) (lf 1117010363385823276) (lf 12819341489) (lf 12819341489)) (node (lf 2089185) (lf 9298276037806919712880) (lf 2089185) (lf 2089185)) (node (lf 1024123) (lf 6493947549655459119124) (lf 1024123) (lf 1024123))) (node (node (lf 2617548835) (lf 136347495596039) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 9372062977818008420398) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 1022420480244023328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391789) (lf 7969840199041750106134) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1351813) (lf 3457387) (lf 8117396144929766834212) (lf 1351813)) (node (lf 105015240155279) (lf 16912449590) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 9298276008120105762874) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523751535) (lf 5682263784414951669772) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723237347941498886) (lf 15436144742) (lf 8117540273311982485564) (lf 81605370723237347941498886)) (node (lf 66524279136281) (lf 139654083887216) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348821) (lf 1117019159478976596) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389599349) (lf 127552744914956) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893717) (lf 139646432886789) (lf 5972893717) (lf 5972893717)) (node (lf 4765294659) (lf 1144046255204073516) (lf 4765294659) (lf 4765294659)) (node (lf 12986944727638820388896) (lf 1044959917515800588) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1720444884832141422) (lf 7231862348601457147924) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88858040197222780681601030) (lf 1080987063388209159) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679563) (lf 1144027563506122806) (lf 1679563) (lf 1679563)) (node (lf 108807751456828358694338600) (lf 1022413883576811558) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227961) (lf 6789122479731647971354) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598021) (lf 3408249) (lf 8117414160427787976742) (lf 598021)) (node (lf 62125695688749) (lf 123158993305676) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353681) (lf 9150548943038434689100) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 7969669056758351577100) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 95666571690028) (lf 114362363281476) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 117653515976748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930329) (lf 9371972927815693402198) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147447) (lf 6493974567954688507918) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644171) (lf 927853682484691020) (lf 3959644171) (lf 3959644171)) (node (lf 125907840344261) (lf 9371783754641110941742) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 1022435872601735188) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 8117423157731438084116) (lf 3178761) (lf 3178761))) (node (node (lf 3288670245) (lf 1080990363466727526) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939107644646129676) (lf 1135030259721961526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 1044959919931719728) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211591) (lf 8117423161029972967450) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3441023) (lf 103365904662576) (lf 1384593)) (node (lf 1532083) (lf 14362001492) (lf 1532083) (lf 1532083)) (node (lf 48933972369429) (lf 9298276018015710412876) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856689) (lf 8117288045344570212364) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 837765197128482862) (lf 127558113624156) (lf 1812111379)) (node (lf 8389107757) (lf 1135019264605519916) (lf 8389107757) (lf 8389107757)) (node (lf 68725987057749) (lf 9372026976508780085344) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872496543863466164312) (lf 8117414147233648443406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6241394709) (lf 1080977167783411717) (lf 6241394709) (lf 6241394709)) (node (lf 8486430125394151096454) (lf 8855401021365870575662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 1022405086678351898) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211543) (lf 7305631311597431685142) (lf 3211543) (lf 3211543))) (node (node (lf 1400875) (lf 688172) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 8855355991966666555450) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133264657432618) (lf 972881979761164350) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490133) (lf 6789194540624220913696) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p31654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ea41ec50d12590ec6314871f007601044a788ff123625442ab86c5040206f432486e90b0e20a4415887b10de207c435883d076215aa90ec8f111c2237447185590c921ba40de820524390f3e187923887631cbc2ff84fb07620f3c2038946a39314fc436d1c910d948ee0de8586a47319348e6c71f239948de4a3850912951d763ae87c490f321ec43c9198a46b1b3c13f920ca46745d411852318d8a48be31087298e3e1ca27e6c5611f993fde37692148f4721343d14fbd8076010422b84089f7705bc6bf4f2d9f7a3cbc0b78e748e571c7c3954e739f7639cc0b78f2c9f9b171c37792129e8b3f347a281671fed48b612d8230a4573cf4914ce8102de3f22913c5c7244b194434351cd8e5245b68b691cc8fdb21343f64fc1a44639e40b78fc0a447059c0bd8e6aa35b46b43e2520d807a00fc90652218e46081418582daa43f22148cc521d8b0e47c416d521b8c1a1a2a90cc7af0f95485e0eb8dcea42b194c3a752138ca21662908c65704de1a1a907c55f0d9a17442bb520d859a0a9a412c84d104902f602180bc8f1b1e340ca520b8c8a1612904c447032a1fcc421878c8ec7216c3b18068a40f111c8f2d1e500d14816411886310e147ce0ca91f309a5480e404877d90ce1df2900c4df011147ae0aa91eaa3ff0adc429c86f10a61a923bbc8690eed47f607e8124a3f7053409451f98f7e1eda8fbc4df23eb117c044485590c62154352480b90b6202a3b7c8670edd47ce405885b0f1547c68e787ca900b1b9c24d88050b091dae434876aa3df0acc8b351ed82ae47ae07a8088a3d30d2c24551e78fee123a26ac4d5055701a4155880ca3cb1d8c42d87f0a3c70ca4343478f90b61e3a4edc9d713b602228f0c0ed0111477e0ac8088a3bb09cc1388088a3b7195c12a51958cc246528ecc6f30cb21d3a8ebc723061a206a8d9d1b30e9d200e4318802a3ab05640fc91d381f202228e8c7d10f99473e426882ea2e31c8c1869170a39b21e43e287418e421d0434e82daa39744b44355129860644a28e4c86f102945ae2ac916aa38f1b84322873ea38b03ac06451c38c1e1ad427c51c186de16128dfc62f0e6944ae282862b015644aa792c16d02fe3c928dec0ab06a60f7a8ddc44b085946e61d48088a31b10bc2d08684a20744041799103050a4632894c7370e721ab489451b7855601a2880c613041a083c88047bf90b61efa3e1c8110f851d763ae879ca36b18c434251b38d660bb28d8c63f0e7d46be32b868a907f20fc2ff47558eaa21b28d6c75d10d61ca28d5c20906260bc28d4c2090c291d163908744a34f083c0b182f2a34b0204042819aa347192c3a2481b8dca1d0a3acc75910351d960348765058d4686085812ea2f718fc8bd517f897e1272272c62922fd1386270808509c9467e32687210dca0c443a043c3878e0f0c017519d8e421c9c8cdc75723331c8437086450e8116262ac8588a32f158432d837b0dee167a398c6270d8e1cc28cac3190e9d464e0f881eb0af146462b08565039920ee3ae883b0bfd463e39785ff10d621ec41d518d850e0f2c1e4802ea31720b443f51898ac6159401751878dc61cfa8c2c8730fd321343f451838a2e18dc39c51818c3e10cc1d980ab07b945fe396886b22fb1d7443c873ea2f71b9439f51798ce245de436886f108d1f1e88288448f53187c8b986710f5221ec42247b18c7e1eae39087408eaf45b443c44118ab21f1c3e587550eae1eac415883f0466162420885fe8eb71d6c3d851758f5a20b6431882ca2e7080412f8230a217442c2ff516b86de1622402c82f109a20123a3c74722d608c28b8c27905b50b8e102827905c545be237849a8e7f1c8439f516d90f621aa3d7c84d0f5d45ae3d7884d110145a60e5865d039d459e16280690ecb1f04155c8430ec90a8615086ad0555041e08481070d75459613f82eca2c7128c25386baa04b408c812838b2051408e1c683972045458601e8151011145462c883a322a1457e0d181b8a2bb157c2b18362a2b718d431885e28847108c1a3837c95a7108c5695151809e45428acc1e50581455e0b282eb22ab13dc30a5153877e18528a8c1cf005a0e02256c4b3095a1aea8a7c39f083211a28a6c051074602228a5d0350cda40b28a4c5610de61aea172c2e502c902c601d80b0a28b013c8a2514783d6013c0d181ce847308e48a15145839e005c0445143809e07b40e847dd90ce1f728a0c6ed227944fe2298088a27b198418b874ea27718cc3688734a2730b441698088a26f0eb40445135a26a1cbc435875d0f8a214416d85fb0d4944d62f685f10d4a0b6c42a88630f9144ce03e84e2a2631fac2ff8759108144be1e4837ea25b21ec3e24467a23214ea230c4610102119a895c43107660f72888c62b222144a630382eca24f09fc1545125897e14ea891c55f0aed44863c0885b0ee1447e1df84f8a23b0b34152511b874e1c4a88cd1051025444e1ae802e85bf1c84889875d10d60b7c3e3875510fa1d0c3a286910bd61ca216fc2dd0d2e0b7a88bc87d222b21bc3e351138e421f1443c82dd0d3a1d0a888c0ab04490b7e16f85f10e51443e3b788670fdd4436390864d04021d042ff887d221721bc41e51098d7e189c394510784f20b82882c87b10f1440e27c86b905e5440627c847908f600ba569c34707091786102820315a5177e2ef80870bc1) (ReplayFast.packedGroup 6 0xdf290ed21d10e91ff631184bf0d9211bc27e835309160f643f487fc8a2f145c93552a78cb21bcc1d083af0b2d4a960ef87ba8187082c0618254a54704a425d52a1862e476294fd02d204e103c773529d83e2072a94dc3550f9e01a294cc4c109354a5e31986d10e654a5642d842ca527215c37f9291903a2172947d031204e125c7c145778bae15da946c63506be448a945c2bb054549be319926ea513026406352878d96482c1d78716a50b1d5442f518f8766463a941c19922714a0636085a50e0149fe12a8257040e073a93ec20905d949ee04c80cea4f340d481886fd20211eee3b087bb04cd49de2d291eb8c4647aa93ac6290e5d49ce3199122a4e31df43a9526f8da2448a936c5130e6549ae31b8732a4d3026406452678dce2204933887e84db09b41358088a4cf473c40188430936168425e871aa4cb15ac931c48b0ffe209a930c6270e4d497e31b85150e65497637a913ca4ab18dc39a522f81ee066a911c4a509d148763ac853aa24b13fc892518f8e3e081417e918ea4171b2c38a51fd83f6178a8fbc6c309921bfa134c7610f7609a28f5c3530ad54706310872ea2e7131c37f513583f6179a885c0eb0199441e100883e90f741d42c190ec90df0d041c04869a21620aa433c4c10dfd218e417921c8823193c20847478e421d1a272c71f09c9218638f913490b7012c92a48058ab2201242cc45d23ed1ea612f87a88aef157c2bb48578dce4702428c17f245d21360be9222909701148fe48438ab2482a420c1f923d520d6321917285c70c2c171481b8e42206a172c09305c915ae2ab856a8b0b15642c241b3806e06ca0d8c03703610d5e01c835686ab00e41aa435980720d62056c0330159049e0228126824b01140924123808a048a08dc035023502ee02180ba817f010c05f40c1808603020e0c0470381070e02381c2837f011c0df435b80720d6a0e2c047038920a6391910686e701241b9437180920dc21bac04906e91d0e39087428b0f15642c3479f90de1e7a3fcc86f0ff1208643788208ecf21ec3b3481d90f620a23ecc8430fb11e6642187988f73210c3dc477390861dca3f9c8430fe51f8642187e08faf216c41a47d190b61f5a3cbc85b0f2d1e0642d87808f4f1f443d34807903a201a3ffc81d0ffd1fae40e87ea907f213441f4839909a212a411c86310c11fee43187fa8fb7218c41147cf8f9e1f6a41bc7cf1071203e3e7880e8feb1f3c3fa47e58f9e1f92408c811106d1eee40887ba8f3720443cd479190221e42008c86900211f5643487d48ea3219c3a8479590ce1e52352c8590d491da642b86a48ecf214435245ff908217fa034c76900d11d863b380688ebf1d8403447538ebe01a2008c75300211f363e687d1110a1eaa8d1c72123450b6e39182da85bb1c8c16e42e18e460b82393c71f0e4d1cbe38f872e8e5b1c7c39651098e3e44222b6c5570ad915be2ab856e882b014420a524b8096492a8fdc04d23f54836367920ca38b012c8e252138ac2484a90fc631243d3ef63188fbca2d3013c8b4525b81e202c28c9c55f2325468602691a0a30f192c8c34ad380a22b4a211c0510845457e0f5915ea2a307c48a85259812602c20e5c04f0395073602781cc839f013c0e741d3809e074a1c0c05107010e16028838486ff01441bf437d80a20df21c1c0510705074602781d0837300fc0dc40b5807602d21a4c5630691047e01e811e8197012c06540cf8096033a2cfc5610b3d04ae026812a825f0134097412d809a04b2066c04b0199031e02580c68193012c06440b3807602ca05bc03b016d04a602681288af3157c2bc457d8abe15f22cec5610b39166e2b0859a8b3315842cc45978ac2165a1b1c04106c50d86020836086cf01041b3436580820d921b4c04106d115ee2af857a8aff157c2bf44178096105a907c62d241d46460279190a2bb01048ae5257878a18523a8c75100214956063809b24a7027430a5251a0f219b4838512fa11e422c37e907a88ef1aec08a912e88eb11d423b802ea49f405c85e8539218544be308860f0146462220bc0ed082e492a20ac415225d493635486af0e25492e04e80c8a493012c0278252a48f1b342e88712a48b155c2ac8d06a2373c1411590668aef1b3488d8576a4833f540b48e98972f3d540b38fd68e3b19343228b968e371c6c353871c9d533aa47af817b2031480626e9200a45f059c0bd8e6e9cf739ec79a818920313b4e7698e2f02de3b0290fc65508961a2a1d8c03f007a0ec48d6c2f70f8b0b3415043b180f601e403a8077076248442e387c52282233c020920f245e46b44a78933138a275c101830d22e21f343e8921ea35b18a48a092410406235c8d69171113146b6362871f2359490e28689a4a48301ec03c807500ee1f1444f523f8aa6066a917c041241e23c447188ef11f62384362922ea47b13ec27c5235a20a207a917c30d23360104907922f11dd1f16137865704120c4c8a282508763233c020920f007a01ac00b803f00f248d436782cd241a0a8413b86b303960bdc38a8fcd0b421f141848ff7105e0ec491d88fd061a245a91dc30f06162502417c8e111ba0c2c47147c58e3e487431483b104060b6c3e287cb10f62134435882f2476242c362872f0a1a241a91dd23b1266271491cc559247148ee38f85570d8a1cbc41e92390a1a264a91cc6490dd2)) (q (ReplayFast.packedGroup 6 0x52c9e649d19e1a011c77880491e1221bc783944b228e4544775857d1e2215a44c789a909822742a25d1512896052c38d544b82564544014871b289307bc0e753898206051c09545938b2216543894423808e3bc40248f091a9e14c429c8f0b073e10649c484b508460e0c015802d0b22164c095808300fa072c8a784630c621a1c11a94389d0f07b40fd859c9cb73a1c15c8e5aa88f0a1410682eca88b167c94e8596a88715fc0fb9122a5e7058c97953e98d824fa2a20c6ed282d50fe07b80f9066d4b9607b92e4a87b18c422d80ef0809446626486d9223214f2a1dc0e9251150e6340867b0c2950de346832f0e3550d689c80890bba1c6aa19c6e50f5550c632885c70d09487690e93d2a85f194ca0b5325860a4c92a16d2ad0e7d50aea15871b09ba137c347d1dd0d1b1a3c300868ca857117c2a3845d22721c6aa14c63108ae1a1242bc55910ad509e35c84ed09ea440417a54258e4e4a1437f52938c8215642d49292a8472074435542190e620e4337541f89ea440aa0ec5b10dfd506e3ab91a2a833197ca0bc3150e9d50561a5856aa82721fc41186fea7cf4f9c37f54118506041c154540f8f5617dc16d540d8e02502e4118848a8131bdc2cb54078b861944342479d90761e72a02d3590f55500e3f58826a8030ea41b453ff8c5a17442bc82990e354ff6218846121ed4fee1b78804a7f30c1c39b53f78c7e187421d866ea7eb18dc99153d58c7e1b642d893d50f554a2e440887f104a208c2b68701035a4a2a9f9c6b305454f769ee8880a7df09fc9f751a7877e469c20383ff01e602c29f8c16127df449c1518151023d4fb64108846a6e34dc443f53eb8b6215b49f38700a7d316c42b553e79042217a9f2d1050f554f8e3d3884ea7c3141c17e872ca7bf168c2b553dd907219c288cd1190e7d4f6e3e3873ea7b311cc35d53d7861a2d1a9eac7c70cdd4f4e27f86c70e4d4f462ee83b1011148fe07b923ea79f1c3438486baa79b04ac9e5c10f021a1aea9e4c09101ce02c29e3c65d04a14f16243930b81fa046a204c5e3261617a2200c4090c0a10029e1c3fd07d218529e0c285041a0bca9dfc14f023d15c62b883ed06c54e4e1d4863127254ef631685e4a7771b542bf53b98fca1e1a9dbc487067e0d529dac0f908d54ece03e84e890f721ec87e53b187e611aa9d7c0f308d14eb6091800d037d4eae1d18382a7531804305840496134ea426484c716114ea658884bf163d4e9e3e7877aa74b021c03f8468a747168c1ab53a18e22179a8fdc10b23f54e7e08f84eb273b1b3c08353798c364de2198c2c906614e6e369873aa7330f941fa8614a72f078401b8045026e46da9cac25904e94e4e2b88362a72315d41b2538f82221aea9c6c1eb03954e2e082811ea713106425a837ca70f024c05953858dea1d3a05fc08b017d4e0e04880e701914e06391937f0e8320fc3e588810e814dfe34c86a126fb1eac9bdd11705b54de68bc8726a6ef07d40dc53758d8e13fc39551b9808246e29b9c57506d14dc64118700a6df17ac3d5536d8ece21729b5c27910c14da6902856aa6cf1a7416d536581ae03548015363811a02f29b0c0e301b23b7a0e2c1d903894d7e1cb8e169b97382c6e585831c394d7606c88118ec220442e0535b8c521b1c39448438dc246648c5884290df0e744375359904621fa9abc36507fd4d56891928d10dd4d4e362919ca6a30bfc314872ca69f055c271808103354d363ab872ca69711bc247534981de02da9a3c14902594d1607480cca687039c05b53418c9a1eaa99fc6d3060a09fc39a860705e54cf60f191b6a6771afc395527585fe1b1c93a533985de0bc4359860d0e9d4cde311931ea66746dc99953358db21d0a999c80d09a14cc63658712a65f189c396532d821604aa5ffcc0b08622ffa995c6d926314ca603e811e8e8f19343a353278cb61bdc1bd8596a64b1b4c39a52df862a0c0c96e92df0e694c8e36983070e694bee31392faa64318843148b32a63f0d4c2b7531d85ce1aea1e1c3c30c291ede3db931b8f7e0b1a98cc7270eae1d0a3fcc7f910f94c1e26b9306a62f1bdc35d53158c6a4c4e36a9122a3271b348c953118b4248e2987c091005d4c363148726a6171bbc2cf53098dde4bfa978c31325e14c1e37892fea60b1bb497f530389821272980c4c10915087e31482ff043d4bfe36782cd0e2d4bf630692b8a5f718a457d52f9a31648e297bc5590dd2215297ac27f05dd441e3279106a5e7083c17852f184124ae22f6c5ed0e4d4bbe09791a1021a0bba976c76710d54bae043808309d54ba60de9066a2ff11bc8bf511d8d9e447216ec27905b94b9e0a6812ca5cb03bc20152e383de0742970c07f0106066a96fc6010c0e46ca96ec6a70d5a1d3c30682eca5b717cc39f52d980fa11aa96bc27f05494b560a48128a53311bc94c52d38eee1d7a968c63506c94b3e237848aa59b09fc35d52cb90da14f2964c39903d211168f28444a58f21f4962c7550e4d4b0e31086c50e4d4b0604d80cea57f025405851938dde464a95ec6c70dc612fc95dc8150a794ae61809164a56f1aec1a28360a4fb0c4c93e52b5859a1c5240ac81510261d5488292b38e4e17ac39f52b186d6126a957c5a106d6165a954c4ed0d75464e2e285970b3a180432e91932552072a956c7570e514aae3ff8874a553068c2bc526b8682) (ReplayFast.packedGroup 6 0x14e021805280b30e7402c53d581ce4f52aa6c3a7289549ae1ce926a882b0e7c20a515f807e457aaa5c30d0f9a45c2aa4c203061a0b6aaa3c6f328894b1e9639432aa270a0ca895545a55a50caaa0c5d32519497eaa08ca9161618a43158caf18961b4492f5543862a46caaa0c625161554fe2f585f126f954f61f9868aaa770ebc27551df83f2477aa9cc1fb0bd1015e09c833f092e0d6402b84d0aa630544a985537872e03943a9553581e602daa99c39f08320e0aa98c29d29590b1637e82c4aa5f1bdc2ce552d808a04e43b1552ba62606e20d9c1dd0ad2067c0d955298d9a15e2a93c59106fd5496076842124d1548e331842ca6e70ea49b95521a9aa047aa8fc0f124b1443e8878442aa3b03cc1f99386aa3700841b25519808203cc1f7808900420d8a89bc1fb226d545e050809f0c29545607c81fb0d0609d220dc58b08360dfaa89c281005d4e360d1938caa2319541dd950f8c621852a86c161005d534ea698354aa171bd490a4237846e03ac42d52cf8a124b3a1ecc3b307b154268bb8674aa0f1b2c28b54d7873e0dfa9d9d3630202535a12bc0812765093e12b860d049d5416a7b9501aa022a0216ec87d222a0b72a81c4f908e614baa80d4f70a1a2a92a7fc27f06024472a7ec3f50126470ca4f54fba5a21012a7bc50129ed4f7e30c93dea9f303a4934410f8292043c99684f8a9ef141c54554f584de476aa79c14f023e4e2c08484f8a9e3009c015847902ca13e2a77c0ef24b153b637384c1252553ae35f942ca9d3143c2868c4aa9cf02c420054e58ca2165a402c36f0b4a2012a71d1b7101a134a9c7c62d0af1044e089938ea9c30e548db54df80720e448db470b811a526a083c70b0e1e041aa6ec429270551ae079946aa9b7055c27554d9824e4ee41b954d7a242048aa6ac0230161534e02b84cea9a316440e754cf87520d92a66c3a30701532e1fc80b2a993056438883af09cd531e07780b2a98b03bc05854c386820e741b054c1874e138aa5fc1fd011152f609b81e902460b14a5dc7c30f0952e604580d3017952de2e8862d0d0d52d61d0837ca967236c46b8088a9630414a4154af8026006c044539da73a047aa56c107023d52ae03e808109d552a61d580f708c5529e429882b0b1152961fc8360a9471bc43778380a943012419f929aa93f025404b8614a7230ea49c8549d845e02eaa4dc40f0179526611580baa92f020c096549581160f4c0565493807603bc04447df87120cfc1b883550faa1f7aa48c6bf0e5108de11b82410c29523e24b812487cb03cc1f280970165523610b80aca91701f404284690c62118aa44c5450335521e02394858ec21f0c16041c38f36070a257c037027201141cd933c821f12bc087812aa907054c08f5133810244caa40c42924d116fe07085bea8ff11a42318631080d44de07c9136819708ec0e68025019551f601c8393236d38fe04680ba909b213471f816b1c9551d6a3a818102d634a2a3dc4971af547be2b68821904220aa6e2c099231135ce6c785391b1934d67008d351bca37146b981e90066036c0a091eea8f303546a554699aa604fc6d44cb38b5232ca90bc13301fa048a63bc5a318ed36eea3492171b7551de0a1813b1abd51d66c381691a6551ce6f181811a6151c68db86fd0f820b1aa37c15309d551b607280d71a95051e0a38103023d51ae1f980b2a8d3078c0ee8db29b6f00e401b8db69ab335640be816b1aa135666ac81671b0d519e06d80e31a7151961fc8366a8c7006c03680b2a7ab02440654ddfa7aa377c0ec8dcea7ab079c0ee8dbea79b0e849e64cbf9abe14e46ae4cb78c324f52627ccb70b4632fa626cc51189e16946265461824a480c267545f81a646daa2ec76f0175516ea2c8cef0b6233daa2cc5a50b5233c2a2bc0230165368e2b48da2a8ab01240228d74a8a7038413454518d5e1ad42b08563097610641bf544f9c52388437e8de8a4cb188c1a99264a89b381c2438e20a897157c2b18364a79b15842b184a507014ec67108e190a7236c28f9c3eb1e0f0e941b14d61856635a22c9c03d0b25274603487cf06b5267e2af856100e601c42f1498f931e34f40bd8d60931f05fc0c18d248b2b388c0b685948fb3073c12847d781e64ec22dfc7630b7d0ed60798462869b188c1a683b507bd16566c98e2302fe060c6b18d3f0b27041404991888973157c2b080850106178a258c0f908d1108e31f86d90f55014e02280531da10aae15584ce85371d843e1915885171804303825480b30d041b2405380923c2425a805280af1f64406405380a60214096405380ae3c340248f09008e3bc48a88f11025e014c01581031d961b3c36a83651e0e121c4cf898f0dfa15a477e829b1dd5015e0248f0900a605341d086cf09cd014e0238ef100923c246a78053029a12ac1d0812b00564f2c2ca838080a7012478484b500a64d1c7734055a79604a2029c0471de201247848d4f00ae12c425c86bb279606ac02981cf010604a2029c0491e12353c25c84b10d7612547868423008e3bc42c88f1100a61bf477e828905163c040be8eca80a7014c02a805923e5015e78680471de2012478489d10b0216442ca859300ae3c422dfc78b0329015e6a793cb08460124784805300aa016402b93cd1dfa1bf44cf812b010a051c7658195090e1e2c78387d7068216fc2b38364a79b))) (q (q (ReplayFast.packedGroup 6 0x589e17e872aa55f1b74260846f1006208c24d92af10cd589663285b118cd588e17d935a819707b4065562181d20322b0ed3210e4d582e2849260aba71bec270851918ae582c63450b18df6138485f90b109820d4c6684b7b8d862dec5c5850924c25874ae9561fa186431c37e9094a63f188c98f561d8d862e2c5c292610c4e4c7c43847a58ffe1e92b0dc0b52aca025c27c5619aa6a5604345560ba9d2582ab0bc62f0e654cae57c8b2d165e189c99541b5ab2206d2b0ac28d0d7542a604083609eaf53a42858c689bd742a46f586bb04ee17cc23e847f214e3d5ca6181470975584e01f803d05514e0632583b3270158461088614a63f0aec1a986c30fb61fec98f91eb035a1bf4150811709251a8e35182daabfb1bec27095fd19b1583e32692aca46b18bc5948b25084648d4ad1560da8020da41d28684ac17130487d55c9837a16222f9c7210be5081e8e1820709f156ce0b695b2ab1f112cae4958e96cf19345b356098b624fa424086feac0f1f24b0345f38be61a9442a91d12c0f21fca0745f38bf617cab02c63f29312d9e3258b66a353195c8d45603a18642d42438f5cac03022c06980acabff0e9c2755189841655e20b1c16302c24622afec4c1218557ee8198f6f02f63af2afcccfd185657de31b9324abeb130458b42e985d21852af9c5c30d110f8e1f18614840f11e423d82070c29563e318844b2b1d57c622583bb080557be1d28368abdb1c9c961862718c9576e26095da9cc7061c7314b37aaf25112599cb330b4a2cdaaf5c6590b2d57a636e95e7a6da219aaf2d0a72152578e1d38368a26344c41ec55e190722062aefc4fd09921b0cad185b124c6209434d88650dfd57768b184e0ab23010401f857e836b06d4ac852638d860d4c93195a2a3d31b0c3fd88230e0e1c0c2d0869b23d2448a41fc3b3107d56662379598abb70dbc24d55d988de4c0aaebc5112bab0efc20255d390e2208c98055d18dfe12042b555cf8982573643395cbab7e122aae4d3c90859571ea4f80b4ab8b530c8915593880a564c20355b784f21b1cadb559d8d8e1c7c237959cab6f11bcadb55c38ad20d5aae0c35307b156fe2d0834b224556f63778596ab7704f424755b98c6a54a28c7c6270c9e463aadbc6eb10c156d637f847d27d156ce0b3848eab63013c028859e8f3306fc3cc87829a3f18f468f536b8dbe4daaad7c1bd106956b631e85a90db6161aad5c635224556a601a80390921569e2d486db0e011ea60dd87a8ab3b1564ace55a580fa515a103c20b040e00baabdc6250ad51da624587ff0ed120fe2ac8647107d219e3618866a6031b0cabd525788de4c02331c66324ad568e1a993e890cf1b7443353e3a7c619d2ad0c085010617a2acfc6410b6218641a9843327d24fb69f6866eab3b1b9c42a5175846245d42c3559b8cb21bcc2cc55998982123aacbc3a706c156469dd95910af15656013802b02c94c0e36e9302ab27114c1b2559187520d82ac7c3bb080956161a99584a2a718c48a9558d815618ac1114f5b9eb63a940bd9014ab1718ac41f5589830e062480a511382a24e2a68fc5a90ce1345636a91129a17347c68585a51a2934662d88d18ab0f2adc51f81bd144d0fee1f383fb0c294fae30c93eaab0b18642d893e927da19c2ac1c767103d560607880b6aaff180430583fe86870d0c1b3557d874e0d928c9c6430ce1444e31a9123222615e20dac1b5005d3aa6a4f925a9cf71b342e291930af215f41ce83410c6a0d82726cea91cf605fc0c18e4caaf71b742608702aaf301441bc802eaaef03cc92c5575885e1002ab9c81d10894a5630686110c264a52ab8c5a91a11028605080930809201e3208806a9db510c2f3912283df020c0f7811f054d529e36194ec900f1bac2ac836f294e1da415c88070941444e0da9112aacb024c05a537784fe5594082912726ee0a92ab2c27f27de06e404181f5023e0a929f9c6a727e555569ee95552ac955be1868a30aadb1684338556b8412459293dd27b019e026c179556984b61a32ab3c6210d8a15b289fc561132a462222cc459227d55962d89371084548ce0de92332aad558e0fe85e8a7bb18fc30c84230b624f72ab0c62f161d557e2d29238aabb0e8c1be555b8e721cdc30086a70e9d1e7612f82010f3a088aa06d40d0ce147be30c85a323de555aaacd35908454ab695687aaa3eb11748fa55578b4648e2aaac25b05760cca659c5b11965529e2ac94a6a7a3176c9e852c78c364b1aaa2c61b2a89534e1c994d2a9430e24a5052938dce4a4aaa5c6e52a9553ae03e938a80af0e3402b42c5828a0b12967c6c7259d526636c94eaa83f0234a4c53ff8d9e4ffa9bfc4ed283d4d5631a93548be717cc9bf47a98c861ea2aa4c2792a91551e32c9546a86718fca195519874a5462a7ec3f329f91c2e06c870aa91b0374a46549b81b2526aa47c139291d525606c9494aaa7141ca7454f1879253c2065c0eb019548fe0a7923ea76f0e349db53c582724f129d0c1fd27414a0636d9280aaa30e9c27355278746549a2b8c3ad0ae1106e1d1841aa9a307c4a6854a5874e5292a54c55329514fa630c93e890af191c42b54078c5a501a05fc0d3017d49d62869274a8bb07cc0dc536581b24d929b0c0e526c14bee30d92faa643186c990484b8266212a171c72305c51ece06b826728ba1ecaaa7c14f2715) (ReplayFast.packedGroup 6 0x1b5413f82ef02c24fbc9c691a122ca183497994470abe1b7c36186fb0e42201c7ab851911da1be450e92cd062217cc2368dff1f4e41948ff887c91db18b42e195c4900f18b436a9591100e170c2cd80511a29087e55382d706021b5413f82ef02c24fbc0d694470abe32440e9916503fe4bcc36f86c3100e3d5c28c8a1d0a4e0c442f9927b265641944408f03037a08ac3d1821f19f1201e36a959104fe0d7450e85f3110221f48e7875511da4c344e1880719f123b64768b27100f4c4468a435d89f6201c8d385f306ba21f40178755138649d44764b378dbe0b5c3618301166e3d5c5b3886b220a17cc5bd8b6096cf57b45524b3785ae0c0413f82ef22ca184c30384f12b1e14ba4dcc52716ce0b5c97994471eae09fc8b282ef0c1a05849bb86a70e7e220443e88250eaa26e44e08b3719e631a493b8cf8964b0b5c97994470c621b7c978827f22ca0bbc306816126ee1a9c5e584fb143a17cc440887d239e1d544dc8b37177227069619275164926e64e092c313712f2e16b944704fe0bbc9bb86a722ca183497886df234e149c02c8b67288a1cfc0e9888110fa473c3aa8bcb17b20c4483281bd154a4b0c6774bd997164b0c5c24bcb900e14345dcccf32abe33e2403c50d171517ce188934085af2f7c668880717be17cc5f085291796130423786fb09c24c0c5ed91d917b216a436d855914961c8c36185df219e0b5c429882b10ae14ac5dc42d785ae0c1c8604eb989821b0cae6480797be201c668c6332645201e5ef830717be556c28a84fb0df6568c2708a4b04f21b7c2f993030e46201c67a8cd123b213042ef8cef0ab251648f390c102fa061c0b8902f1d72531c7f4480797be556c28a84fb2b46560c52582790be61c8c36185b119b24764856852b151e29c454f846f100d42b637d93030bbe138452590ad219e130417c8b1699b33364635846f0982498aaadcbdf060e568cac18a4b04f21b7c2f9872317be1b0caad8cf519b2155c2d8846f2bcd568eac185f317be14a467a83072c9e13ec28a8c6b2b46209c3f58b2f2302149c649564fab0617cc5ef955b0a4e33d4649959f18d659363699254ab074c0c5505317ab06568a2f9c5f31469324623993168be717cc5ef83070da249545018a4b2606080c64893810df61384525830d04f21b64981872319aa37acb2687c89923080c1868c91270318fc67bc2f92a9532461018c670c560be49c08527192117ce525830d04f24c0c2f98cf710fa4454af28deb85f2552267bc423233233da2f9ca4b061a09e498195e517be1b4c18392551496080c18682790db24c0c36182f90be6552c236846f0c7e335437b8deaabcb2ca4b1e8b249bd70c3410182f92a9637ac31f84bd19e2319c1a995e4ac7b58f421156318406552aae2d5c50b3558b60148164a6072f7c962c62f26452f7e5ef8a4b146a4b149818aa4ab6756cc4145303951e11bcb1688711006208c98082b1260558b63619626abeb18b42e19210ab4f06b411252c58a524b1260ec87310e2473c4118c1ca58b28d41868aa6a36b112c8da519ba84648e2669d2610eae461a60ed5a7055e56b25efc6fb183a2f7c29484e12c6214a4b28852904f257d25efcc1d17be593cb2886fb09c21b0c8688cd309824b1466c8cd5185314349634bdf983a1b0cb168bdf17c2143417e872b233621ac614910508462f6ab16cc1d154a09e436f86c305fa589c4359105225a503c55351f1a3e248e2669d62d04f21b7c361850d05fa56dca9f919d19a5466e5ef8be117b2466cb13562d99b24dbe286931985fa56da962c27927d21b7c614850d26dd30a63618c2917c2589c36c886b220a1eac3258527177130a636186df154e09e498c8f57185217ac393886b05fa58b2614c7ab185221f42f892c4a63319442b0915303fe143461485eb263130a617e954a983b1b0c617850d2cae30a4b2c8c310a523072b2ccc2f233a18a45755657974a4764618965710d6441440d5657985e49d45755655a422093c0f8927eac6f18b4b1b5653875a118aafac6fb09c24fa4afa90d0ac9f1becb2752c78c7e4b1ab27c4e12c615936361964ca6df1bec27086c3162e593c9b754a7a71a166a9b7cb2f162e11bc9b74b05964e2ca458294a70a522c5ab18d631179537fe37d84e10ab237fc2608cd2aca31bec66b84e12c61307637d84e12c623072b27c4c11bfd56d636185b12b694fa610182fb2c46472c16d53e78b624f9c9f45325860a45943039324ab170eccac5564d88de13046ff8854a4ef1b0c93b564b83e20742b24c1bd2b594dbe38f885310aa21f4438936eac8f1b648d845ff8c4a17faaf4c6c308de57a2b22c5610bbe38a2ae7c46f2b9d531e04994c6ab7f208c3fd86c3092656fc37f55cd8ece1fdc42e95ccab1f1954225958f00b20ffaab4c0ab06a6189441287e90f4647ac1f0958d0b4210bcab4564384de46bab20c1671ed94df6187864d040a4df2b1fd51702c9479e361846f09821d9c8f353dd84be4f723f9c7f3088558f62d885570db21c84361888110fe209441195b510a91ce63178738ac7744b440f56398c961eaab1bc5c30d0d193e32783b3107558d63169122ac4f1434b13563390e21fec247536fa6de1c9ab18c4c121a158be1ae8348ac5b4414896940e8b1319142c443cf85f6080c31483ceac574abc43856298b6233ba14dc1e50535)) (q (ReplayFast.packedGroup 6 0x157c55f93fd05fa589c438886b104644b48fb92210b4216a446b8a6b14522ae41df86350daa19749f38c9117be18541419188a7fb2bd4a0a8ac4966f2bd4a0a8b3728114fc61e685190a4e4fc49fe8ca0a62316949884b3795622bd436f8279166e2b12a0ad4090a360584a0a8cd10dbe13245b08af51561505657a93f514d54e6e183939a98cf1404633540995ea2afa898c3b322610f6621883d8a7e3149c23090f7086e10ec62353e78daa0a04648538190724c5a9b6c6190b622dbca059316a657472c91053178c8210dc337518d899221c443a88230eb247dc8c6853aa6234a148fb5291a52247da976c6330da2132436187fb10464bb2981cab70b522af2910c27924414bee39392610c3631f2979c76710be1fdc976d5cb23ed4b4e36185b10ed231f293dc55726da2dba931c20505b52c0e5818b1d1632567c57b523586820d8a652c4c7194947fe32a842c99b310dc33a4c438876187433a4af5a3ae2bd46218cd8a3cf18fc3374aff8c3a2bfa8dac64b2b15469e27e931ea3471944af950c18d120ffc2d094149fd310bc29d43c38caa0f0a65bc13928c1310e17e8fe896df1b04a0e4b0d887614fc0c083dc95f710dc21d8c4295eb2dbcb26913b21820c3457d92c5161a2bd49914b0d85f2080caa5863f150d2bee5b7964d2276430418682790d4a132496286d30e6e13ec57d8b0d141258f45024b0d84064e0435284c90d860be41018b6f061a1b7c37d82792c0e552c86188230c8a138437f8ab30b424c9c53b4af5aac22c2c57a8cb716192bee18691a310fa220c88a87590a7610dc2188deb15f5433e75581871ec143065b785130da61cda858d11722e142b6263853a99af115c66b4b6f860e2dbc17b8fe9162655248e8888523ad3fa636f8fe8a05f4b4c08d4fe98d7e0eda7d3c5a910ad32de21d8cb69d73527c0584b6f860e0bdc5b74dff8caa46d25b7c6c316de475c43e91152a92283268ac4370a7533fe317921099f3080c67c4b6f8dbe0eda238c64d16dd0ede13c830d2a7e1ca41db847099f318fcaa54cf78dee19742cc49c18106270266ccb8b1419335e318964299ab05d47404b6f8c962dba633c51b0d492f661018cf6979719c433795370dfd2e2e43e91151bd52e1622b868c8b3719442cd4b25866a09bc18d47698aae0d4c3b449bf942e4c9c510455d948a4c9c527427b8aba09ec3b349bb84c216fa410c635100f1b543f7c6c32b9d1a960b08a348be71b0c2ab9316836b18b436a81b488e354fc95643b790d617dc8969170843f0bf49b54161843e33440b041af822e0a820b0c1af02c20edc592421f835e0584352821f0c5e18dc2388315062633d467f8c6b171a142c41086d304fe17ca352c1af02c2087c238831519ea06bc0b08313062a2e3418186d304fe495439d91bf18d613ec67f88210be733641a68cfa88e30584238831b0a5217cc2ab8a9c8be705841848a1d14961c8c1718a8e88e306bc0b08317154d111e3108b86843f06bc0b0821f076f0c54553421f82c2087c18b8529076e1c7c0b083091496287454e8a8f0aae0b8a1dbc161061233cc6178b8b19ae155c39182e2843f2a9c0d7c5f3035e0c0c0b0831319aa181c369827f05e623b40d686d30c6e18cc31786170dbe058418486c3043e220441287a3076e48d499b80ab19e22e14100825f04410ede5e58c64869b158464841af8be62f645258cd504f21c8436f816106121b0c30b86330c6e579417c8deb04061f2c8e888250fd21e8c4428423137626fc6338cf1100e142c888958d0aae47ac2da8353069a06bc35283e107be11c407283b3076e1d443f7844699ab4c8c2f94bdf8cba502210fc6df043d2f6696285f3954a1b7c5ec85f310fa1d54361850d261a280a5eccb2502c20c4c50e4b25954a05841848b2485c7081413c86df0d8611bc42a87c905c60b6c0bc817123cd2f2e2b38c672c4a18649454821aabe208493b4bb98d8658225c3c2db23961cba5bdc6512c6d2d9e70f92ec96c31b0c1a993e6966f186c38f86c30e4e0d744398871104a208cada4acf840a2b3a592ca4b164a280a597c6d51d712c9613c93e882c3058451a42d78d8656620b0c2d706020582582c61b0e4d058659282d704fe0bbc8b2860d02c24b7c582851909ea4e148d08f57165e4bc4a2386c325f61c9c4388b3703a6270a59bc6f32292551c95786d529862c5c62b82ff21612c1659282d704fe0bbc0b091650c1a4e148d08b2f0c0e4bc4a2384f10a56469c935954703a62c1428682ff2156417c15c8fa0965f0b5ca23816125e247640e9950b164a09fc17784f1234214344e14b2783f24582592c2d702c24b7c55249c3a1a63edc15c9076938301f413a48ed84fe4fc20b0c2d7264a0582403c0ab165111b616582c923ba022422d868a86bb155c97692c2843f17cc2118b8682c30b5c18091650c0e4bc4403821f08da05846818b2f05fe57f20b0c6fb09c20b5c180827f05de05848b286070daa5644979944725e21b7c36189c111da5944868960b0982574c66a835d258d27061888a1c937305540cd4807954e0b5c18092f10dbe270440389b893830b5c9788b3711da27045c583112ca12706361850d2c3923b636f886b220a17cc50e480785ae0c048b2860725e21b7c16a86c317962c9427d8a1d062217cc43e8755138257e4aaa8cf288db2a9c16b92f10602) (q (ReplayFast.packedGroup 6 0x343a2bbc6cd0aed085610a83de8ffb10c41d987fc8aef194c3768576a4db1b2c9364bb98db22ee2976d64725a710ec23352bb89fe1b1c26486d92575491e3788718a3ab107c30a45778c5a1744a5b92470aee1a148ea8714a5630eb4a5f528b8dc646c293dc4370c3614ec4368726a4e71b6439f51eb83da06a411a81ca8f2f1e043cb93aca347022c05d50c1825a04a437893caa08b1b2c3994e8da1163d3c24390849c4b408481884871e7903fe09f80ff205d387e3bc811a9be739dc0c48f309b5f0eec22583fe90d321a491c4d218b4a06f47464d13880a547c860415f8c62057a66fc55f2c893376363962698e70e54ae14b6782f65622162c1e905892d8606b941e965f18b48d14b198dc658e2586c6c9266d1626370858896071b1cb0549d98c6257c246bc6c923d520861d793a0902f1b049454801806e521a3f3c07f0bd11e9631886868f43448405d45f98b4a34322f9c30b170d156e18b826f066514fe1d5846284f71bccaf5416188ae101420093a9077a533ca14415f88ae1a2a08cc11915ea057c0b08501043f147c352416189f6143428593e71901057e08c850d0232057c280816082bf147c57a93f51589046610f87250232235c36186df0df6057c329855b02c2138426490fb0a3218c48c6962682bf087c0af846f0232235c361855b02c21324295962710ea1d6429d8a95086e29ba10fc15f08de235c36f86fb0ab613840b084c9153211bc3698307264644ec8df90c30c6e0be458e8b1916c22bda0afc8d70dbe1bec13c815f0ab6058427084c91c3e1b0c39188550f41057e0af88d70df6156c0b084e10992387a0afc2790d861c8c36f87670fee156c0b084c9091e045c429885f23ee168438186fb11ae13844008855102e046410f827b02be194c87d85190c621a1421783f30a7e05ec75d415f8dbe046439182790d86214c40086fb11ae156c27081610992217c38191f70b421d9c3fb848f022e087c13d815f260509ee15d83070542057c8a390750566127210fc6c30e461d9c3fb84c909160d2c429885f23ee168437d84e10be6087c672865304f6388487d8cdd0a3215a48a98631208a069434382710371087e39184c9043d17ce37d84e10da60c1c9fa9273237e430c17c852b160515e60f9833a8ab7147c08c42e38a861a1213dc62d1be5087e361927b19ba1b5442a8daf102e18d45b38c6082bf1bcc95895ea8233235c57a88210be6199c3618af50dbe09e439187e7043e0d74b13887110d61fec411885525ee44b413d95a9091e122c38186ff0bf6156c1a58395057a16842de8833023218b4989411993b20bf408c82e102be1d4210fc7e7043e17cc3618af50dbe09e43918b0d0bf2320417187690bf615646898d1d0daa18b42e1857922462d140d6834b05f244443d2848a961b235c57a92c519d91f9e2f988d70d862bd436f82790e4613042fc8ced06ba589c17e8cdf10e24dac97b830b19c657d45c145f9a58a17ca171c5f315ea1b0c36f8723098209e410f8c810ed2344c3168b2e843f235c36186df0df609e439185f9043e0b8c27087e685c71b0c10f86df0e4609e4b13887110aa1444712421f961a087c2fc85f311ae2bd436f86fb04f20b8c0b084e11c3e18c4361872310aa1d9caf488170fee1684245834b077e3fa42018c731a3a16945978d1298e715843288ea90d110b8e57a85f30e46335c5d0830b0a2238941714b0d8be618c4991421f8bf217cc31888d70d862bd436f86fb04f21c8c10f84e126462c3210fc63115ea335c9918b8319da0c2c10f45f989824fc22f9c5f308de4fc22f9c6c30dbe09e439185f310aa17e43d0c8712c4d17ce2f9816109921bec46b84e11c3d17e62fc85f302c213243618af50dbe09e439188550ece57a43d087f70b42122c1a58c731a4249ec68993f90c6a37ce36a8dae98e717cc0b084c90d861b7c391827910aa205c2fc95e915ea4fd49698c730da218cc6d74c7398e634345b3c43b0a7517e62f9816109921bec46b84e10d862bd436f82790e46339c2fc8b0d99da1f9e5b396268bf31c8c36184c924f6337c36a863325da0c1c9cd87e7102e1454631861d1b5e17e45868df29b5f1324361885325e517ce46b8af50be620862378a9a8be71b0c57a86df04f21c8c41085f325f621c443587fb10aa44b42fd93f10982389470f854f1b5e0bf4ad945f39042235c57a86df04f21c8c2f984c1281238942a08e1ea8131c8c13c86df15ea235c41085f309821b0c42a87672bd21e843fb85a125a6122c1a593f927fb144c9f353f99a423204689861d0daa2d142be820301560be4ad353e78da64fe22f9cced19ce318c28985f3252e337a410c6c30dbe09e4391851110424f9cb1353f191ae2bd454d48218a2238949f884c10d862bd436f82790e46214c3b3885f0fee4fd4690927b1042344a9f8c8d715ea4fd4676449f8092011424f53e790e24c4671288548fdf1fec41187ee91af14a446b5189a6224b0a648c30b1445319e319959091af319c3618af51922589c43987e911ae146c0b0852727cd235e64882fd0d86589c435912d10ea1d64438882311ae2bd436f851b0c62058426491f70b4246229f3ca0f14fa44ac5355189a44228a413786571fd21a22648cc9115ea2b121ecc35307b1324696288d6966f01f423148d798ce50543618af50dbe146c0b093f1166e) (ReplayFast.packedGroup 6 0x141c961886b220a33745f280a1042a126c28392c310d6441436792bb25e2335a66ed1d719b9335e512919f1479322628c90e2985b18849e94bdda8060f625dec4bf269508563678214971f085c83e4b6d8a1249d49b88872965714441ff40a18d9e028410ad2e9158502865f286cf0d7a4c6410a80a116562f743728b6d25e230b45c4c2fb076d2db63679319042a2e24050cb8f014232243678b8f22da335c5b6864d0f561b945de516d99ae2db41888bbc9913335c22b86310daa1aa432a9511243e09cc94a80591d522762050c0a116321b3c64440a186122e3c318851108ae1aac61a83bf080a0ffc36a80a122da547c346516dab2a533a050c6310a22115c61a80a1077e101495c925b0c1a057a5c4cb89233e2f7210ad16d09362f94367821510e6314496145fd8a8a13e210ad3670bfa126c5f286210fd214241a98825161a08545c786bd26e14e6e217826f0d1917f63678a0a842b17f410a537185fe55a29b3c6cf14cd3146286850f18a14c6643e875509362f94961850d22d94c4e3728a3c8e8b1d143a185f726cd4ba628f86cf15461b3c5448b8f0d4e4854184852925d22f9436784ff152e4c6451e52e9971e1a9ca1792bb8d9e294a898c3530c4613f489852858d4e50ba8c7c46f097e122a3a0c7210c960ecc3a05131886244c25c7cb8f22db1b3c54451258b462ad260fc4bf19d12e3e5f2849b18662e3c60f863f10d6441439f86e519bb1b3c51e4c898a362a5a619c50d2585307e3678aba981318fc3a24b8f98122e3c367852b14f130265f28b8f0d9e2aec367851f1546126c3108a8909fe4b0c4398839262e168c55a8659086e190433a8c09144a097c5054c09862e4e1454b886d886e4f4c436912497cb1b4c3678ac09777143c8c74b9181f211925c7c6cf15852b8628488d7240a1cba24dc6d509361b3c5564ad18dca0eda24dc6d509362a0a4d4c65722a525f6353913c8b7b0c5c90a449ba6262b8436c8b8f0d4a126c30d93d310d644148d8449b97764c4c5c786a509fe1b5435e85bd261a2b449898ae1171e1a942de93d30bd6185c24d86d517762e4432886d9099213fc35e873f102a14ec43f842f104647dc2d093a0906f07a426484ff0a760e649f845bd8d7a2b8436c9313171e1a94264887110461c0c8fb81e909fe1fec57688750eb221ac882849b0daa2eec5c886510b021a9c95d873f0a764abc0a0864b01c60e642de883700d225f429389a897232e449788be4971f2e3c36a8a1f17772eec435910515c2467c9cd4bbb8daa4c4c93a8a04971f4bc424d865d15c21b6436a86a7181221c443592af220a1cfc3258bbb0a422e3a604cae10936197436a86a71912146c28e8c1f18663022644ccdd262530ce8c392af10fd2f8e30d8ba78a1a1c9a570cba70d4a147c5704ba7974e4c4c24d8ae10daa293432c86a70a522a44957887119b92f3630d93d29777307c08c8bcc974f132498984ff09362b8432c86d50d7a1a9c18a92152c3a21c443a9285255e1d6429d84370a564e146444b7d8cfe18525a6c54522052cc63268205061e0bf48b68cdc95db00d401c849289374c4c5768b4d0c9a1b6424d83090f5621f43aa92750daa2812576d37115c31b54558449b89360c049b88b4d044e4c4c36a94471662074c5708beb166a06f417f906095c32d34113849b0602511c0e98b3125d2126c5a686d515c24c4c1808aed06224e6a598c49b06024dc45a693130daa3424598831117c52cc65988aed85fe42ba24dd371169a4c4c36a849b1a1230cc36c864d061e2df43d5449ba6e22d3498986d50d7a2e9c61c849b0d4a13fc5dd86d515d9126e9b886d5174e30e424d8b4d15da4c4c36a86bd0a1a4fe2974c31125d14fe6869919d0a22189c5fe4ba78daa2e9c9b88cb4974f2d34989830f27f12bb61888ba689374dc436a8cb509361a9498984ff06122d3436a86bd0db219343d5887d0eaa4c3466e8aec89370c249b886d5281230e452786d9233221fc401849aa8131b5408c8be326e21b5465a830926264fe65be9198a6e34dc410f53f18a7a14ec0a080e329094dc69b8811927371b5451b537189924c4c27f86d50d7a2aa49b58a4d250b1b543538315242a2aaa5b4c30105dd2d669428b02969b1b545b49371172a1b545a6811916b24b7618a830125b94dc69b88b690daa4e6c35393ad8cc21d3a9b8c6d516d24bc418b8cb48937146c60f851d08de130424d836f181130d6288911e977746743148aec96fb21f43aa8cdc96d32da497886d516f92e3e604811917752df65268119146d2da661a86a50daa2e3c36a86d9238e21fc401851b0a3a2df45b4846f2bb530d636a8c3526e22e3c5ca86d526261af427f91c710fa1d549868ad0a6e330d49b886bd262613fc264936b0db61b549cd86450e7e205429d887f10fa10bc411875523ee1c9c2d0861725e22f9432b93a184de1a229cdd2f119694dc636a9370986b1b5461a8b8f26e32f8c08c92f1149d30d635e931309fe13249b586d50d4e30d29b5c6db0c3616a4a124c35a27a4daa5f2cc3502322f929b5cb4d1722046490a831516b14cde30d95ad28461c9a989c6d30daa2aba981c88110fe20944118bb8a5f7289c662c25f141932f636c93712c8d32d65f5811918712dc6320864316e132ce65a8cc50b4a32f2627ccb3189d4bce6638ccb0b6232e2687c5a90b46))))) (q (q (q (ReplayFast.packedGroup 6 0x194432b8d1d17423284681851b100b20146764ca1842a1b4c05086db052e126c8fb8865239e557c5fa4c7d8c6231f22cbc5970d7a126c14b86310c420bdc9188873104a15ac1a58c7d88ae2cae1df8b2a8b2f126c14b82f7246221c441186a9042a028435291f70db6454c3288ab887bb1834318809524b654f21ecccc511ad0da64388c32852f028424d85b1042a0f7414e836918fa169468b8cc90a1218842d08b03255e21cc67387e9264e32841ec82970d490f761b4849b053a188405085a5042a0f7463d8cc30a12165c67d855d27a648144398ce30fd20f642938c9e8b2f0a7424d80a10b4a08541b483dd18f6330c2d086bd0b2e327c227868d167a09bc5b682011731165e14e849b0142169410a836907ba31ec14b8cc287bb165c1ee829d06d24b3c28e849b042a028414b92af0a363232644c20116d90f762cb821507ba147464343dd86d24b3c1d9821509360a74310871f0b42155c35e8b150a1e02ac17f872f10e61fa488383dd27362de22cbcc89053a0da496782151962140c36a86a70ca216842cb80592426126c369851921c615a48af904899131b5435386510b42165c02c8369259e126c14e86d30a1232221b4c0a1093608542d28369157130965f8811918790da61b480a1093616c410a8abe96c71b7494c43698b422d8c14e8215085e115c546849b0c420284352855d09fe48721a1cc2502322f5a14ec2150da62b1214bc5090766126c1a9862101424b0cacf92af10e621c441287e90ff6235c93b83df2b8216841b4849b0142235c1a983cd0daa1af435583432632438437e909b052e0a7485a81871ec94c6625e854f092605ec8104369842a1b5402c86a70a36339ca728ce28687102c871805906860da487784f90102103c9348f0ea59f296c96780a1145a046452152e982322eba967c6d3259e1a9c10a8c810cb2505c64052cfa59e0854974851f2aa54ba62868c54a59f4b3c97453038b62190c12f9378a5d3085453552cf862a296c050849b0d4e19649c28a5d2c564b0a83ec6d920f932261e6835319114aee1878a26a55f130490252098b42469a902c35316064aac967507daab22dba689cbb3058133169028b02997b0c449634c79a20a467a61dcc1315ea2f025f2c49b05fa48c25d9c5b703c2559a5cdc5b119792d8e31886a90d4e1944909915323d61a222aec4c90d4911c657a8bb285c7050c0719208842b41f45f280a1042a1574352849b0da60b8c2388b6325e22e6a5b1c6d3014241f41719647157911c661d840d0982146c61142e3a0fa2f943698a5520fa1b4c171847114190b8e978907d0da6289c2ae849b0d5a1b4c05082150d4a41f4978830116c629a41a986511a261b6436a86a70c9a1cfc440887f05c6209498f860711ae0bb42d0859700b2438c84d854306461a325b1d07d01421b6424d86d30e3a1cfc44091cf198a2d8c5d9955f18f1331605086d920fa1b4c38e873f10fe208c44088251a2608542ae86a5093649dc98f93010a363382171c881104a126c36a86d30ca25834534835311ae438c2d082e288e3028410a855d08e21a92402c4c108de2012238c51108e12e6e83e80a1042a1574352849b0da62e6c440907d0142126c369864d10722af430c85b1198a19c25cdc87f10462e6c2d888670a362e02689c55d0a16126c050855d255e41f45f286d3157a344c52a52afa606591a689d07d0da64abc53484fb08e3028410a855d0d4a115c318849b0c4a41f436c86d30d7a1aac354851d077e30d48d483ff08e20d2c39f8881104a344cabd86510b4a2ada957c6d3141a41f6050855d09361af483e92958c421b642d291c7110221fc43e882510461d548ebd5d12585469e3289428a0fb157405086d917ca0854352907d10fe1cfc325864d0a3a45b283ec55d093641f443e8755186541f62ae80a10db22f9410a86a50d4e1cfc31d864b0c9a41f4957916d0a4229249788a1aa2db29149788a16a0fb293c9788a2097cb028457a86d3147e2f940508af5042a1574352849b0d4e1884918949910e218ec3228a39255e146c5194cdd85f22b925f2c2fd0da60284468caf5147d157624d80a10db223442ae82fd17c915762ae8a4697cb48c443591052ade1d0a468c6d30142157460c883795ea2f1a2aec55d0bd71b4c545455d93fe4bc4050849b0c42286432682ff2931103636c964726b22dba10ac0a10db2103410a849b0da621fc43e88830eaa1d645f28c2d11a10856206883701421b64369873f0bd619345188cd7042a4f4a206c83701421b6436986bd081a471c39f8743233e17ac3258cd70aba291c4dfd2f11431157626493d310e2200c41191f70e06168415895d9137e4bc42ae8a48937f26fc50d4cd794aa4bc4513440d906e028436c849b0aae1b4c35e86a90d4e220443f887d11061ebc41187550eb22f9426491f716de1c0c2d085a5185a295455e8ab725e20c043289213144e469c9578597037619341888a6915320dec53d915303fe283428082330c4a4434206853a97cb2a2c28392c2906f028436c8af5106e21fc43e88830eaa1d6424d88d10c424f82468c8230142126c36986bd1516233446884c923ee1c0c2da85b70a024fc241bc0a115ea1b4c51f80a10db22bd439f85eb27c2085605086bd10ea1d6443888230db228c444b889b099247dc41b87028143126c5f280a1042a) (ReplayFast.packedGroup 6 0x39c25f2cbe51e7a060c72a4be582fe2f92611c3ab23ea13aa608c3ab23c116268e3918b0b11303e7fa8e81042e402a602c6a515452f960c48e8097bb40cc87d853921ed2f461ca9270979714dc29a90f4976f15743814bb38bb617740444ba18d7e4daa5c1c6f109d52dfe037807309c52dc632a805100960eec8dd4b699d6e3f9c0b78f6a96ab192c9394b498c42471c2d1938111012c0632c86f32b612ba643e8755261a282256fd239149d26de51e83111449261613f8b6892fb0794a2948618862140c87b42318c9208c242ec2fb04060c3c41dc64d0d21207618695b68fd70bfc91845998fd61662402c39f07011a8612d824e8b6b1b9c2da469fa22e2c622f7c86b0e590f8634f86930d321a8443043db87c217bc1ed47918ac2157c2f2475183d24de2383cc7910d51a468e686910d2e4dea348c7ab0d22473236ac30d28651b4e30d87288bff1b94a0745998aae1c8c10185fe868f167c2cc83472ab908c61859221037a486411846cf83ee06e2142c285041a0bd22f5c00527dd16d6323916a8b2f192ca1644cd8ca6550a24fc093005d126e3109352853b157468084bf19d509f6002803f007a0a9a0f7d327146507ae52481191465028600282a32a620aa202cc1eb03dd001614e80a104fa0164002849b0d7a147c352849d000a14ac3698a7a853b126c050827d00b2127c35e849d053a1a9224fc0a104fa1b4c24f84cd07722952266d2850009127e050827d000a087c24d80a104fa016426086dd0da64db455e449d88de1b74260871f0c4230b427f835d10e621c443a88250ff6200c411875906a22bb424f849d10ce4c042db82ad27e10ee608c8a3e852f155c89842158dbe1694948955e80b316d402c86a7000a50bc10a4059842a126c1dc827d000a028436a86cf0a3e28cc08c86df0ca61a942ae84e1185a165c27f8871149e208c8fb85a104f6463402c863121c20d4c5fc421584fa028410a82970bd62f4214bc3b9052e09f4050849b0d7a0a7435284ff26062ba408c8ade87731b4c050827d042a133214bc27d000a028435383b9242a0a5c2da8b4902320c545aa43b9877209f400280a10d4e16d45bf8bd1232a17ae08c8c208b6b14a400244cd899a2f521dcc3b904fa001405086d30d4e44f45a7811925ba2d72266c11918450ee624d80a104fa16c430c83b9053a1a943838c2c8773001428f80a1093616c413e80050d4a30b4438882323ee1b7c2958529176d0d461a885b50ad509f65188215148e09f454383b914321af424d80050bd613343539215061209e43108205091f0bf42838b86877309f400286a70b7a2a1a1a7c5a510ad09f624d85eb0c42085400280a10d7a16c4266827d069e4c5c2958c0484fb13342f580a1093616c431080050d7a0ee417d923110e621c441c8823262e09f4536852d14fd0ee61dc84cd0bd6028424d85b10c422c042478707a2ee4c5a266c29d1501123e5f285ea877314ac002434f8b622124411827d0a5230421a1d1cb24610a7628f8004852f25f40024215a5ba001610a8005151909f636e917284271944a2241b187460dfa0d7c3bf0c621a2c201809524b5068631188d709fa2f72002c6d3042a2b1424d8c33035e028400286df091e028400286df052e21c441188670342084c29381b08427190410a8bbe836308545eb41a1814221cc41c8297093618840d093170d4a001436f88711046219c10a851b17ad068605080050dbe1a6c14b88711046219c3fd88731072209410a849b0d7a06c410989430c4219c433780e52ace077c2b58351006e0f643b187f1088613240d0870684271334add87068363085405084ff0d4a146c28e8c8c83431884338866f01ca559c0ef83b90ad5001624d8621052e1af443988250ad60d3c1a89567006e0284438882310ce20e443583d90e3e08542ab95d10dfe1c048fb855d099a11f45d9835d03420a741a193790cde039400281b10886084c3f889b70ec506c637f84cd0aba219c38f81b10a3626da002c6210cde2ecc002827d0773537c3e08d128427148440241b18cde039401b8bcb0ec21d443c883b90362084c41d4805888626148f24343853a21c4411834310090a76050887110461af414b86ff0aba219c0d7821505390d0e05081190d7a0a5c37f855d10ce0854321881d0a420d0c9788b82903b19045b892f1181d20160d782970d7a028443888230dfe15744338215091e19045df852117ad123e10a8bf0853b146c67341af852e126c14e83d909360a7431081af052e085405086bd259e31ec36d85970d4a123c40f885d10d6475a2cbc6db09fe4622247c81d042a06bc9678c7b052e123c28d8c62891f215c28e8c4686d3069410841af842a1b4c56280a106d20d2c63e855d0d4a126c0d786130c62188427f93d310ea1d647f4848e86d30a5c050849b0d7a0da4352829d0c424da49e94369852e0854050849b0da61af428d836919da219c4328b45104a55ea1b4c29709361af41b4448f87fe0f7420141af8b2e1aa4a888297042a028424d86d30d7a454c31d86510cae201435281af1a3a32845d041af8aba1a9431093d309fe21cc43888250ff6208cab391f70e0e06b434d82bb035e123a402c297042a028424d86d30d7a146c63e834b100a0da6310856b0fb60da2402cca3100a34722cbc6a92a220854050849b0da6165c65191530c76)) (q (ReplayFast.packedGroup 6 0x2fac304860317ea1884362885f0d16177442c8be112862ed449f882b0eaa2f2427f872e92871abc35482ed0e2a157c5f58bf50d8a18842d08ae1179124fe2d089450896116c5df93d110ae136c5eb485f8abe24645f586c50c42344c36d880105ee1abc35482ed0e2a1c5c1d785a10df6158449f89430c06158c5f885e303aa217c4f28bf317c22f24a678ae116562ed25f9cde11bd236c470c80e1028210fc8b349e58ac22fbc31e855f17d618842d0842f284248c242fc9191a261b6c40083211c05200635786a905da1c5438b83af128a157c35b86030ac21cd419d815710be20042f1485f8c12180c34580f727a11b6e689891905da182435b86030d521b6c4f286870d163314400c1f705451b6e2b0891917de157c5f58bf30b4a337c701832112322fcc68986090c06371c3458c41198a07540fb86db05ee157c5f586c10ac22fbc2d282ed1bc237a46de8dd11b6238840708141060e2fd4310923110e620942b5839310011b6e17b856112322fbc36d855f17d61b042d284bd0dfe217c3aa9231060e2fd2689c9191a360bb435786b70abe15943548d330e2a07ec6894d338d52157c17686b70aca27941388d1383720a8a4f2c56117de157c5f58d1317e524664f289191a370c7c7014d018d5e157c2b086a91a021c525ccc5610aca07b40e749f393e6367248cc6110c1224646a489191a66279448c8d6106260c8430886091232492417686b70d524f2415381471732346c4f282f70abe295c5588a0f04f2188436282031b2e05b45c34d618bf20bb435786090abe180c2b286a90d9e1c543438cde9a37346c5624d4984a631042fc8e289a6717e46994b999a9236241248b989a9300f42b28563013204140174d0d8c3618846864d338c1218441288c411c0117e617686af0c061aa42d092110e2a17e2693c2791a3b080c5c34919923228a268dc30713c931062b08565168b07c40e749e593ca0bb435b86a9168a35c40a382a4968b0bb46f186b70ac21aa41598dc3228e0a8a4f2c9190d52180c4f282fd05f21cd45a249e5988227945af4c418d521adc301927d15e61cd46204d099ad635ec2c18d74973336046b382b31b0927ce6b08d98923315842b2822703a6374448c89f3037a0c042b0822705da184435b86030d521cd419d82f31a3a50ec5cc8dd5045635225ccc5611a6524664f9822705da184435b856117322464684831f064e0bcc68d8d269a670bfc59e4d279bc636740be94730b26355a68dc6b70c220bcc17686a905664b5c0a385931ae235a40c08d26973315842b28cb493e72e642b08565044e074c4f98dd09a13184495c4b99973209e42b0855f1a660bdc93187cb23a2473c43b92391a12346c30193229a670bb416a82271a660c6c1994b9f8d8a2e7a699c6a905da1adc84d82a29a3748c468e4cb583a637425cfc621091d2e662b08565044e074c6e886af0d520bb42d08715044e15845cf811922ed27ce52781bd16bd0bb66998e291a6618243018cb503f22e6417681591a66182435b855f0c06158435482cd2c2617e43428273075647744f989da996b1a1c16685f8973334cc7148e05196a0c741948d3323c62e646e88ded1c052e662af856117322e742d18b9485db34cc35786a90e260bb48834b9f9a362fcc0de8b9e996b18243088329063a0942176c5650abe34cc30186090d0e09c40dc86b723c6184419182ed0d521a1435787131b7a38a48c491771bfa08746a08cb5059654646f851078bf238a228bc55f0ac61aa428b83669a2f475c6d245f9a20e157c2b08abb0bf2345a903d20707360e647095207a6be38728f9c55f0ac647ca8ebcd990b0636b26facdf51c5138162b08565289134462b085630702149c1bf4ccf999e32c42868d02999f141c2808cce996b32d46884db99c0a15a46dc51778abe15848bb8cba9beb37442c18e1093cb184435b855f0aca1aa46fa4919928a27940de89189beb4ddc1794df19c52381c2b48dbc9bdf1b248eb4dd79bae37726f6c2291bc134ce16685610abe177c0fe8cc50bca479496283af07460e1c3338ded0aca073c30486110d6e180c34586cf065e0c8c9d882ed1a6631045a28db785fa2bca620c2f905fe3102699cdb71b3e37d46f88db51b8637bc0a180e3008e075c03492070fea103c2248d49279234ca938d4af016148761d792049f773eec90cc17b02d23542909c1fd198948160fd8790a313157c2b0918916694796304860306521a2a8f1c6090c06478a8f0c08108aa02ca6f6c55f0ac207f48f04d339a6637b41e98df0a3c30ea42f251d78c422b828e6d44d1ac9365e6958d9b042e365a8ddc1f103993eee7dd8d52a32b0ebc3c8518d8ac21594138826f0399371e30486030d0d36ce6d985691b8d46265a185a5167927ce4f285a513e545de66185a51999368e6d18d96993f18f43208c9e9baf35542438dd6a2e736f46f082171a8145ae0f89190a263157c2b09117810201fc2f141b18ac2158c0d851078ac2441c2d885a31a35441e2af85612ae23442870c66d1bc1426e2af856528b93fd6307855f0c06158c1d28dc5880a0d9a689c5a519bd340638b83af23f933b60858dc499d70ebc2f14ce7a956338e1d5846898f731ec5514cc5875a1e42651c4d726613286303860d0d0d32366648ccd0b6232ea63dc6a5196131e663c8fc902ee3a0263cc16d0306) (ReplayFast.packedGroup 6 0x3504069809101a202e41a5855f0ac232fc38c806117320cbc6b48d451b5236b46cc8d171b4a0ae424b8da119b608fc6d1928905323eea030c7191a82034c048806113ca0cbc6a240618e32148465f8d2d1a462014048806100ca018c05c8801065e36a46cc8d171b4a0cfc24b837329b21f8c00681c290031c64048832f1ad11c662908d2d012220045cc86af197e1aa438c8d23100a426ca27855f0ac22f9c5f68bd31a6235aa400cb9913e620046be82b31ba120065cc83271001348e35786b51a4612ea290c5211a8134b626780d11016316e0488db0899f350426785470a43037c70c44cf9a82037c35786b5099e12ec2908d111c31133e6a080911a5a34bc62d8d33099e152c6b44d338a9636a262dc0b90696183c30184070aa236c2267c53101ba034c048806100ca02e42af85610a9635146cd8da5197e279419f84971a2e0dcc62d8cdb0fba0d4c40484ce9a5f34b46a080df012202e41a5860f0c06100c6d38d771c12384c24b85451c2602e470a83d709023122696cd4101a6037c2b08563100a0e142148d4a9a470e7ca284bf5829e066a20ec14f2911024604880db17ea035469189e51a5e519c65f8d3f083a34dc2c180b9213634b42b4855f0ac22aa2048cdc701aa02446a7441d883a3442048d525012134c605c834b1b72160c6d940918122183c35a946b09f134462b0856329ad32fe1d68d32992f0cfc1b847998f32048a5fac0e11bc1145e1c591b688870e3c8db40b99c0e5534703855f0ac6533c05c43878abe15946ef945d1b750d9e8909216817302e40ea8d310abe15940dc8e051b7502e66988e071a2202e42af8563070e0d9ca3281511baa34ea1b3c3871c0e34442af85631abe0d9c1fc8dc31a750e1e1c38e070abe158c22183671c0e34448f980b90a720fe46e18d38888702e41c385391a62381c68891f30abe158c65f946502a236340b48d38870f381c2af85630a2e381c68891f30172355c6888e0723e6481c6988bf5070e110c6b180b902860aec6ba8c971ae6350403487f502d2350c6ad91131b15350e8f98d4302a24e2c6ca4d43881635746a88449081e19b46a18d5501d649a264bcc971c0d35d66888e070abe158c6e194651a81110e6b180b902860aec70391f30abe158ca258367010a0fe4a338d7300d21fd42218d3902d205ec6c64d73806a00dc0198dc51a49358e7028d809aaf03446ba94670122532a1c3c3871c0d2fd66ab8bf51a7d355e7038c971a2134c67038d110abe158c6ab8d3128ca34fa698ce071a22355c35786a90e3202e48f9855f0ac60d9c1fc8d3b1a7234c437e85390a222a8a6abcd5717eb02e4703817b02d2358c5fa8d929aaf02e47038d7302f605a46ab8bf51b0935ce6b980b90d5e1aa438c8e071a22370c6e48d5f289602146ead38b02d2363a6e4ce070dfa2a8c2af85630a220d9a6c6cd5d271636326b9c0b91c0e34448f98d73197e370e0bd80b89ae702e47038d1123e6512c042938b02d235ca688ce071a22370a6e2cd2d053234c26e1ce070abe158c3018dc30c1e37126e3c0e301c235d44a18dda9b87381c35a944b0c1e13e404092589b2f386c0bf8d5e9b13157c2b085b10b52271a6c3cd8702da05ac6fc4d879b2206146c342ab892e0aaa6c0c049008e3722248c4911c1935e60a08de69aeb038ca3c4d71995616946544d6b9c3a51ec70748019b8220046f24d13820232da28bc3cd06cd02e605c8db11c0e145c7038d6b0a8a353c9e48d129adf43847144d138c06183c6894bb5976a2a8a6b5cd111c0d352670b840f1c1d31062a58c409a67157c2b0868323f9344e2028d128923386c24b8d78824311bc24840b99c0e183c35a81211a9234cc05c4c978abe158ca3240b99afe010c05c86af0c12183c2af85630d5234ac0198fbb02ee034c0ba954d1b56367c6d491f3070e0a548118da7085a36941b394cf1b3a1c6420783cd1b5a051437e8c969a9304846a44d67a89e2aec6b0ce2921c238626a4ce072386512c0408085291134ce68983f909f1346e304855f0c0615842ef92050d15344e2af856306cd127e026810b093d048670381211a230e94a254cb59aa636ac0c48d2a991703dc405c157033504867038db102420e1e1ce8d10824304841c38517a34a512a1c3c545289601cc7fa849f021635f2090c60f0c1202e421686af0d6a157c2b1812128960d9caa68081010a0e1c8d283cd0976522429885171c22386406c840f08861fc44058e210272125c71384cf0a1a322a64dc0ef0335325e2af85611936325c2d185a708892fd60828bf49883053c9174bf5a8962fce042811e97df1abc35a804d00a212ea5f5c04b261d1ece11687b297af0eaca374bbf82a60eac2744bb58abe1584a2d47338c061cca1f9c3f32a691cce3548732900b15842b1880495c3133c2ae84d2893f15942b1803b093d27960f6823b232125162af85650d9d250e048925a837f076c15981be927f09645cc82548db71824301918d0db645ac34346db8db6180c9089643123307c466246db8d5e1aa470286da90bf16942d18aba8db7310438a45f98b421c52176c2ed1bd2290436d82af0ac2159465a86db06120bb42fc8e290c1218442af8561188209441378d010bbd200615c8d6e8db7246468986db10020c1c48c8d130db6200417b82ed0d5e1aa438b87150ac22fbc4a089450abe))) (q (q (ReplayFast.packedGroup 6 0x23cc1e7894a87b30f64442883d0e4a0ec43188041241e1b1c01888fd1266247c64488e0907b00c447e893b0c9a1b6441e87ab061e23cc48d483d927600ec020887d11061d543ac8b03123e18c463e83bf180a157441e8fe90805221649b83d9910a0f6455d8af511e6254a1ecc031110a243c8cf887d0eaa2c0c61983d891d700f401f91ac910b00c444288eb12222bd447f88f3807a00fc0028301224d23ae03c8031002e072c36387250082483c7e6890b121a18841d886070c62240446e85091292467447f88ab86124ae2442d19f10fa1d5458188ab0e4a0ec493a88849157467c43e875516061b1c01e803f000a0edc3148949261a4d6c9e984fb05ee30147de9127128d221631888e4876f001401e803f11ea2bd41bd912711c50dee18088e2843f46c410cc757160900c610c88ab0a1a226410c88ab0d8e087c0188b0510d644148bd4031913200fc01882cd007a0a8417b92f111560864363821f0dca0dec1db88e286f722ac10c86c7043e25241bd480182ca540a1ecc9c912da1b3449a437b84321c944558031000a483497882cd06f61acc4a99275076221cc38a8631104a168446b894684334bc4018821908fe255a10cc21911d624f2131c8811072479a10cc9d30432087c186803105ee2004aa491d1110a23cc1ec84cf1392098c8cc89c491e70bdc10f95490f9620943e482790dca22ac01887210aae1b2442a846f11d6279c4da86f1076218c44b988d70b4223c600292b491d711fc01848018432087c455803111ee26744798cff04c616844788645129a207c46b88008433268c4558031043223dc4ce86cb0e6a1cdc31b88e506a6144c472866700ea010403d88eb08d610ec86f4219843e086436a49d3806200f401f87c49347087c31f82f7060e58c447b499d91ee133c477494d843e0c3437293e492931b945c44935807e010431a857e925f18fc338492d8c5e4112493c30d05f6349a463c279170d222631591bc88ff00f401f89e087b301044e9920f13cd0dee01880411346483c978895286a30bfcb18429b8dde171c38942638b8e33fa10ccb8b043d00c610f88c713ca0a6c10c899d0c52087c46386bf0db200c41bd888925e2246c101962310e621c44358825104644141a883d9123e11fc49b863f0b622ee45b7870126f2051413143d9904a155c39092af07b249dc8da892f0b4224d4993892688ff00ec02089d916aa249a1bdc37b04320bfc4ce437b843e1c8410c88c70db20a6c2ab8af50d7e48c4438886b220a0dec23f885508de4bc44a6852716aa252223fc2bb04ee09f21bdc8c70536086410f923110e2208c39086d90aae2bd435f92810e064c041bd885504ee4bc40028a4f069a25321bdc03d008211fc23e8f6485372e3c438882310e620e410c899d0c52087c46386bf0db200fc020807900f600149788b9b277615f431686350b42179c38086ff057612f413e86b30d720a6c4a58953128e130431f866f129a10cc1bd8948853705140188af5125a222449b84cb0c7e19c4131c26305352e6e4c689330232253a5c7c219118e1afc4ce89f38c520bfc39449a3a5e2253a4ced2f111c6087c5f588c692cf18fc30d942c900325bc47242199346133c10c803b008220044b38637077e14542034801843e20041838b8f0d8200f401f82a1133a4b1497889f2971f4fd44b1499d85762e6a4b7c6370a2a00ec02083bf080d20069fa896e8433087c01e803f134626744008353043223d449d92f1060e2554150830d05f200ec01f80412082429c7518323171d08664ce821911c2046497888e28433267410f8c5b06a6133c01d804100f201ec96283070bd2086449b4c5b933a0d4c267821f0076010403c807b02324bc4962830712a617a410cc63f0b6256147568219216520064d1899d099e273c9788800933b087c4ce89e5925a2bd4978894a9347268c4f692f113c92fb601d80411d7e43941e990f886f701dc00a837b25452fae57a88e097cf16a44e249e1860e1f124c1c61b0e59087e10f9141130526ce30d886c930701dc03a807900f652ca3c7c35301563a4210fd2f1043e1e3a4a8ce4b1e6605a4791438182823d4210fd2f111560e0410f851f1545087e10f838180ee006403d853109d60e042958983092a0df44a88119124e26cc9508934936713244d9495180f6006424a837d0992252418b91d912a226ce1b790ec9307260c92e894c93070464294892e870324ec03b8075002a006403c807b062e44f48ec86f5228a27841c0812b136612fc295898306de41ac7d682b921912d661b7916e93e7254c08c893693cb24f408c895690031f7c08c87e3929e133c4ab47df9266133c49e47938c4218a4477478f928226944f8811912b11db63148d1c8e331b2493246d196b2219a290c61b2339133e3688c668367037410b81b30f261e3c3e7876d18e6002c056439d873a48d211fc0330086517a054c0052959018603080a92a6a03440e1c0b10c1253f2054cc5b00c2034405494d50d6e157c2b286a900c6070ca2e832d054502a662d80610152018c19781c3a8da351c06c8dda8153018406894d480cb10646884063807615942b18bea80c3350406e84cf1a5a1484691880500c237646b680dd1bba125c0488d9b01a22fd406e80d31a8e034405c834b1aaa375c0b780a91b061f7c205926880c314846968d23100a) (ReplayFast.packedGroup 6 0x104362862100d600c401e803f059a4834150827705ee0c140098015122d004e166920d0d66004c33380410ace00140188077002e01e403d93050e2a178caa383b71079004e03a806b0062006448b890f060a004a00cc075040a01e401880170396148c02086c50c42001403582cd241a09dc359871500323f344f48937076e0c2c24789bc803301042b3807900f6178c01f803d059a0a8417b920d04ee01d4102852300821b14310806b0026005691d9243170d004e00c83b10c0a00fc01e82cd05420bdc90686b904ee01d429180410d8a1884479801500263fdc1848165247a2e1a03ac8f3113d01064798005006201d401d8017007e010403c82e111fe253c9dd89350afa18b40e5891b128e238c13a895304be11fc4aa85c5149e02ac0de8e8488ff23cc01882e111fe01044a788e3007e4eec316895304be190c002857d0b4224d429186bf246e4de2170c7e30a4600fc020879305c24eec47782fb126648843e591d1107221dc23f89cf0f1e2724321825f0bf111fea48852285c31f8c291800505c223bc49a88e111ca11fc47a82fd2442472c884447f91c209e401f8041000a15f42d088f30a461c7c01888eb0b8a218a170c7930fc6081429182fb08fe483413b86910c86097c2fc8847222a1d543cf82e10e5a05dc11145f9a41a1acc16680050bf219c2348c52305f61f8c348830b24424fa48e888770e521a5c4c6447f8a460bec3f18031002e01e40e58885108e11fc348830b2442474443b87290d7e1a5c4e74691926618b449b447f800a01ac03b807500f201ec333864304be19c434885a113b6273cacd847e910b148c88a875524421ca435f893a8fc700c444947938a4600fc020861727761e4a34bc03f008200142be85a1277618b429186970d7e498c55d87cb0b8a473c49b923913b91f7e13c89408f8b1e8c439872c8ebb080417c958d0eba48823c7c0190761148e00c88ce899f3c4486a822f20f10f3e3098402836b10dc1b790ea836701ac01889170b421694acd890c80330c1c01e803f0f8a00640d983cf036a133c392803d00f201ec96285e911ea26743ef85231ee100660d9830711e606d400296130d664c8c300874f007e00f4150832500f201ec26792c50bd21f7c03a801927ea11ac018827500ee13ac3c7817d0fc506ce1838041216a00ec753803f20860064267803100ea005c03c807b258a4fd42f481cb04ea11ac863906120fe42f41e981b2907b1294271483b82f6059c73347e3807a01048a59009200a3cbc8008487189d1f7e018801700f2072cacd4231840a08c23c7c953157624dc08c899688ff148c5f343058062081410188dc836b01ac23f89f10032133c4eb807500f201ec96293f50bd211ac4f489750b622fb200cc1b5003218bc93640198fbe06d4a8384cf00d601d400c807900f61e3c4d28963132e1bb4292830512f211944c9837f0bc610cc2d18ca321d20dbc4c3478f80d600c428f891713d21f7c0da950712ea01d403c88fb04ea097c3c743058a4a00c400b801900f6196418241b5836a1f7e267806b00f201dc03a807b0a3e276a0dac06b036a147c4f8478f807601043c741b58a3e4b1403584cf007a00ec020807900f617a44f485b112de06d47b18ead030e0c1c85945238b6216944ee43b78062005c00c807b0a4a196437983058a460df4a2241b580d625d41a989a480d70edc18281b50c9a01ac01e803f060e23cc15082bb10761b643f189370fbe238436086190b62097ca0647e3860a06d4035831115ea254c47193dd0fc520ee1db88f308fe06d432688f512762f644aa43b790760edc182803100ea00fc03c8275207920ee035830513ce20ec0da43b780d60c144f381b5076e20ee12f88f68d7b05bc7ea43b780d606d401d86bd1d3223dc100821d076e06d235ec075060a00c403c82748d2300fc02095910afa185cab643cf807a00ec01f8f43043a3952182d2c5060a0bdc035803d007e00141509127127a0b344ab8af513d90c1696281b5060a08041dbc64d00d623cc49e954b12ad0c1603592c511ed06d60358031122a4b140da803100d62454487863f11ba0f3c18283b6879f00c446e890f0c7e06d4002803d007e449c1dbc8fd2c6223fa0dac00500d600c448a803d007e0bdc89388fd11fe2bd423f891080d706d435e806b11e61a441db83cf04be20ec48d43b78d2223cc0da86bd00620edc47f469191e606d435e806b00621a4448388ff11fa0c34614469191e601ac30d883d0d22246a41ec1b50d7a01ac31f83112a8a238c57a88eb11e91af635e86c70d8a24d44c6483b836a01ac30d863f007601048cf831111024b1c41c84fb2aea19d20dac8f3036920be3638c28836b01ac018882f1202241c47f8b0310d644140da482f80d620bc4a5923712361b1c65e482f80d6186c348c2fd07b30c3c41d41b58daa23f2035c82f07b20f34018806b11e606d444288dc876f252447e41b587b20f3403588f30c4e19340da88ef129e080417d8690836b0f641e6806b11e60edc17f86c5079e48c44359105233e246a035c06b002a004c00c81b487b30f6441e88e8905f0f644cb43b7806223cc1db82f706f61e4c46e882f1077081441d43b7807a00fc15088e1059a0eda41ec3d910791a461878690910b242c47f88fd0d8a2522441c2fb0d2120f60028031120e258c49a898d0d8a)) (q (ReplayFast.packedGroup 6 0x1474370888b0c8a01744ae805f12fe46c443e875512ee1b1c5f1405f8d9a17445c29541121e137c4ab405d806600dc313805d12fe174431689252422239c481831104021eac44087a312c501768d8887d0eaa2c0c4bb40018ade22dc45d812111520dbc8c3800112561b3432286e11102473c2c285a1110e21f43aa887f10061fec363846f2b5245bc581926709f612f448e928d08b1000645d812111520dbc32286e1230e22048e785850b4221fc3f68589260e1b340198035115e0004460837b00ba25844468635251a4d548918eb11ece0fbc47090eb0cda421c136890480bb200c23782b72b39000609088bb06de191437091871102473c2c285a1081615bc000805b00be01740198667241e18b490885c110de20cc758876f27aa02ec78442b7856e1282457c31111fd22a698388ae8243048428d89b082434ff44f58039006a266c363851d1302147c4f7918710fe1fec090456f8ade4ff4466456f91521884362856f104e1ffc01c80350a3622bc090c50d0241116616982d1122e11642aa496385fe08924acc51d12f5255e169871a8adf00dc01c86c50add25568c283de92a704dc1588123297645624a7c10502c9004e0098c10929b004c676494b8026308a4a4c013176515de00985768d1f004c347494780262d321e1c013078511b6009846c840f004c1034941802655e222cc01308b124f6009913e9277004c8fa49378026544a49ac013226d24ce00994348b2b004c2ca49278026509a48fc0132855246e009937e88eb004c23a426d802609b248bc013250511de0098476922b004c90048418026210242cc01310b124460099100921f004c8ee490d8026440a485c013229900be009802e8113004c04442ab82720aaa483c00506420c94aa7911d05421acc14087150ba21b3a47fc1bd11fd240636291c091ff16d48c58b1891fb004c1d591d2824704dc091449d8d8612720d7c60d035d0b8e1cb82e28f3b190c3ce45178092145a1b8c15706e123ee314892691ef1afc98148f58d924a523c9c6a518750d76362835c80b3001402c409f813e1e4a1bdc43306f523ce0a4819a91df0524a4443478c160d1a476c6c324ad23ae35f9336878f0e2464b4079878e01e2474c0d32345239600292d691c7001496642a3800a0a8a154c00505510a9600282a491c305440a9871a91bb1b24ab44817800a205a3b4c6c90ed11e7630f879c91b7545c8ab41618c6205821aec71f06b9233e31e9232913f1c848da4899800a23b2449c6c127d5221601c94a090db0014a08486189fe4af2400c013075e07ec8f645bf83ca16fa28bc0e30a2d1c1e383926082c7004c0b191c286c70d8c46d880100a2012c1e2842d0caa18eca91840900da006c45a88b3112a230c94588811072218445180b10809218621d861d0cea097c44848018a4e0d8a204c6010c0a10b21b1c8db100222d40108073114e22e420488a306c610c445684fd06a64372204c8011172229c45a886111a6188444288c3169222fc20488b310da22b2204c3bf00a2013c010807100e654bc204860126ad221640083bf004201cc318935690c71a9c35584ba90c3008403983bf0c6e4d5a400c8b510c6200443088a69003221400e801b11460efc4004885910a228c4538863116a140c442806f00da10c40cd9463060240ac75a818121752216036801b0c6a02c4aea4863a52e234a3f1c051009a11cc37884ba8fbf050c0a087028f3f2f343ab928a8f27004c106950c8f1f37fc22583bb0caa158c2b080b9299a0d2c21693c913b11c160a9946f0e0a1bc4271470582a64e7a36ec42b084a1852153c005054d1a5e25492e68d2b1a542ae8aa3097e2a5a34aca8114fe131c544414b829604a409684b72795172e2e592248d23004c89c45f9882e0334064846908c6026c32b950e8afb004c9584371a34a13a2005c7730fc202f400583708a4704f41604493867e0e241ac448d87a6523223fc03301a61d4a23ec08100fe179a1dbc03500663902054c15301510ec636e84c716dd0dee1d9864108250d0e116822b20c90c1677c8eef04523c0a170c50f0a0a340a13ecf5d02f63a9a0d9c39306a9069e5538a35061a292a062c037267901ee09c812480f3082c06280a280ef10ec2198c0680eb4234ac08ebc80d7124c34a848c8083004c04491df03f61c5201fc62d0ba254a201ec2b1242d00ee002832305420a940f98031834e06e200cd2c51991005e2e48684802b560419b401380d623cc00a80130fbe2562009c01504ee09f4002961306520c7403c8031002e072c00980410ace23cc01d803f00f647642f2889904f223fc4aa837b149e16940de8d212072085c82740159132005400c82fd0a45005600c80410a4648c4435912d007a21c44118015057601e4018801703961b1491086df03661c0201ec01300622444910893a8033006401e85232586010201ec8f31236004c4aa86df006223fc0358959002a0aec03c80170396148c02086c50c42155c38f887310e220948e7882310aa557c527959b0b4215ac382847d129500564798015113d006647985230a1a252a00ac03f007a0a8417b852300820c1400a827d0d6600fc01e82a105ee01e401880170396004c29180410d8a159c035807b0612006448b88fd1222485448785e92b3648c460e890c80330c2c44c401586860b6a009c0750a46) (q (ReplayFast.packedGroup 6 0x323455685a9155133b61d0922299b70eec21645b3894a167a2d5c5b30b7216ac6824c6798ce07840f490469947328c84b8fa50566418a651cca31f2e0abc7c64ca385620ae482a4c9785620ae482b4c8d8b624492644c37d04f531ce0228c72982303846084c7d8cc249fa4e8c9d11821307609d8c1c97db077c0f28ff293a303945f6447f806e15a41ca89d0817f11fc3b780be98e701240238f8a98cf40fc0f190a098b7013c0f6808897b307a45ec438193d60e02603cc07154506fe09e813b02663dea0cfc19f037d2d464b18b50988b0acc1614c3b987643e41c790ea98770e641c590f0986307cc0fc82a0985330a406d80e31d2530a673a80df200530166028edf01a639d2611cc23186230a2619c43b086e2962618c0df01b238ba614ce7d01a63b82611c0db01c6035471c49c595ba2712385cf771f663b443858fae983b050409a8f1481cf012c073808898234d949b08ef4980f16a4b144c0581b603547194bff875e13a25fbc9d30f552fce91886c526d104fe09d813e8f6f082c929825284cb1edc1324bed81ae3b825f5c0431d9d2f9e06b80dd1c5d2f8e07e812685570114155413f827e04cc7c04be1826a050c78b44438092110a5ecc39b28e12f3e114822d1d8512d625a812e92a704044a94bb98c6236ba5dbc6cd22452ece01c929a9737125c4d64b8f865e0a8ca2e80252989230616488c0971b180c30784028523001414886ba971741640ec907a971356040588635293d2dbe0f681ca807b04cc158803d169b52ec1604b4b945a0c4450a4b498156282a426c9510302213259ecabb087610dc6224b358dee12ea591c17102ea39024a8cfc112a10026115800896333ba477982171c6d2b9e5738b191d7a0f447574b1987a60f548714ae7a1be3adc1eb90f695c338f42078eb095bb3b2c2078f6695af07840f2903c938b3d547658f2b1e323d2409b89c48d7b1af474c489f8c8e4fea34cc64b0c4e0bec10184e50e5a1a6444f8872959340cc0c68e8090b340cc0b98f3c8f4f1e9c22e845f10b21a4413883388afb055407b857c9107080c44145ffa25a441413c830d0bfd27c6002961490bb18a442e49efa5f2467a009c04b002527b608083971a26157426949eb827e050c0a28f3093d3183c304842c93cf0fbca9a49e58aea457a4f0c15709c527769c681f111cd276e183899293b300a401182108ff3140494587f91779275e25f92d325151c662858718919f40647af81671fbd213e42788ce835706ac0e749d38dca1b843718bce939f14e47f349c981560ada467c8cf15e5271615993b2937b3cf479581691ca926d67f389b182ce3daa075c0e901d60ce24d2c3bb0cb610b24d1c30f27ad267656e82052a95266e02781f10111265e85a95ef217916fe0a085be93270b3436587350c0644ec39b92c5131a265c152899326121c6c36781f70bc600a45f949978d660a04367920a93272634a4180a902a600a437881b90e02021c2a784e2931b0b349f982a101524bfa4c3c21d0ad228124c0c1811ce125fe81a8ebf02d23fba4bdc081010e09d24bcca3b0622288a03bc07717fe30aa03bc07717f610dc5fb49779faa3f9c3368fee919f2b241888ad8909f213c4674975807200dc0198e8292e725cc6188be106162e324b9c97316ae0c445d24973861e0c345a5496f92c228aa4b6ca1312c70c345144961861e0c2c520495d831e14f2351c7cb0d452566013802d0421255e043808309c524ce32587ab163246643728bce90f3235c43c881e925715a41ca8810924b091c20b8614919f2b9c1858ad6909f0c3c1868ac68fb70bf4568468f8332065c3ed894909ba154c34747db8332065c499894908ba50da3d3c45f08ba1a4438d868306710b7616e86d481430284002808303ea52b4152470183720b242bc46738c9257222b6c6c3176d13f636087db104615b438081ad05760a8a1edc4f105e50c0e42f93ed27bd006696f8019258a2afa00cc3db00320c0c89d92df05da4bc49f3933f124a144c2798be1035a33d45c68c7b11c61b248f786ef19f50f6e495801909fa0c0c89d92df000a4bc413f8925035a0f6c5738b3515ae0d4c3648b0d23de209c59e87ff069a463c59143db89fa10ec0558673172a0d4c586940307b519ce21d861d0c86255a00cc303227624ac96f82ed003232ec97892c527ce4c9499f861d16f2144c18484f311322c543218cb11792238c0d680ab0402097c21d8221119e1e9c661884f0dde323433949578402097c9f1822092574b7cafb8a6a924b0c0c44c933e922f13f49764905955618fcb188a369207021496c41fd83ee07f415346458c8a139247fd5b113c50d161d4834506c9239e15182810395222e07494808fbf04e41c6849715c1134e09c84d3240601ea3ccc0e30e061bfc3ef92c88f2f190421b888a81771404602400983b21e5c3b880bb000e00243cc48e182a6530246ac30f2681230619988bb83e60a8a45bc6ef0b8a1b3438a48a98606460a446c3ad08d51f1631382ff0a1e1f14888488b8a765784337483384be464a2e0c58507f24c522c2c0b5016e008c994456f806600dc01c80351e82390c1fc8f3e89430c547fb44598c364d34945437b8dda1c5a15bce611d76125c75841218126059202fc8572316461a02ec0f104e900069fe88cd0002147c46a4001917615bc090800112b2) (ReplayFast.packedGroup 6 0x16562ca8dac9a5b34b469b8f369a5b34b40bd817f1d6919d69ed86749ca7186430f8a049ca30bf463cc2f9141931de63c90331d7a05a47f64c7198ee31c2727d457277d392e0b489769c8f0ebca7685de94c727ec5168a1514c6290c53482fb0461386e166833a9bbb1b2c39a40af815e24da6a2cd451bba3cf26a2c17f1a89374606c80e51df5249670d8dd090b7249442d4e4394f629e45d08a7484fb09f480b4de79bce360a720c9fb05f2290a71dce6102f63c626b6c1e103b640ea602cd6d20d92f9e5f38c049c7306040be8e549c6f143c2868a5a9c6704ec09a8f189a97352c0b481671c91358e7f68f6f02de3af2689cd131e4e358c7e24d139a26358c0b48e509a27344c79b484d8756100213dc27b2962213270dcfb320e20acc84e4e158e921aea704cda51b0638060bf8dae9bff05ec7b8427b8a3e09ec2704de79b8a05ec6d7427b8a3e09ea6eec1851eb935160c5901684f7351413d4d6d85663eba13dc84d04f644cc92c427b909a13c413d83af13c22f965f295fa96ff05ec74c4009a0163b9c6ed8f8300123ff213dc84d09e237745bf8315226609ec376884d1ada048470086cd02253776899827b270e21325bfd13316fe09ec9a786ed109a1d3c2788de72afe0e9c3488ca3aa3e0ce213dc6ed109a13c413d8ddd2baa100418a86351bfd09ee42684f1269e09ec387831f16cd1c3e6c18dc50306369213dc6ed12ae4504295827b109a47ec0e889db256a1c3c6514e079eae2a02700c0931a4237feaca957c9bdb024c17381649bcf44cc9c34de5a05a378e75b817b1ed537763a784f12751328e6198ca29bb740447c182b31ff931f68ec8c7c9bab19b486f48599baa21647b7816d1e5536362008637252e10141de8364909b147c4268d458cce44cc2958ce2909b1384166884c9327059c0be8fdc909b13848a0913312ae199c13a934f06721d3429584e10dda255c6c980a9269e4504426913313260d0c1d780b1004e0094a4f94b5288a456a426c4e1059a3634295934f0cce13848a086ed1a0202a44ed884d063e35126c6d34f09c2255c3768d93015226f241dc83b1e5935168ec895725ce07446a28d991b923d14158906688f3447c20095d508f20e9c96843439b0625dc1a181671b1911de35486b70d6a11da6ecce271b6205b46ca4be781c22f9a6bbc8591aee370a6eac85902ce05fc7f6485990b23f224dec9bd1baa48a26ebc16f02e23a9a6eac9bd02ce05ec7384c119f723e4c3368fb293a330444e84dd1a11241c484e8fb31e16035c09b80089b930ae415990989b333ea47c882af1f35356e16682a29aaf0c5c13a49938a3e356c2708d57132614626abc4e10dda470c054852b0cce44cc6cc8dc71866355a6e3c549269d350e6a18ac9202d370e862816b1fd934fe6a18d3f2029010607880409ab7356c6e14dc59d323afc3368eb69b5f36bc7a74dc38a3e13826d7cf710cda3daa6adcd5b0dda36bc0a98541052a138c94385189b73001414a87149b5f356c37691c30151369687b908d0cda43fa6d0d08d1e9e12248424d5b8a3e14ac6ad4d99875611aa6c9c6670ac2157c6758d609ab7356c6c5c9db0a31356e6c98c330cce11846abcd571ab6362a6abd02b1aae3cda6c9c6ed13c20ebc190832b0e2a1d3c355860b09f121465f288509b1b3d3c3368f709b173f947b481672055356e0bf816d1e4d26d64da902c93633614805485190a240ca1a1c9771362360a182c343060a356c8404d859e9e059c7ea4d83a296402a6bbc17f030a05b47914d75a57e4f0a6b9c1371aa90f3e30383ce9adb55342034d5d8802009c1e094fa9947328c6a24d4f8782028a6a2ca35147e26ce5178a33136628c26a1cd431a8a3a940b48fda9a8705ac0c28d428357451c0d582a69a1f343c6ae818302fe391a41dcd4f107605a47234d69856252126b1c16702f639b207dc0fb1d91357674b817b1e99101e301860f07fd0f8e301860f080d00c601882a485430fc41f1403180620a8249fc611127d356e117904c9aaf05cc7e24cff8d7e4a4a619cc3319fe10cc5384d558566002269acd351b412fae0228bea9aa301cc03784e698cb0a041534b23809201147bf4951810201f4273443f8d720a9a13dd2a718ca09ea21ac435087e29c2428c8511e5205a4729484d909a25445918e631e35353e41d8f1e9a9739a40bd8f209a8f340c603861b23921cb2692cfbb1a56486469281671a5135160c1816d1cd5350e0c08e6e9a7f39fc0ba8fc69a6f39f40c4902a9a6751d4698cdab1b3e05e46bf434386860c12697d3cd13d134b672881831ed1343e8038d0f1e5d349e0f4876582821d92632d59b06fa00b40e54afb95f6323c57d843318c93486a7380b29a3b3d640b38fd896cf348468e8b671c82063479d4d219a4206040be81851ca534867ad817f0306392a5b3c18b16ce39fa68ece7916ce3cca60ec5b10b5231b20dfcc1d037d3466089963e9a2705bc73e40fb82f605fc71d40cf81f652ba04ec09d019d343e0c48e74993f18fc64f47d9804a026c3ec4d059f2a424415c9052967b2cf45514aff8c36187c57f4d039a1e346468340438092011c0218eec99eb00d401c80331c9d30a66148cf497d701245f541bf837e3c4c09b8f3099ff30cc52f4cfb809201147d54c2981c230a267acc2901ca037473e4037806a00dc0198e42991b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158472389db0a32199c003954d075e12e4898899f0112018ca9080cf1719018e23c80072a9a199c4cf8561104244c41d784b90112202c25486b50d6e13ec08a83bd171a018c697819e877b0ebc4cf86af0fae338c23b40af887631aa056d11b045208b4778400788f213c400340a3a0f63e4c7a7803d2105001e23c8007015e055ca9d86f10e1a324c2d084fb0cce12f4056922f1016380403680e9222e276c190851908e60efc293852927b212941de8b6903e20f3c33589370146083c105884f12e6097c3cb8a16815b001c05781572a76276c05643cf9ec23aac0b78fe083e31af47a740ad88f202bc00381572a761c3428c80ad245e380423983bf069a129440581f1069614a438888b70b4213ec13f8e5305ee3ab4396896310d62ac452685ff146d07c603683cf0692353c49b40af815e13c423c419f80a627440df849503aa07dc0f8856f124a39d421a8753094a0492057c19f015e52ac05b80af033e11e4a558667000e0ebca9d80830bce0ff43eb946f029a4f244e881590262129475c89b50b1a19921b9caa30d4a312a0cfc007075e02bca3789bc824b38cc3b7877d0e16049442581011e55039e19f838906e502be0578d8b08f102be23c84f10cce02bc00383af08f21f5c0cf40cf8a4e4e92057c0070e1a136c37883af019e0264003870d09b643040678007075e136c0cf80e713a211e41f483f90de21c346498711037e128c33385e308e60d342528349136a02bc332c0090b9e3612057c04f015e266a2e7c6651389067e3788c931379033e003870d1d46001c378870d019e067c04982e6833f11e406783fd0de2001c6498711037e13ec0fb856f03e2173c0ea807f2792274449284a5033e2712332c1671eee3f5c76d8d551fa1067e492805313a2002433385270a523ae421a866502ce1d4c1138f771fae3f447e58795033d026617380930131128e37880070e1a033c31a847907f215fc25189f0819f11e41cc86f1192502661738099019d0b9e089816505ce4f621ccc4f11379001e3338399000e39e21ccc4790732380425380a909e20d0a1dbc16f12ed0e6623c8dc5000e52ac40584f11c95070625e94ab17e6492c06680c9086e14ec10588190c2a20e430b8635191a4c5a003c4db000e48bc00381c11c0237120efc84b00161e0a0e0c4790de236e46d7816f09e225da062c32b0e2902b626d80e90335001e2548006801f01243af80690faa1f9419f93a306e5001e23c86f11b7213643338495000e360c7c187d71b160fac1db80451d023cf481a900b204204cc42581e701ba2f42003c0c508f2199c6c584d90fae1bc46dc81df000e00365bf8f4e800f0fc41f58bb709b21bc46dc84950cce1f5c0038dff1d7d001e0708135008a199c3eb83eb19ea0f340f383991caa3d941ca87610ebe1d4c3cd876b0faa1df40928007001a003c056948d06ae097c7a185a322be07047a44399826a0114425817b0f06538475741df9b7238ea062c6f11b7236bc01a8c11026a011424a884b0f061df40ef9089211e038c1cc8753018a07a481e829320f5077e608849508f21bc46dc8daf10961e0c01a813501c2379c60880451baa43e46c583f921ca537c0f281df214a0a4c8254dd583ce19b422191b721d60e546ea83f92985216e1f8885a9c97392c6c14ead947e2b1452a8cf9141911e623c87332a0a389a742cc8d19bd1c3e2528e1088f311e43878e85075e536a742ce8508f23ab4a5592589d5b1c3c23c953b02a62162742c70f08f254ec0a98be49c0303bc40542e585ca0ce2671c42119c51c3e23c94ab10163a1438784791b06369475681531c013ab66c18da529565484700470f9d0a11e4a55880b0e1d3a1623c86671cf3149c6734e0988e6447a638cc71080111e623c8ecf0e1a3a8a23cce091d9e1c4419c870d13b63a1426d86f109b21254a82819b01de03a40548d6308e611e47568ae71d6a3af48468e791e1d3b3e7428da513b6541275acf6f10963eda704c3211d0a1bc423980a91c121c3442c8eb517c92fce55186a5150100ee18f803a9113142c44442e38a720b8a204d2e308110e0609d838092c718845f9430b8616258a419c61f1065253e04c894e9d93186c98b452383c2148a761c1332615393e0778e4e9bdb04446f6493f8c1224fa5f1c13317c53ac60a78c9a97c304ec5f043bd877a58ba748c6b101512536025894c91bb142c46e4b6d8d922db207fc03501fd11b6318846c9927054c9ce4c6b992610cc635447988f235747584e8589b2199c742852708c24ebc7484e858a4e3a12738ce71042e3f2a742c4d90cce4ebc74286f11d8302a45f24d3d82da05a469e4eb58d76044c6f64eb182264c740b24eada2ba565c98e94f09d47136c8604e978946447a749c72d0d8e58ca748d54d07c53a161d58e8381ee11a23c9caa30f2631ea73fd4b117c939f68418f93056241ea671c0ed19c538be71781891d8139e63bf87830ed61dccb00825f11d139d68058ee701ae00226ead0e51baa4212737c2b1055e3e3a5a3cb4716f258c45a94e6d84563a2271bc3af0e12139a6c6ce3714d2142c5454c71a52e0e9c6c695e297db2fb47f881e11ffd307660e8c708f8f1ec43e3892e9cd7180430382509cd3186cb024e67a57e0bd2204d38d03a60a0415143bb877610241ff4e63aa3e2d9a1fac3f51d7134de50989631421) (ReplayFast.packedGroup 6 0x9dc5858c1329d232a436288fb178109de37d84950a0e42347b790a303ca04f416387bd0efa12a475a42418de2001416687150b8e276c6298b13183232e492282030c4a0b9c3a085271909071600f84d90de203ac01f95e3000a0b3438a85c70b42276c28c8099000e0bdc12081c529d209dc29386c70e420a5c36386271bde1cbc5028c8f19de21cc101883e852f2be447d8bb0838b1b1c3788005059a1c5405484db09b21bec9ba85011b423dbc851886b03ca04f416391050f7a1f043ca87b9238e293c5688b31038a099c83b80d1133509063788005059a1c542d089db097a09046348b2d185e33cc10188dd05ce1a8c38c42418de2001416687150b42276c12082e70a4e1bc400282cd0e2a171c2d089db052e1042173c9db061a28fa14bd245052e281464c820305cd0a5e0d082968823276c53442e78c561d0214bc879193909de5fd8def184d09066008c370a4e0684606401f813203ac26d86f109b218c49138277000a0b3438a85dd0ba2090400f964308b6004c4a4899b049e262c4ca89910612141c24d401f84821bc4075809904ee001416687150b4218c491384db09b20bdc00f868b0c760a5c1738b4715950b9e42e899c852f293c5a989ef1745090607586f1013209dc00282cd0e2a17443189227243e1c844ed82f7162630646428cc119720a5c10186e10c4a116cb218b77178e268c120427781d618c426d86f109b20bdc17386c7000a0b3438a85dd0ba2143420886572c86116c00989491336093c12988a1061207fc13b847688230b9c28680eb0de2001416687150ba216843638631244e026426d84d905ee007c345863b082225cc22382770eda2b3c23b427784ee4f6223bc76d086a2e1a223ca4f15d62e945ab919b24e910462868631244e12f49ba886b10ea44143ac84110612257419c4411a3321eac527869d0dca2cc49f48ac6803f177422d8677129252bc00f821122a50ef613c844685cf03ac31892270132276c26d86f105ee0014166871505ce2bc459d88f90dc2252422d964315aa2b9410290b111a90b9e07586f113b6001416687150ba21684318922701320bdc14b845b2c860ef4a8282e6877b30dc6838be9172647c4aa442e78c62116c345863b0c16590c37887150b42276c25e86250d920c6c19c92e5069615ac40f8827220a1ffc245869b0f56018c4b78b4e852f136c4698948848306f4208954881330c044ed8ccf0de203ac05484db09b20bdc1208005059a1c542e883bd0a32026458a8cb118aa32ec48088730fd244ac2938c8681331bc400282cd0e2a17442e385dd0b420bdc23c8477052e06ac32b82e70c0e19f4735825306424f2404c885085cf195cae396430f6e48bc173885088f3300c6f78c38877b0bdc26d80eb0de2276c6678241000a0b3438a85d10b8e168431883bd134e330c65d89491202116c4399643239e2de491c8bc8877b03ac26d86f1000a0b3438a85dd09b20ef422d94b2877b0bdc26d80eb0482276c66783bd0c62590c51484778d8e2584507847714810ef63788005059a0ef438a447784f21db221ac62114090ef631885c70b42256c5798a4f175a252493a845b10e6590c8e7923916bd0b7e012962c852f2d946f78b948483276c5624125961e0ef460b40eb860203ac4ed800705ee12f414b82df031e54141208125161e0ef6656862927c221ac2ff8bc2824b1b1c09284348483090460b42df859a0ce418482df077a2a1a21acb2911f62f6a1dec6c715a228ea16fcc1718564dd4435910510362ea214bc9db000e2af2120cc2b024b4b2c9ba40eb800e2afa067c64b052d00fe01f86cd241e0a3495b40af8ba2546c4a4400f85be305c605941b26e9001e00380af2136157c2b0866706520cb418f8d0119be16ac06780b90072157c2b08667092a36f46f48db119be38640f181410122301c21d800f0e1d033e3338d01024a338c49f40af8a4e03ac25380af000e199c4ed913d024902be07584a7015209040678007065a276c057951f1d2e5602057d297097a31c46968667167a02bc2068afa848303ac25380a9000e0cb406785152b0230cc6f240af815e31ac21b8c4684770ac47aa41c1aa3e2162075c52701d504964bd89c109d5045628c950281d7001c0759581065a129c28c8ec081d7001c18f8329022a03ac0e083af09b249a48858e97048208ec67b84fb0249070600380cf022a012c8e2910b2706090411d826d09b6357427d84a7094a167c092c4bd0382390a08ac529019e045426c83a7000e0cb417b81252a3e13c42004125894e02a423b89b4822b14a4003832d022a547c2788e7e822b001c254832d063e129c2528329019e096c17b84951c1202a427d89b5086a049407883fd24b63aa400d863b08ee136c0208115077904960df8beb184611e49158a7b14fa22945368d4b024a1b1c31f87510ea511e694f8de315ba05ec570447797e610dc53d8a7d1cd229e21f4d19f145d0ef617b80050e2a3ab42d0830b8c3645e44c1419f8c3654244c141158d5a399a067c667000e0eac29384b0818b18fc31e8ab880c70c2c1888a12800f0c1c23c80070d5e018c6b083ab019e199c3eb8d6f0abe158435484fb05ee12f47148d41022a351c0628db0822b05ec6b240cf9b7251ba031c667000e12e41d79131133e022435b8063296207f2031c66708f2001caa686a90c06)) (q (ReplayFast.packedGroup 6 0x172a389c6cd0e2525ce62f8af5175d25be3638ba692c71b1c3628c1492bb55cc68f4833ac9255cc419466faae619ba4adc0d9221e4d8a49fc65704de52da427cd4b109d24aea8b961087f702dc058879727860fec318809707fd13a60a98cec81d703ac0a984e891f7406c857816d02fe060c7f08f611d560a5465148dd8dd609e442a48d59ab2367a468cf5d202e059c7ee48a5804a45a412a45cf8b9e0022446d241201509960f282648f6f3a9c3db90c490f32dc4a31484f9e6239dc0b78fbe8ec335143b090c4909b03c4938484b92ee360c0b48dc4904f071c4f0481f9d56420c06e881e8c17035c6b940c3a2d2030a302c6050c161a12410c005054a1acc38a46ab8d561ac438a481fa1063ea478290991ae6419a40dc28b235d20361d589e08fff35d405b47f3800a1c521dbcdaf076e37123f3d0d31f6e428c84689531fd91f7e06993b2822340c40888fea8f7b2f8409f8f388f3b076c0f290508f3702e41a58b8c8f13249c27c476f8ede132460f476f994a332a39dc08500fa11a22eac4d91449174e4e78fc885c73a0429c8eb682c717542e98088824702343d9411182d23aea060d43908c102f6158812280f301e48e18163017a030405c834b02220f8a060c6a90c061cec70387bd1bf102f63518078811f0b345928e1a80f34f9c03c879b011e243405e93c91a7d02f63de9015217e050c7ed8eff01aa06543c4876f26c6102c297408fa34201e4047879b0a5e10a420593c92a4a02f485f90151f4242ec75290b7072e038c24b87df162e203405587f2817b1f9c552408fa34214bc205879b00f22a9c5528a8f14061c8417f90bf202a37dc7d08eff0286035424b8195216e1e2420c876f217652e406080bd05c6023c3ce47e785fe280a3decaa505fa292a3dbc183202d0fb61f691d4822304840888105223a1e4a3cdc0792a010fd607c83f48f2b04e43ca479781e60fd23cac1451ef511ee23d90051dc640347c08d731ff50fd61fa95348e83125c0ef45e38596022203cc5e30f2a01e42f9874109f21aac39b47958be6178c03c874109f21aac3588d77295a021403e890308d2107c3b694f71a7d1db6a7e80b08bc717ccabb85e30ed32b240c081851d791d866a2903302fa3dba2d5c5ab15751d4635e8abe8e830efc1e284608e33141c2808cc684c7098c604470f81e64e1a386c0810fcd1c2e4e9873e8d7b28ec1868a508ccb3a6c72f82b31d1517e6849905d05663e7a181c63d060511ee23d80e101aa3bda23dd00501ae3b8a1dacb51142507ae53f81eb152d0b860a28bd8824b25ec9da40798be6049403c890d123614bca9286550e161064103956516ce444c47188990d7a529c37c420784120c4ca7a40798be601e4092c44b0a5d01e603c8e1b059a17e2050d2ff0d66447203cc0790cca1c3c39c80a1023e008c1da82e12aa634fa050c70f1aed01e638783c50caa113422884f929e202dc210847b014209bc10380790c0e00bc19d812522c235da050c6b10d72114422680a101120b2c38643b5a3c20ed2387c70f0cca4e2ca9a8b6686930e941cf83488e1f11449c3865516ce444c082833b0d0258fa385c451089a1c2a386c31b066910d6314843486d31854a4f83688e171a4438d86bd8d060cea238c73f238e192c3268b6a85c334fc1708505180211c463f46ada5762952170c2e1190112e625c8ac08d47389c71085351b611a7688b888c853b0a7465384c7097e333234dc46f0ed119de2828c608bc7178c86245f38be62f72335c45b08aa0222332c085166d18ae0f1892a8c4b0414b1f45f98d061c6a2f9cbcb206214cc81640af8bb602ba2f1d0c30a6a405a216caa30d4a31ec92f8c13085a32ba2d5cc25199116365618a5714820464546456f90762fb40f28d4a89b328645088119142512e64688a5484ef19542258277243d12c636c874681f703ec77242138dee084a251caf51469126e24d84a3045208b471844a39cda38d224dc47702de11e623c8229045a3b5223cced704563f3a23bcbcf1e8e08ac76243d781720f5c1e88d38888f18243018d1b0d0910b61ec8b72882303b42fc42e78cae595214bc3af07561a22120c1532bfd071e1d783ab0d1904960e3825281d70e9c426401f81720e541c48e0e802718242af86030aca426c3678688801f276c180800f0de2007c35480eb0e2a177436d86090c22180c26d84d90a520bb4120868b0026094c917831b067103ae38891e2801f0c0400385291542007c26c85610ac6001c07591c30a4e0574a58837f0952158455982ed0d6e157c17b82cd054e25148af8abd1a120494286800f192e28ea075c519003e136435484db0de20b34293871528961adc898894508d20a9ca908b8c803f03ac00f84db09b20a5c45a890e852f03ac0038aa084ef08dc21640eb81d61bc423988e281d714a44ed80ea838b195466d40eb81d6007c26d84d9038a0906487826f1142234c448885d11290716075801f09b613641398271296503ae4ed801f09b61364003824101d60712120c8c304d903ae17b8007157a13fc36380eb26ea21ac882912d14a21d14528830f144507166648cc7182e26641368b7510ba2c3a075cc3d173a2cfc5f882050c5209e42f940998c621a2a00fc529003d00fe28692751202281200fc30101321bc407580a913b6136417b801f0a320b3401f81c50482) (ReplayFast.packedGroup 6 0x184c306860718060a54123860b046e0ce2305c247000a2fec601828f2bba0c1c27686bb052a0c0417b860a8583079413391f90581182e0a384f10dae13ec19c81110cb6182c8f582af15922d92305c147067213ec13786950a4e47ac3ca424797f6300c1478307052a0c0417b831f048e001412195dd028e13c43058bdb17a1090e121831a8c1713c40a3888d024632841d6946f0636090c32d8b170c1639d258bc141162d301e210841098070e645fdcc7706021834303951702ca04145f24bed97da044c3a4915497e31ac4a564bedac7e13d470a4b8b81720d2cab29577080d1e763ce8b8a97d3194c31887971d521a2a5f0ce090a5d23de47b8aa097bb35046d881691b292f6e446865b0c1611ec73a4ac9948227dc51f863f09c90abe56482b1055e39647b981691ef12b2656482b31d123fe40b48fce8dbb14a434a409d8c2a1b7404e4b4f947a131c5194b17826e05147c04ac99efa39740b48f748dbf2b2436f86e515852b2651e86d9148129c65088a41147e2b244fb47958a5e196c36b84b30f6a1bf44bf868314e21e545a7929e94e32a94553875714e11ed65128ac314162b24560460b962e1ed43058fd102d23a3a4c7c98f19692e8e3c886868f6f03dc8a747698ed21eda33fc6790cfe236a0c6d5051b4a2aec0c68ba30dfa43fa5ecce070a0a141c53448f7954628745528a0311ee2a725e9ca1714f629dc53c89fd11ee29ca5c6c5f3171a43da5e8caa315422a947348aa6817f319c8718ebd1e1e43bc1c480be979f0ce4a1c85f29617149c12b40fb81f62c2c71745d38ba63faa5e5d0671b923ea25e4cb3703bf4a3c0ef4b4789c214b46734993a18a430c29990bc91a323444c98b471e792f1e2788760958f2b1c4de447996f2163425c862909ca526498943e587e60f94a814477a0363d840b38fe0845311e423b8229045a059c76e4bc3965a2f060568a1c976f17cc3c94bb1a2a614625d6ceb302d23f8a5d4d4ef031518be34693bd0d150c16970832118fa0b7c8ec81d30ca618bca8283050ba924ae1c483931c1518be317873312552e9e1db8abb0dfa3afc7f7816f1ee12e9620f8e82974743ec75d81891ed9204e29e85d50b1a204c326899f22f9172e0d485ca973b1eec0f84ad58d2a2b52592d50516492e5e2708078896f03cc3b6953480ab12dc02a4aebac860c6a2e7c9b50b9e2baa5cac9a90635163e2c794cc8f770c6c0568d37103d1ed676d81691c79000e12489751852099c3dd87b50ed6000a5c9c5f317e52e366198aa096cf2d9c66f44cf820a048210acbf30baa133c6468abb14762a1c559821515552e1e003827a96932d2415b8a968fbf292c5018a5f0eba28d23cac795169e0b8c2e98ee71bb61f7c7c1499d930226725a4cb4914cd2cee55d8b3b14452dfe7a58fd302de3a523cdc79b1a461a546d48d8f02d234ea5bcc9f9141e27dc57a8a0a96ef03bc4dc4b75991a1bf455d4247848e0c6a5b9c41f0f2d2dc62ea858d06220c3c5154b6b800e2d925b3cc8d16cb2aec51d8abf15ea2942381c6d9280a1c0a336d08b0cda43d20efd0251e7a3b9c7c1929f03be409a221c1dd08852d8e0f081e920952d7e01a80391ec91b2e37886cb1bba003c38b4b3d857241624c0c98119aa3f224c0c16b1301196e8088fd702d23a7a0c6d0a31eaa062474f418b8cb62d8c0c6818b1ca905e65af8b3d02f2062c7954b639d4e06247ae4b5f9fba3d740b990c496b32e5c8084b51aa3a09f2589cb131a0a3e74159905a9327264c0b88fc884fb09f471c8e81030e3cf25a7c2e302d2174a5a3c16b1e5519b633690fc967b3dbc7f6817121892cee056912e966f14e4b208fea965b3d3c0bfd00b02fe4232563c4f117c91eceb218b2c842f434c83b90a3211a3af482482af0452085c56345cb8b96072a091c6072435029e09180a7042e1ecc76641239c5a048c72b4b2d8d161a34328964a8b97172c0e94b259f6e41dc851908d0c163c3a58bcf7702d239822e7c38d0726436a0dfc9d1037e26c42e789b49627341415882af1f0d11fe2c891ba83c7078c23f4b0f992e39bc7cc4b0b830605fc7154afb85621bf4a5e447b8f2a064423d4af38a722bae1c8838b21b104fe5f0813e8f7b2bac739448d9f8605cc79a413f827e1ef409c8f128007011c02280031f0a39647c6848d1f112bae5758e4502d23c72575c17b02ce39924f5caeb15e50e061c09029072640721c0c3970722407a09ec38113d604f23cac1430f2904f6806813d02823ce257cc38d0726435a579cd1d20252bc6a3a8d9e93db14e44f648a5849e03bca6292bf11492bae575816b02fa3c9a575cfc502e23cda572d05f215608bc77f4ae181e235d256ecf551fae05bc74f46778a0e19da373c6e716b12b5687d8f6d1d7613c40b78fea95a310dc8564acfa1ce125c7d84837906e3062565c5070ead22264448bf8843f1b6435f821e888b0e2c2224ac98c9a13924e7c081016127164e28f53201e05ec74e49c59be605fc0c18e48906716a4419499f8dc6267a4d3c6bf1609101622b86310809268e72d8ea084ab197412a499f8db21b945e940758a1601d247dc8fb21a5267680b8ea702d23f7232dcebd218a061c7b745cd9a06342a1bbc65b06ee1734ade4889a5d2312237fc6bf0dfd16662cc8888906f20dc665499986de2d8a3abcb550eae4cea4bbc089121e))) (q (q (ReplayFast.packedGroup 6 0x1667f0901b02d23aaa004c6530c620024960809c8013109432a8421046e1a2a001c00501fe0a3c07584ed0d76577400180c100b20a5400480ed23b21d241df93c30c2a18c431a85df12fe196c5ba811081db03fc0a38005051e03acaee830709da13ec060805900120c0417b862501da001427d81110d2a12b459a8b65018a11e2075c0ff052a000c19c80c100b2002418382f7000a070463b925b012e03aa0e0cbe12a220b0463b40038182016407f829f051e0a540048301060e0bdc18f8243000a13b435d874b09f6000c076c60b2785000e00284ed0d761d2c5ca81472bba095c150874b063609340768c290492196c58b888d03ca00141df86150c6a0fdc4ba8211069a12b42ef81c11096000a108c5d30cb62c5c29786f9081610a42c081c1042201a4a4287e5180a376c1ba8169056d03b6076885a85430c6c4468bdb04962de47388c0f02d23aec15082e284af1d2c3c9424384ae090c060805901fe0c1c17b82c10e961d34054879717250b069e48be116e62f442f9824109d20eea12bc05918ed090e06080590012544463b8be917c10846024804519f62c8c29c8fac83830e045798af91759052e33c8b7c81d713e435894ad242a44f44e040c180b203fc18385190181000e18d8227000503062c28c76817f36641588b3c80b303fc180894f051e0a540048307000a133c27882df2b2a13dc27a81470d7601645f685290a5645243a58749070a0ce45f580bf0c6203ac0e080c1184617cc551814b24f22a3c0c182b6818318c410840bf8672030405f94b117b22e320e0c1fb08fa2d149ca40bf8672096c267826f017e07041208bce83832b9c53140bf8fbe287202cc00501fe0a3c27a86bb09e20c1c17b8059017e129c29381c104231cec9c5411389722b1205fc0ff0602253c183805900a6044c082816509ee13c4267829f052a002417b852f081603ac0e0841f07da1064a8b8635271604c4ad082111382089c34a80bf1d76060c818421197ce0ce418480eb0a5e014c082842f083e236c30b8635271656845e8814b0a0e140438c8ccf25e6098a02cc1130012544402c852e8227044c293800501fe0a3c27a86bb094e13c418382f700b211840e0c5f317a10166180800501fe0a3c27a86bb094e041427b84f1129e0a5400482f700b20c7c5e781a711f50166002834d05be0ce418d865704a601640e7411381fe044c27881c129622e4a0e0c9032715052e75e90a321f6090c87f41138a5e0c0407f84f709e2253c0048113287247fc2748b92822714bc18082df01fe04140b2801b00120f0c147894f053e0a54183852f000a13d435d84f72b2a044c8ff858f0d19044eaca83dd0672102c0a384f1099e19f420c8beb271604c45f982110636089c05f40ff958e0c04183800501fe044c27d83f309e2052c18f958101e22b845f483fd07f2198432f8275288623dc5e98477136a10dc3ca414b82262b1c07f8009000a052c0e093c30e920ce414492a88383044c18385188297044c2788ac707e603fc9e48009063a1d3418b93c3016e02d4294852b010201f40138025004604ac160812186fa06fa089cac70382216407f8ac727920024180800505be4964abb81211bda01fc0898bed0a521d2c1458257039617cc5e140ff958e0c0418382f701fe547cac0885909f60ff43058ea881ff2b1c9e4800906020c1c17b800501fe0a4c18e82c905120b2c21683f309e2274428c83fd07f24eec3128477034e1d440a5857f068611ec297462589f6454c305c63b08f115fe4da84ad22c62f22216c42d0afe23ec42c81a724b255dc58585f28aff00142978be12aee458c5db442daaca216207fc0ff06710b865228af514f903fe56393c906020c1c17083f309e2274428c83fd07f22bac4d88b5903ca2b1c9e4830700a6002418082f7085a1e4c5b580fe885b14bc270866301fe10b2170c85906024964abb82e08583072c16081d3010e322223dc5df0e1a17a448583ad13490b069c68c65253903ee3338d0f1c9a476c07d822d12da0b021eec62d0c624e4c783868c86d300a408f42e1a9562eda157c2730c1a181c48781630d0a0e94b1a4247872e2be2121c03305c1084666785070a0220da004c60d0c0e0c0400282471d524f243cb92bf2b8e020403e8211052a0a3c14f8147099e0abc27683f928de1aec2bf836906020c1c19c89d105ee090c1ee870d124a2f4423d800916ca14e433643698e960ce2157c61317e213e2108c2470422183430395c706d20fe430582af17d24afc03f80810f2e4f247548301000a0ce4149857f18fa11dcab183430f29182e1b48211048e4afca55860b0c1a181cae387971d520c1c9e483f913a20c0417b83dd17a226c4029847701fe1d441308b788c17091c9e4860d0f2e4afc30395c704220da4a5583f91d522744180831d13622d6402981e50f2603fe4da85d3166e3cf4712838101fe40c21b4c21110b10abe3068607293e184c180831d062e0da43054211848e4afc03f860d0c0e1e5c9e48ea9293e0c0427882df042252ac5db831718f9091e3068301000a091c5638295051e051c564862517f647ac3a786f52bba300c157865a980728d45a7811097f72b1c56482950671189630686070c492b261238ac7051e18343038301000a1d2c68c86bb09da31da3caca3b19222942305cc650421172e30385ca848f) (ReplayFast.packedGroup 6 0xbcc30680950f2e496c09140eb8026000c00291bf01d6146409e80f1257e189401e8b78827b000c00291bf01d613ec09e85270b1a2de401e84790c9629e41708a2e827b03ac0018005237e146490f852e81d7004c09e80eb0127004c0498149271601f4058414989e2000c3b0413d800614bc43c8b9681db160c4d6403d85f20bfc52a40138006267427887690007000c2b285610abe1824009803d11e605248d292e1245e03bc07a862f037204f201ec013007a053c07680ef2a4103b60018013007a0a7c076813d8abe15842ef80b906960cb409acdf122e6281201ec0030abe158407685df00260c8435b832b054e426c8af8ddf1afa37a46b2803d1c0503ee917868a81db000c00986090c060cb48d292e11745026e304860301361a1a053c07300e21e4202acd3d1b22060c694401380061adc02a8013065203ea009c0550006157c2b080130bbe1abc30480ed0e9e0c7434b944f014d03b600983070006157c2b082f701da337c5da85cd0a0e389c1f980ff89e22f7202ac0030abe158400985df017200e4030805506520c7c84d8b991b7635f46d88cdf1bd2380c0228135072a35a2076c55f0ac2177c1768d611b62337c70c8abb15662ed42e68b330a6e1b6432240558006157c2b080130bbe01546b080a38abe15845598cdf10be2aaa02ac00300aa3444a2a85650abe004c9d281b9060e1abc30482f701461d3c2af85610bbe0c740538b47289d029e2af85611d0a2aea051c0610abe15842ef80b900720d2c1768d7d1b62337c6de8df1026a2ed42e68c8d0c562b2c64a405580260c04001852b0abe15845b34013800603b435b80a301fe015400980a681ff1adc07dd09b014f051c1534055814e028c25480030d5e015490a80ff01da0c0407d83e5028e349207dc611093e13c44a68be7028e04f407d89c48147000c35780ff014e03b430486b50d6e180c0518013054e05a4342921d036212ea0b4c6af0c121ad43018689036212ec0a9953a8147015400186af242a03fc05380b90696183c69183ab02d213c4abb80a304e651fa0b4c3ab07ca51bc69240ff8a4e029e00186af00aa4854053852e819b01bc08f40a7800603b406680a681db479490991e2819b4e2405c834b0d6e180c2b282a7128a525ca9540a780061abc02a921505da0c0430486b70c06028c194909b04de1e3c1539619014e1a1490e93b1034e380a053cb99197e20142108bbf003e2faca2789b71a69028e00180550c12180c34383390137484c345405580061adc3018609063e1a1c3458cc503fa0eb40418055028e13ac691405580061adc3018609063e1a1c3458cc503fa020c03f83ad17fe4e2402a84630eda4e2c3cd40558a5614bc00186090c060c7c30886db0d16108412983010635000e001830106420cb419580ed00aa03a49e491a525c223cc4058bf5180e028c0b480e917ea202c47992e1234a029c07f80cd0136179a0b4c52729f103fe0b481c08137465c9e3809b2c41033694480cd0422465c2f340a781d22fd440588f325c206ac293847329f22cd40e08add0b222e9a051c0a3014e4d147359642814f10ac8cb862e81471a340c687b3035616440e4862d166a06e421f405581da14a400180ed000a015400192e106420cac076832d0146093c05380ff039e06ac01493be81ff093c02780050dee09540e4820b08ea2cd435d82831281029e001832d06420cac07692e101462294127828b060200148b18007094e02a41408283051a029c8b4963e8147000c97080ff060e0c84195832d06020bdc0518eb1029e074459284fb0f761b7c73e8a7083a30da40e540a3a5c206343ce8b2509f61b7c5bc8b6501461ed412f84d8831b4e3463281ca81ff03b400183212a1603b4001800501fe01560a4805481ff000c183830106420cb419580ff25c2043c0e891a505ee0634317863b164a13ec23c418d81ee2fd459284f107e62e7207fc0ed00060c1c1808321065a0cac2938473000a1bdc32893d913e20a04141828f25aa03fc59a8379031a1a34091881b2a4e454c5d893492a0a085a0c6d2d50cce48bca4587972c7e029a07fc80b094a03dc40d821281db000c196832101da476407f92e10a564d14b1086610fb1043e14582e681ff000c19080ed23b20cac1968301060e4694970837118fa03fc9a3818d1d62053c917810f042b194c317410f83a2179c0e0810f169e207c59d8d991cfa0ae4928418d8a564b8463e91a523b200140d5818d0bce3a0c10893492a0a1f9c1fc83fd29da0852108c3b70f2a0f3a0c6d2e118fa0dc48d291d90ca618bc3cb86dd16fe126c2ea40ff800603b4180830729de13c427b852b2a9e03fa087caa3178244ba07fc37125c2469419091d906560cb418285e71d060632076c00306560cb41908301060e0bdc076810f01d24f24297837111e62fd421080ff09f6090c0e083cf03e22da43a881a70cd22c2414e82110edd090e215842102462ec211bcad7290908464cf84e4821f03b4001832b065a0c841b8810f27121a540e0cfeb1f6a434484f89532115043e001830706420cb419580ed021e13ec1b892e10602063c3c98ad5114a1a5440940a795ba0f3c0f88b7915ae39c44a980a682d32e9c56e410f8a5e0f1408780ffaa0a1f9a076c003060e553c1b894ef2a0a2b52075c473223e586a060d3c5274e4eda04ec40f0889)) (q (ReplayFast.packedGroup 6 0x7c0a88d890902372c47f401f803e018405c80391c3a35ec1098e0e81db2fbc02080a700a2013c02680550ac2388c6e68e0d092203b207fc06500aa02e41a58407010a03fc0a4946307ad0526020855f0ac225c44b585a512d104d6028804d0082029c5f781a71ad6013c2b0897112d603ec2608dca81ff012c02889e900aa02e41a584070082029c70b8d4d07a235244af406580aa1ccc032409b808203fc66f40658136151c03240ff808215842af8c1d18de217c63a409b80ca015405c834b080e01048e1851b12a252c404d40fb8082157c2b08c4c814702e40428217008205a2042c0551c4d019602a855500ca0214051845d008202e41a586b70abe180c2b085652386444c9c5808305461794a9540a380aa155422b845f00aa470c04dd387131d02160d880fb00aa028c88991c280cb01542aa8065029201042af856101360a540a3945501f6028c333845d23864e2c041829f0bca0212051c0550082157c2b085df1c4e513c05140fb80aa183c2af86030ac607f4ac940a398a231fc2858cca813701542aa81b108ae026cac0898e813706c402086090c061a1c04d8cc503ee093202ac0410d6e157c2b2805500e2007407d80a30a9e4efc0dc8003055103ee02a806d003602c407f40a380aa2fbc02080a700a2013c02685611c4235f46fa8b9b1c2102665f78041014e0144026855f0ac226bc4e689df10be35aa042d44f028602e401c834b1b6237a47148df101222d8c408405580aa021419782550415021612a84f104ad015602a80850c061aa40e4873480ab015404c814f010a48bc05180550132021402080fb234a51ba07dc6030c121a1c0208d611576513c14c8eb10269028e02a8099010a01042af85610146177a075c1d11b7e07946e040a3829e182430180fa8133095402a808500821824301809917ae51bc34580871b26028a04cc09906760a6407583f3026903ae30186090d0e157c6b093b119e233f459482ff04210266020855f0ac2177c04d833a80ab015404c8157010a182430180eb052e0964917868884b30104970879081d70954020855f0ac2177c12c86b701d5026612a809884b31adc154409989e2026212ac0850393010400140558c0618240e480850c060104304855f0ac2177c3458cc500ca0fcc9708054849b1adc15341c98d0e06c202ac1c9008215842af85df00aa1824301868b198a07dc0ea89190cce02e401c81491b0237848b98268810b150c2a080848363010405c834b239a05a666f81518082157c2b08c4f049903ae0d882a4810b144c2a2808481cb0cac19680ea810b13c4042816901ca164c04286b70abe159412a945d02a20a8a12bcdb11bfa05ac6ca4151810a03942c9825501e20544a9042558c221adc17980410c12157c30185610d1603ac2ef82991ac201042b0855f0bbe2824555803d0421039627880e4849b01042af85611965039604c808589e22f7402086090c22039414a80eb128603c4a908b99010a020c223805d063e0962075c0410c12157c30185610d16177c6b340e5849a1adc072909b06520a9a072c3cd00aa03ac298804101720d2c304855f0c06158434585df1ac22aeca2782931c0a0e1c0728047139636cc6e740e5808215842af86090c061a2c2ef8d6101ca02e401c80690fea112470c424d808218242af86030ac25604345851f0bbe0bb46b080411576157c2b08ab3157a2a1c47a8aaa84870f4470c421789023882109c481055507060e080b8842302e46da85691bf5082e35b909b054507f62c991c2801f135c007413581720d2c2af813483a3076c0ec8dd2839302446cd80dd1a55070624084891abd06c605c834b0c0615940fa952a81cb02446d380e51b35069e05c855f12ca26241a989aa829324ac05c4143828635e46d440eb81720e441c98e1280ab51dca34404180aa05240208157245e03ac02086af0d6e157c2b286a9034e0cbc38a86cf0545069e30186090d160b3407581490d5e1adc2af85610d52070438a40eb8292010402a800f101a18240208603065a1a2c020814900aa1abc2af85610d524b841958ceb0e2901060a480eb034e0104a588168808301040d383f30362547c0d38e1a8363361c69841a7829203ac0a980410756015409ec00f09c503ae0d3813d07e6010602086af0d524ad2020c1b102921c4402a80b90696183c301804108060724365800f0a3203ac69941c9829206c40a983af00aa138a020c14902a60ebc38880550d5e182435b855f0c061584354809509c60104007868b03830a8c0fb8cea8363052438886090d6e157c301856103fa0a9c675909b0d1506ae0fb82a2834f263c5c591c2828705140a18d9c831b365c6d4413d89e2349204cc8d51ab235fc0b88d5280ab063402a80991bb1015602a84f11715015604c813d00aa06362a0814882d351d45788d2b02ea35fa0a4c6af25fd015602a8d2b1b5605dc6bf413d813213c44c780eb8d5e1aa4a5891130e2d02662a4924d0d521abc38b832b01321adcaa7855f0aca1b3c15440998c1e1ad42fe409380e601b423540138026024c329809901e202dc3188ea88133024c29480eb0126194c04c80eb0126004c0018653016e020403f83370c5e0c5c05a8027004a551c295837c81d7024c00986530f2d027606c809c819b2a8c3528d70812b007406640938126004c00180eb04fe) (q (ReplayFast.packedGroup 6 0x92000c4f1004a13ec00094c30a36147405a81470b0a2d244ce8111016e260436c8295019a1bf432d40018a3a03cca6186fb0a62051c2c280e5059a4c241d4940126e600041b085d9004e00ac01681cf023e31cc03e81310192308c088865b1ada0b1c3e087bf236e1e2c0ca9022816f29ac50789c9153502d64de80b5016e009c854413584de590c346862d280103ee07293ff280103ce166871b25fe0b343599373054d030e18088e48173007c07294010aea0c044c640258a3e0092053c2ff018500fe102820113f1009628d803f004a016628e8058811f03ec561405989e213ec02c801504de590c34686170c5a168404780b9014e00f4061c2fd13f1029e05394990eae17dc53689fd14b22db453940a794ce2a246f78aac802b0c6c05380c305ee00544c040c381e612e43ab8a6d142e2cc452240a7951a29f45628a6b14ae28a43638bbb014e030c2ac9407157103ce0798ac280b313b4278805881f72a342608a9a80b3007c180898511c609fc9e086f905e6501c02c40ed987e0be45a040a785fe36da02cc70102460c8c151403f8a36009401f80590a3a483c047ca8b158a29ec5348aaf141a29541d9864b0b310166012803f0a3a13c409a80fb01da2b1201fc02509f614742778059007e39045218a2d14b629ac40e8a5c807f483c002829b059a1c6c2d080b9011e0bdc2d080a7007e09bc19c8309233224cc53a403f803e1684313871f06360ce412d814b03fe050c01f8def10e629cc41f8aa8828727fc50c8a310eba291a05cc0b9027f0bfc507405989e2016209ac5c701c903ee13782090cae0c4c3468251050a2d1202cd20f00b1030e3138a8d141e2ac453e803f01560d4c1d9895480b3007c180898d27821c02012c02501f6016406180ff8a3e2afa061c11709f6146c28e8abb157a2a1c5328a9501fe2c0a02cc0fb004a0164061412f951228f44db882e8257291c57a8a3081ff21ac88288710ff60b5c8c38a6c81d72a5c8c38a78818713c428f851b0a3a03ac5358ac3153629f40618a8c81d703fc5608a8b153203ac26090f481ff18fc27d899f0e7e21f43aa8983160a4b0c4c086bf0b822ab207dc05901cb0b3438d40c3898210cc87a4025804a030c28f84f116ca0c0446840c380b213c4061402580b2147c01240c3868656044de402589e21c6c168802511a20c74194847706861d42012c4f111a226f418e9581268600941428477068626c40e582291445016606180590a3a146c28f84ed09e213ec2c2801f0b4200144ce828f0d7603fc36b89810b42033607d863f0e7e21f407280cd0eaa4cec53340cd81ca29a202cc0c309e201642c2899c80b313ec29881470a3613c428f851d0256001437d85a105ee0a5414f87170dae1bbc00093ab0b0a033419c805904b61d4457f8c9f0ce2211c4228755220a260c39f8ac4819b0444123865b162e0c6c18f8227185222340668ad704ca09246078c730ec904ae278858506022672066cc290222196c0a2805312ea196c088888d15ae091ca7185bf251d030e28d80cc804b4d0c05a80b7049e0094061412194a60c3451e40ff958629ac5628a9b0da22a3207dcabb152a2af454386d114c903ce5298ac115122cc451240cd819a14c4278851f0a3a23441808b5f137a4d0cac080b7016a014c4d889d10102009c011837d025e173c5b28b79027e26ec0ef40cd819a0e62075ca7b086629a2066c0cd09e2234400f851d0a36180430393430df614c4ac087ff016a18e4040807f00fa009401185c5070604ac00084f1039e094c07540ed94f62a645138a3f115e2ada075cbeb027e27440df81df063a06543c589d11362173c056876313ea098451140cd8a3e146c28e80cd09e22342066c0eb09e2560418082cd06724d0c066831b016e02d41258081004e048205cca6b01722a32075c01f2b8d0396440887d0fd21d549978abd14f6460450640cd825a569409740b9956237bc56240a7910221f441291cf0eaa029c46b8a911552215c53940a79506240454540a38992245a04dc68f0f4d02662a58ba4812347ac2e54041826e0102042c32d171d01967318d7680c3140c34c40558c52220a020c1db1889007e02a8085003e1ccca82401f8082007c02a80b90696101c2a9845701450106042801f0172182430180610aa6010434282430135018602a801f0c1e470ca7994c70a9603940c54041808215842af85df003e154c1d78446803f010405c834b0abe15842b2806100e2013c02880a7003e345c6d689c70372368a00fc061012a01840378073003e015402084eb01da07040c6853513150186030805501720d2c20383e301e6070a030c01f010a0184020855f0ac20334282806480c30214030801f00821384a5592eb012236b404c8e170a4e14fa04cc04101720f4429b8372812301048ca40658a0203ea030c055003e01042b0855f00c21a8c066406180c201542ca406180aa007c02080b90696157c2b085630bbe01841e6840708aa2ee465f921312320dfc351814301d62a8c3528cab1906384419f888506de0244a698da880c3015400f87330d46381c042401f80ca03fc2a38041014e0144026853100aa02e42af86a917de03b400f8457026a069c6b580610a120d4cb0b89d480c3007400d80410abe24f44d085a51321007e0768041014e0144027804d01721abc3048099070e) (ReplayFast.packedGroup 6 0xf9ca794281879a0f547278e9883c742241cb8fd50202120465b4087a1123f540c28497210e3f5407794dd1df6374404383cd07a20a02043c497210e126424a83970272053c022895b081649ac8428481010e242c84781e3207a0b8c0f4829920f50b8e022813903c600e41cb952d00d213543f887cf0dfa1124449835a810f021c0ea837d067a2eca15cc2571faa05cc8464281a986421212bd54f1e9e1514846818929de3a6211cc161201506160bb8e98830700140a24161a11a063c596818502da060c83f8fd51d320a5408282e4801b051c9e4800c826b03f49cb8e1e824b190c2d4866f2c9104460cc8197011103c63418554815f1424398403f8a2218c422b80f1165604942aa80ef007e065c05740f1824a00fc2e884570c62135c26f83bf165614441a280af287a13e408880f11bda0a02096c6ed003e4852092c03f0ba214440b0403f807e1a3c5c284570c0a1444202806f00e201cc426403f970a115c3028511080a155426f84dd007e01c4426403f970a115c288855509ba1814202863107fe03c448a81f32a520d94013925a80770ae41b3949c803f00ec28f852909c21a5418b83150baa00fc00f8323063e0a44096801f007e00ec184825b062e0c542ea852903d61bac10285a104720b84092852b026908e632481bd22e9049601d851f17e614a42708695062e0c542ea803f003e0c8c18f832712f604949278291025a07ec2f4913b047104b6acd825705c104962948317138204b44bd82e30076147c2708695062a175401f801f06460c7c07c95150fae04946ab8c5b0cca0fac1f881f32b3617e42bd82e1037a40dc839898720d10b8e01d851f17e614a42708695062e00fc00f83270be61d2c07c9515002627044bd8d57229e316c743887b05c100ee28f852905260c8c18f930512ae44cc6ab827304e200ea170cab502322a1211cc0a718f1052e77882b31da100fe01f851f0a5214ac0a58a3b136628d20a5c29306460c7c13982710076147c1938012807f00fc9628a3e807f00fc4ed8a3e807f147c5f98a3b062e0c7c00f803f0c32052a01fc03f029728fc89d8a36807f28fc51e8a3b142216c42ab872304b6081432186711092211441183b1146614b4517864f2c9a28b200fc315003e28aa01dc5770dda052a00fc51f003e0c8c37680050e2a08e418b89c10b420c7c18a832704b60b8401d88b7149e276c01f923916ba2d5c5ad8b530d8e18f427f9378807f20ac41887550eb600fc5ae8b5716b62f345a9403f837a00fa170c6ed02850b7e32c85b2807f192401f4239803e1bb41498323063e09cc13885770297001498280310e2a054c4a441358de6194cacd859f068e17241be89590295007e18a8239149e1bcc170827104e6194c16f872506460c7c18b83270522566c2cf85c3121604d401884b502a6376c00f8a47002600042868dc284730b7c18f8317062a160411c8a13037a029c83042e185be0c8c18f8317062a0c9c5298a510d7e186c17088470eaa1b4c39384fb05221d840a381851bb50b8612d8a130c360b8452786430ce21684acd829183da0a42170c95d2c910b7e18a8a53064e0c5418b831f1426096c16f8a552276293452886430a52292417093f51496290c1d8940b18850b862928261230625ec4e084e71722155216fc327062a0c7c52a8739035f0984009403f807e06ba149c31511420c8c18f8317064e0b7c44e8b0105260bf417182e11226046448442e393c604644ca42e1840a06f432481af0f5a20b446988cb2276557c45c429393b60a4a16fc31704b6227444a8b01046222fa160c4bd0dfd082e1b685ad108506be19a833b061248b20a8c44b02a218c41df9431041606bc293886e856f09ec98241b18de206c2155d13b1409069e1039643082e069a150caf7258a31744ed8c5f18ae0aac631861f060e334462c82a10b621b64992827f0612205c21142ab93b6317c96f8888854f0c44372960e85432fe45d789730dca0c3413c89db18c20bf433b829daa7e17fc2f7429ba38e2aca14bd35923ed03b649d890f0d15005600a80ec85270bf417c88f885234e34473428f8c521ca2146c0050de20b3497f871509b62522005c0d9081e002a144c4fb223e3632140c68d29920cea13bc2ff141509a608b80c284cb0ed44b08a5684331b1c10c42618a82094a12cc2fb141d04d601487010269095e0de907484ab081446342538a260002128cb5111a1093652a8ac107722a2a000c5430001092e37880050e2e0a240d842498ab20814434401f803e19fa0a5c01f0295002600f80088027007c0094247803e0ba2121c01f0ffd08a600f83fa842f007c1484213803e26a2108c01f07e9082e00f827683fb007cb1f41f7803e3ae20efc01f22a9074600f8b888393007c4c641c3803e10420e0c01f1d2106fe00f87048153007c05441b1803e4f620d3c01f2351063600f866282d3007c8a94151803e54420a4c01f11c5051600f94ac820f007c0834143803e4e7209ac01f10d9044600f93ce81f7007c9cc40f3803e458a072c01f11b5033600f86148193007c35d40b985920b2c49d40018a22000205bca4514f229b408c8a2e816b288c8cf8a3a80b30c2441740258c7e0c2a000c51f0001005617e82ff15dd000627880250002016405a84fb026a147400a40b581f603ca02cc0b50002146c02c40b58172))))) (q (q (q (ReplayFast.packedGroup 6 0x916037807100da01cca5988b30dc60ae4469861b085e09120cfc19f0573078c461419f83c601b40398469057214ac0ef842f00de013c025807111a652cc45082930c3618fc17e83d9033e1a8444a42b986020a6c12881df03c601b403892f104ea310419b425184a21d820efc1e311860ae4037807100da01cc234829f0a5652cc00e801b02ca0bac0498309083e30240ef887d0c6e18d4448875511a61fac45c42b9853e078c036801d003601cc0b282b91152147423242b980de01c40368073003a0a7c00d8165062a52cc44e81e311860c24469882f11590a7e14f806f00da066c2a5829e84f7006ca35827a853f01b400d80b104f50136028804d159e43ca0f8c0510096143487b81f121dd0a6e037806d03350a5e35c82a484970bfc44842078df205220f1c1e300de01b403880732966092c44e82070527143445642078496012c44882ff26a221ac88285ff233e2284103889484fb13b404a8850848f49c413e41e383c6147c037806d048d078e28f865304963fdc18481e309420a4c44a8087113a2284a5b820504f22e7c45c42958a56229a140c2fd02e909ee04a89bc84af194c066424ba58a234a123c19b0025091631f867484870144027804d1f2241b424b9074846f4a2c14d421d88ce1cfa10bd0cd081e432a10ad6470db20a5a0f8c40f004d078e3298b01009601c4137831724fd07163208cd8837f1ba4339418d8db2504c2114189a5f62af20bad32b0e5505c60028937019105ae17e932b27c105862a2826082a30fe4727414b801e092a081c24703f9021e5f9808702064c14094c52904f5040e4ed8aa5146a021c553863f0dca1cfc43e91150206292c17e95491405040e51a8aa70dca021c31f873f11021ebc45a92f1060253fc09b8a1d1236085c18886ef153e56bc501408782062a9c0438301149604a450e8091a282000a043caa102062a9c51a8a03010e194c45a814b143a04a45258315288246cc99c950b25de004c04891a529de2c4c23689a30156297a0a5d1410b7a09bc2ad80130de60b2416591a5245e0852094caa1146a280c043922123a221dc96281291549040e5f98103154104de180827f1ab5040e50189db154a040c54e893f146a287437283110c9a1eac43e87550251040e501808713b6040c525813710d644149788a1d233e28d20a1c1510a5d04de9188aa48207280c0818aa505f228d4aa491d110ee04a693a8a808207276c2518aa2817b168425e9246810f0bfc9628aa480fb0e842a0883c80a7051c094804185060a9201dc333287e178a013c02700de01cc038806d24e1009e71e803b1dce009c77e8041052a05ec765404180763b9c71e81811e0100ee71e80271dfa013c01d8ecb05320a547758f01043a0cbc192800b049e02b446f403b804e3bf419581871e01009e04a8ecb009a3b44013804f02962f8c09b8ef103b62d32013c04d1da2014478484971e1a12540278ef1004e00ec3e080410df6354201dc0511e123c2c1c5804f009a052c4438ed1092e3c3477881db026e014c28b91b71dce15244988439088210f44948939038a248a013c04d1da2014478484971e1a125403780730a8e138a005c1432016021c7c98161211604e4022800b004e3d3c0a78eb117ea48bc74c80d1211200cc1cb803b20fe0cac190907b1cfa0a7c11b403b8286402c00580271e9e2fd47588e9902ea53ac7ea4027804e41fc01d81871d3100ee0a1900b004e41fc07792590205009e0a1900b010e3e4c07e8117006a0584845832b064241ec8418e7d15f602f444e908f0f0a1dfc3c187c30eee148c81e816b00fa00ec76180b11d1a009c9c8403b8286402c1958321010e39f47c980fd20f6420c05e87850f86148c81e81171d3205c4844803b1df654940f8403b8286402c0438f9301fa41ec84180bd0f061dcc04580d3007623a48288227271905c60a1900b0656021c1908e7d20f63e4c07e9083017a1e143e18523207a1e0c3b9816121162bec8478035027201141cb80df236e1e740d181711df605bc7ea94f9287609140c6857322bd05c6045949b11d2421c113847e82d71dcc0a1900b0016469497080871f2605848458139008a48bc0cd9493211203440748e99072e3bec8db808b293623a43ce9087044e068c23f41618286402c005815702c242340cd91a501de06fc27881f082c3050c80581570016066c0778e9902ee06240b88fd48287050c0f18fd48287050c845818f001605744468d852906008c4e781be8287063c0b0814309e222320a1c1610016078c7ea8d8502d6051c83f8f9300060fcc84489ed092a125c84384bd04ae00ac0a182950e35050e1d182392946090c03e814284af0a5438d82392652090a11cc58b084e4eaa0f1c4f102c105fe09e84ea82e71bec0014171a9623d3a0a6c4210385021e00588f3010e061407781f0820705c47ea408782064efa005c0871f26002c0a38f4e801b0eb44cd400b801642340b98fd504ae05fc005c0871f2614c40f1908b0a9e15340a3900b21123d3c071813b0472003477d814d0956421c1c5800b0f1908e624a81e32116153c0438f93028e3d3c0a6d00b010e3e4c0a68167265a3f520f1c4bd0a8a094a0c2c10b25a9021e0c2808704a608e20c2c0870a8208e2043c5450a62152c12b908d0a92422c15c8f4f010e078c84290891faa146c1408a5d030a) (ReplayFast.packedGroup 6 0x1dac3b9823f292a097471f402d800e05447ee810701a201f407a800b01d23c040778ea70066042486183970306102c040840f21720df401680cb1f4601fc080807b02da38fc5b08227039641820b6c07d020e03bc753800702a23f7406880f5001603a478080330212430c1cb81830816103c85c926b216a0f4c040837d067a1dc43e881b302da12fc043418381963e8c08093630ee21e04a96948f03ce076485c8145a18e4544830410980fa041c0778ea7010205447ee817705324312083c107083a01f2083c1071d4e43140a881771fb9041e0a8807d1d62393c9df81091869001e03e954f1fba01f4003810702da3a9a003c007217212cc03e814f0305001e0658fa31fba040400390b5063a430c1c9849500fa053c1b5833f10c60bb424084850aba43140a2807b09a60abc36b86f10dea1dfc3c187d50fc20f1c32382db06ae159c533925515822b0c21a942c85b701f40a7843105b642f2176c007216a0cfc0658fa302020c7486183930272125403e807b196e0abc3bf87830f0e1f543f0880f03660d641e384d1079a16942058431218e42f407b9652800f01f4003854900fa001c1d3814f06150a660a7854f06150546aa7807c800f0544753807d1882430c85e8397000d075eaa78fdc839f1d4c015c77d00f5001e0658fa300fa553c7ee81010066430c09c8495008a42f406f93bf005600a40118109000e1bdc03d8783236e075406e81cf0532075a0b6c54502ee43120a8c07d02a2553c7048e4e820f01f40a782fa80fb01f4861901701963e8c0228107222642540b6853104c215543b4870f07de42d401c83932a3e16fc005416d820e01f4861901709e2431429a8086820f01f480b8fdd133a05b486283f3202e05b48628253249e021a03ed01701963e8c022815305da047ca5880a9218a00ac011899d094e38dc2a0807d294a51ac27090c7187642d437d810701aa00e46939094863b129c054430b857202a206dc2e50041035606d80d51d4d0c166eb8fdc81cf0fcc6eb40cb81ce061406542fb8a36326a0f0c4f10315039e06581471eba3f740bc8dd701de23ba06ed09503c20bec82140cb828e2f1c4684069a276146202bc139092e42d4863838f0066011406e907f060a124c02b87d30f9e1f7407383c70b02160c2d7840b20c2032c0344305808a431c85a84970272037483f84bd071e00cc18287dd10121344b0f85b70ea6036c1979016860b037483f838f0066039c1e385810b0616942d3840b20c24ccc065c0cb01a63c0206ec38f006603740f3875f0ea64ccc3ea87dd0926169407340d581aa4f2478042fba12a076c0f4906113ca431a176c16d27163f72174c28305450b9e2b986ce83af410c0eb906085cb0b242bc82a2834b069436742e38756154c4f042afa91e4ee415742db8aa248ba14fc0ef053d0ae65c184e2855f125c07341a98682106c2b894d10b2206a420a80cc80e307ec038429f8a9e202a14dc5a10f5105fe0ab854902fd09a615d8268852b18cc08b95be8527233c792848c819f1c8406740ed84c2155200bc0170ca2091403f80ec802f194422e8016851b07c4346855504e609c4028427d8246091c650427b8a0e1162136c273033d097e13c82da82e32a243338531000a27fc18392552276296c541843b0b6228c40b88a1904be20cc0058a85003e47620b8d25d062e1a5427091d921ea1a7487e4007800e05c2088c007022100ee003803a849f001c14640b9800e02e2076c00701d9092e00382ae848f001c2be4245800e25da0b1c00702c5090e00387888433001c5934079800e01e210bc0070cd5026e003809a83e3001c347409f800e027a0f1c00711f9077e0038800836b001c4a5419f800e25220b2c0070aed02ce0038946815b001c49d4095800e24d2049c007124d0226003891e80e7001c48d4071800e46e2037c00708e901b6003826c80a3001c48a404f800e2102026c0071221012e003890e805f001c4864027800e00ba010c00701110076003869080373fdc0014007804201bc036801d0336024c00d800706c613c428a8095016626f2003c01d000e021a010c01d010e234c0108007960222fc14a80071166078c461809300a206d2010c007003a021c28388b303c6230c037806d00e201cca59824b08b1007600e85410042234c027809303e222b2010c01d0a921504049806d003600840399297012a0d946908be4803b013400e801b02ca147427888a7000e22cc97888950126014402585550486009c115822f00160c9c10b404d80de01b40388073009a147ca59404d809a013e28e88a6809b001c45981e31186014402780ad1196591c440887f239e208c7d388bf115a01344338c350b421ac42ce40ad800e22cc0f188c3115a0134a8388d325160a4c10c404d915a025400388b303c6230c049806d003602cc451850b086601342a28d12800f146c056809529fe02b404a829b0126078c00e801b1186021c0b287e30a4e001c453843713d502b6001806f003a047c14d806f00da01c403982468127024c05681df003a006c14f912902c9024e04985130159024e0f180ad01261454056819f03be44a20cfc1e300de01b403980ad012618dc234819b003a006c0b2827b223e107c0fb827c815b067c28f819f0a36093c44a81df009e012c0568244849f077c027804b049e096c0cf851f0a36)) (q (ReplayFast.packedGroup 6 0xc200ac32d065e0c9c0118015006600345e591eb05e253bc8674033830a00e200ac04104de008c01a832d01ea0c9c0cd91a50066013c00a86fb2b4244d432e800d03a2433a027c32d2276276ca9c401580c60052019c0f5006a202c020826b00460cb419783270e36015c018913b002b0054019404180460cbc193909900460cb41978327052201040274063865a0cbc41081df0141008e19680f5065e0c9c034807100c6001c03d818525aa008c08680c705de41647eb8efd05b208bc509407b864e0cbc196806900e2018c59e8f9a80eb294c4ed8a5480c72dbc8a1944723b2018c1324071865a001c1358227065a0cbc19382a511ca00c43598cd1275a01d40538cd680d30cbc061803300d20cbc1968041056201c4a7781871cc101d61868259158901c6197832d006601c4135803100820ac403a82d91eed01d666880a714a901c6158832d065e0c9c14880411b3101a6034803501ea23ca034c3271ec23c64197823a80cf28fc2868a3080b74afc114404f809e3ea202bd09921a21bf486a403985de0a1c96a4035865e0cb401a832702c2016c4c280390a3e0a44002873700ce004402b40679b1a447c1df94f3052d015e572805721a500e6193805b130a0cb400281610e6e152c2a4832f008200d4148819701ea019c08f82e9050607cc08880690baa07c438d9309007201c40428401143236345148a111442289c51186c7161e1482034c37b0ba9019e02d832d02c205e202dc32d02c2065c9c5951f031501060a3804125a9015e13286ad00c60bf4515404f8566419a01ac32d006a001a022c4dd007100d60cb806d04d60cbc196802902c200d4193825b2ad6013c02282f905fe306460080ab00e9013e229863506be0ffc2008097298901160538a0c807b00f450640398bae1c6a01ac26b032e0cb4197913b005100ce1968006805300c408f802928ba0ba2016c6ed01524c12008d3c9002231da015c1532aa100466b180e917ea147492594f2800f001c00680d5202d0036003800d1e02036406980d7217a3a9c83f854b002212dc8d28098802319ec108400da792001c75380df217a10842a591a50385001e0198011005a493c01a90950a620cbc00590c3005612fc0068f0101963e8c0038f5d01fa2ddc1928ea7215e022c11687a100f500d600380110056580c01990c3097e00b485e839701963e8c7ae80fd026600d402282bb01ba073a015c0cb1f46001c7ae80fd0266046c00890c301963e8c01584972172125401690bd072e001c7ae8133006a01143bc91b70072425409a81db03ca07a4821906120fe431c0d1859108fe08e41738ad3046a033201cc0cb1f4601140038f5d006a04cc00890c3005a42f41cb8779236e00ac24b90b9092a00cc927832f0016079c0ec81448057004486180cb1f46001c7ae80fd007200ac3ba403981963e8c0038ec31eb900b60038251006614c4027806700ae42e41cf80112186032c7d180071eba03f409980f708c60f340168495098a49ac1be90b5067a0d543e7877b023500b6019853100ae42e43db80f700ce032c7d180071eba03f40998045007200b44dc909503ca07a483f8683218d015e02780330a62004486180cb1f46001c7ae80fd026601141c68067005a016c07b8057216a01a41e680c080d303dc8d2846280cf10bc00890c3000e3d74b018483090e43141f58069132d013e0068f010022430c0658fa3000e3d74205804f08321d0485c404f8066004402790c280af0e94033404f898a00e2006c0330022003485c8057132613c47ee93c9009e3a9a033c1d501ba055401040578022430c0658fa30a62001c2109383029a3a9c1d283ad2c06015a02dc00704a100360068032809f001c0b78f5c801b0044006924f000e3d74a6e888b06090036a92800c8067001c027808702c200ca027c0070ec2098404340398022430c0658fa3000e3d7407e813300ce0e5c1c9839b071a42f485a90c72172094412390950072049c3c2877f0f861ddc76184cb058500e60658fa3056606a48304011802200e400381610ec100e6008854f000e00ce5d48178802300440038f5d00663f740bc829f1bad00ce0088157000e326c0f0402d806a40ba008c0111fba001c5e34011a02e001c0b38f5c801b3f740038f5d01ce05e2003c07d03ae032c7d1810100fa00b485e8007001a0b8c03e802d217a03dc003814f01963e8c861948f2172152c1cf953308321edc23186310489003600681092185003603e802d217a03dc006841d218900360068f0102ee4f24753400d81963e8c080807d005a42f4046800d00b6034c06b8ea720fe004485a83ef2691004601690bd00fa053c04a90c70f0a1f0c3bf80cb1f460044830803321720e7c027909505660b12019c583055d004603e802d217a03dc0a780cb1f46011462d81ed073e42e419f82af002216040ce81cd047a08d407d9534801b02340658fa302721e0c3b9877f020201f401690bd01ee053c0228e3f044e003483f8095218e12bc82181f300420e941cf90b5217200e419f82af088600442c09061033a0732006c0cb1f4604e43b9807d005a42f407b814f008a2d84830800d218e0e6c0f3947d047e42d44f38ea6805b001c03e80cb1f4605447ee810701a203d407480ef00163c0475380330212430c09c83970306102c20790b924d642d4016877f0f06) (ReplayFast.packedGroup 6 0x1b2421d85310c3a199c1a980391672149c5838461019e068486f85e10b420e745ef407985f20c1c003406f85f2001a01ac4c725d9007601a801d000203b45c98001002a048c13f83da806b005413f800102460bcc346800529620a9407994c88043283c4fb831113e9000613f8001054a0944006832504fa4592000c27f0002020c172808b271602ca000c001029e02b49174001800a46fc04a8021017200040568051067600bc08e867b0d020392010c02100de01e42974021800a46fc03c806f012a1144227844d011600840a78034811709fc97082e480f309fc18a942f099a4bd402888c1287e1ac430982cb00420d2404f406f80f209fc03782f301160b24172954f11c9022e0458097015a48bc009406f811609fc0028613041e0834037809901f2024c125802103720d2415182a9004e0c8c08292f4813309fc306860701160264050809b01ee0c9401081ab1941026e13f808b01360b94056409b8c1a022c3038099014202a403f809a8153183430380a1000a46fc1758613042e0084228811481430eb4343409b84fe022c06d409981160264056922f066d0266045807f0662066c05c80508117025416580c3029e022c19d40358896113c01a4097812e0b3c472814f0039025e1668097012a067c38d409781ee007204ac27f012a447413f8095054a056415481f5036902560a98095036a09fc91f82e4812b48fc00e409383f222ea046c07114790226438887f256501963fb87fb220a21c4959404b85c2293a00ac023001a022404580130a8e00540a981c1271601940254015802a02240068be480cb0ebc30284f8802b09cc95f958101620f043188257002a0c7ca8f8089001a022c032829304de008c1218b7080cb054ca90401581160224138800d00ca054c02581e3074e0ebc302808d002a5602046c08b001a022403294b11a85022e044827104e6008c00680130aaa1a0422b845d2a6a19ec056808d043204740458271001a008c00980890aaa02b434084572a6a19ec046811d060207f463b408d801a0194428832902b6042c27b810281170cd40728d428113003401181ae810b008c19c403f89f624b401f8d8c810307c428d82d305a2020405694c901d9020616980ad051901f6049814880f70c0400340798dea50ba038c30d04f21b9414e404f8dda1c4a021c197033200340b1868c806f17cc2aa808680530b3401180290676014448381f10012089c18d80c304fe053c179922f024500a601182cd044e0c04014868d0e36008c004831b0672026c645402986020bdc00480370b8e00a4520403785ee0c042e889db006e29545158a4d086a1b14153403785ee0c040a5830f0086171c4e9864d009e00dc3e69220809f1934416887f17ed010e326830113b628ac51f89f7061e0152014c5a1005220ac91c8ab8805344549108a56803b008c1808e1a8013010c03885c70b4205948a089db009e1c8c0048aaf147e289c55b86230c9209241d9852b14f50026027807100860f342d0816513b60bf400e804f001201c417e81f1010e010c28283cd228216847fb8309094205944ed8028809f00240f88087008601c428284a102ca45044ed8a1314aa28ac5268627006e1b144158755014e1cba021c00903e2194c25086ed0046010c0278a4280e3194c01187a5001207c47fb832500461a3438d81c7295214b44f04043801207c432986ed0046010c0278a2c808700240f88087008608147fb830902ca276c13c807114d22e7c5304071801207c437686530046013e318868b01ee202c97f4043801207c47fb83090ca605948a089db010e28545138a11143e1b143108279091e07fc0b440378b42171c56f4009808600247fb8309094245044ed8d8d006e28fc5088a2d145628c438f83e1040a189c057886b0c9e14ac517403793b600246c68043006e3fdc18484a102ca450401180290b420b3419d80890e36071c09e404380460bdc70d403780123fdc18484a102ca450401189db05a60cec17b8d8d006e00a400e403785a61bb42d087f2805300a450c8a83148e2a2c10286c5077900a60148aaf14d2295451388d72c764882014c6c70052298450f8a4d0c4e0952014c6c71bde188450a82551485007651f8a2d146237bc51b40099fee0c2432984a102ca450401189db0cce487c00486310f4a1a2c91385dd2c96176c10b845b003a04c42948169275607dc0d28029005b28044ff8a0d13ee4dbc4fc402997ce010c8a086fb13b200b40fe803710a220ec3de884f0ade0fac16387c10f7246dc133822b16323b4c1c48ec702ce3b62011c12d004600a4006827304e20b340278d8a80470b34011800d04e609c4027814280d31c8c46e4063861a0b7202dc6f505bd015e0e0814880a30ccc00683348073199c1814029807209cc1388051001a0b34027802300ae054c470802880af00e40068064807300e40068be5063e003413982cd1946560402d86790d56447a01cc05104e20b340a9826d00721aac30294b109f1014600682cd0e361a0c2f9827304e2021c027c05104a603c438d40358a3201e2011c273049d005631883fe801b0cb400680150046010419780f5006a2fd419688e4804703d401a8bf5065a0cbc61880228083010417e8cdc80832b6417f8baa802b03d401a8bf5002900a69078028807302540f1871a806702fc5e54023a276))) (q (q (ReplayFast.packedGroup 6 0x4c0608301019a0c3405f401f819a004c060930901760b3438d85a12332220443e91cf222a48e406e8deb0145004e00f91d9019a00f48e780d10172004c06786430176026437496492aae161c06480a10b4204a4027401f81a2004c00f807981de002a01ec0b100f21f2c01e8013019e02fc91080cc80f3034405c80d3086e01e402d40d39032006429d80c7097e14a406a40198a620062009c661002645040724013863214ac00940d181e60024072405b81a6021c0688a6d01ae016c53e8bcd10d644148bd8a2e80b7016c07cc31525fa004a06bca6d14ee016c16a80fb14fa035c435910507d245b206bc0d3010e034427f80f901ad03ee079805a81f303443638a6c81ef141c05bc2fd00e1016e52280d3010e034453686c709fe28bc05b80f714fa450400486ed142e29dc0ba8bcd05ee21cc8e782cd056e4c1447885a113ba48e402d8a7481ef28bc0688a6d0d8e1f6c52240f5862e198400940d781a24c344fe40d381a228bc069886b220a035c53b851f22f629f206bc0d310d644144388a6d0d8e28bc38f80d7148a02dc13c803f0a3607c4537826108de1bac98840d785aa03cc53e919f22d9034e536927513f9025e2ab809681670c3434f917080ff1a4c2f64031927e0b3497f814b049e136c03f8031039101f668a80bd262d01e6054941880970c7c0054027862a01f2009c51f23b21d3c37a86ed004e004c00d403b80722aea00dc69500f2012c0f580b701ca33fc01c40138e9e1bb428f80130a3e1d3c37691d9001a4b848d2801b007618ba03cc079157501b603683388153147c013c6ed17e60c54054802713ee1bcc3768a3d019a28e428382ff174228ec00d80068153009c05486ed098e12fc5e2402781a60c5401380d30d660c5405986f30dda1bd48d0800324fa511c0e985071385034e18a84f10dda1acc00182ee8197547c2788768816703cc35986f30dda032c93e80b281971bb400140b38172032405d80a31066033a054c0a90163147c04340a981521bcc37686f50dae03cc05889f7163e2c6c58e80b325e22b32059c5a90c36592409281bd239e23ac43285330dfd02c605482ff00f502a637a80a90de602cc06b86ed01964bc406980f3106602c2079c31525720c040008123003a0cbc02840f1859a0142053c0a70079006600c950480830064020402d803200b201ec019007903be00c818881d3006472840e780320a22072c0190499037e00c8d8c81bb006466b40db80321c7206cc0191199035e00c8bd481ab006454c40d380322e02068c01914f5033e00c8a26819b006451f40cb803233a2064c0191581031e00c8a8a8183006456240bf8032295205dc019156d02e600c8abc8167006467040b180323392057c0190a3102b600c8a688153006459040a380322832050c019155d019e372937c809b00640334027809a0a1412182f507920f2c1438026813f006450d8a191452288c3cf8a268097012c51c409b8032044a04cc0192b0d0076180801c80334ff400c409788de1b2403440958a0e1cb2049c43704c5022e8cb829b264d020e390910525b61d9a03cc075147501de28d8a5c80eb294408c8a8680d701ac01c807514822a342c686bf0c361c9c43888230ff621cc8e7800504fe4bc4514964915720d3454d82d704d24c0203ac50d151901ae035803900ea01dc286812a80ef14345188311137d01d631f86df00721afc30d92ad0a1a01be17f89fe80d7087c01cc06b000600e45608277000d01ae035851f15864ff456092f1025d01ae28f8ac30c7e4ff45608a531416048402a4035806628ea018c1b906d200c200cc06f258a0c1c978800524aa00d400c803912f24cd4532887f150e276c5f98505104600e400c8307258a001436c855d0ada0aec98f88e5052a2aaa01ac039003201bc4ed8bf3000a0c1c92a92f104fe18fc01a8b4b14b6108c2ae80bb0d8621fc83e8703031a1fec15d85a10b52239408b87f900d60a841a5834d24de31b201ac06f13b62fcc002827f003200e428280350db2028c8d8888110724fdc2d48a85069a29fa037c0390032276c5f992c5000a1b649fa812b01761574037807700f2028cb23840d10fe2ff431987ef0a4e01d203cc019258a276c39e8b6480ef01dc10e863f0c96302a03ac01900720a840518c2080df00e400c8af513b64b149fa812b0aba02ec5f98a3b00720064002863f01460854b23840d2232247449085bb0b7221fc51b8193032218cca4291e880334f9c289801913b62fca00cd2c500ea006459f801900ea01bc01c83070556577c58a401980f201bc01c807500320c1c89d800705f230e4aef8c1a80f301d400c89db0b5501d603a80790a3e01bc4ed8bf300724b1451d95df010501e603c80748107276c0b8407980de4f9c28980190072276c9628bf30a5201e408c8171150d01e603c8c1718421ff42958c0a80f3577c5234075803200e46688a37149a0464541406f803201bc9fa8a4280df4fd4183803914b604640378ada80734fd44ed80390e4a001418392c519a24f9c55d807500324bc499f827f136e13cc44c80c9035a1b5c3d88881104a299c5568b0d151100e64ed93e70a262a8c668807913b62bf401c80790e46276c2828a0516222d0c57182790a522c2458f86eb0d3500e603c89db15fa276c01c92c5157500e6282807913b62c444eb8b1f140a) (ReplayFast.packedGroup 6 0x146318800e809f18b4007404b8d16003a013c0a9004d012600a8e1a808f005491340438602000201fc14112f900d6024809c801f003c54340338e3e1fdc3fd876710e201fa017c0890e3e020c42a886b00fd003e01980b9001e00bc27f8abf016e28ea019c0b9005e13fc3638ae9001e2afc52892f10169003e007852b00b5003e51d80b9005e13fc363840b01ea288c0198abb001e0c541408a508067102c51d80f900e90096a7f8301059a0094aa7800d801a0cea017c02f010e00cc51d80b914a20bf401a851b152900d605c881d01fd00ce043851f01721b1c55f80b925e202d443e875513e62822017c50d017100360068050804b0584017400d804a0c7c0068035133a005400380332356029a012c31f0392009201dc0a7000d00d6006831f019500ce0f9805c804b0094072803305fa001a019c025000e0bfc4fc40258bd6226417483231309003e98285290a3e371c1668051001e0ce2011c047009223642c488bc801f005401182f7010e05cc01d801f004a00d430d803f001e211c3aa8094801f008c55c80c5003e186c0438329063e096c3388c430b42168c535871b1562003cadc92e7228e00cc520403f82e600ec00f82f70046021c01280350c360ca412d803f10e621ac41c9105125e08dc8e385a11526003c38d403f803e186c04382f7012900d65598abf238e21f43aa9375150d00960b9803b003e0ca445b9321006a05cc01d801f010e096c17b8025007e0254439886b107244140e2892f22f64a2c02d85a103dd00fe1808a50804b00d41948173007622dc00f82f7004a1b144828a04804b0bdc01a81730076007c16a872910d644148968745006a05cc01d86ef003e021c12d82f70a0e23c42d080250d7900d61948173007622dc00f8023010e096c17b8abf1562343491888731072071402d837714820ca418f800d04b600d41808a56806b283c17b801f116e2ac4918886b225a21cc3d19221040620a4514822302ba4c2403680a502a626f2011c17301220c7c8ec825b05ee00d401180f3144a28f455a823114a500d601d831f23b20ca401f8b870d2e450c01a403f86f61c6c36681fb222e09d201bc087151a13fc015c0130181002e01f86fb0a6200540f8800b04c240cc0708081214607940a0819526361e2a00bc51b0056005c025851d00b600dc021851d00b6146c00b802b00962c0c4359105009e147c5aa8a9a809f2c0c43888230ff6142431688068087010c28e805b0a36012c01586bf002e2a44541850919a6147c5584043802e147402d83b30a3600ac313804b0086142458192af06a621cc3f483df01562802021c51d00b6146c00b802b009600de53f86bf079a037c669851f151900ae00b804b0a3a146c01580d50026030402d918711021fb41d980370142004c06087210aae461c43e86c110fe208c40186d9019a031c23795d926020ab4429403780260304325940716f6170c217841306d653942cd86a7271e09bc9c6402b81aa004c060805b230e21fc4018036802f012c00b8013018202b431884570a362cac28e80d50696016c8c3887f100600ac0509407006f031c4cc80ba8057004c06091871102473c41286c1069e02ec32894290b4255ec05140178096005c015851d00b6146c28f8a9b011e2a34237801502be2e1432885a1113e2ae2015c0170a3e29aa00bc51d002e016c015886b220a461c03b402b802e1afc015828f13f500ae17f89fa802f016c32586d908ae18c428d8b2b0e7e22048e788250696144401580430c961b6439f887f10461fec00b80370a1a23b201bca9311ea2a4200bc4570c62005c8d381970b420b0401b40438d7e29fc5418621069e15ac9048a848057016c32586d90e7e21f43aa86bf00560a3c02789fe805718c422b8b2b0a36144417b804301da00ac3b0404f8a1a4cea025c66701922324462804f14ce18c428f84570a36575c595851d1586012c54b938324d6016c075888110fe21f48e788030eaa48c45569407156a2a2402f85b50dce0dbc0ee839b09863c249ae90ea809f147c0258ac3009e0324529850f0119013e03d804b84ee032200ec01d06020004021403d81821934018c03d0062033c00980c1019a0c4400f809b0146032436c87ab10fe002c00980c1003e032436c830104fe0004003868d043616844f784fd01762dec050403d802a00c6067801301820334188801f0136028c10080c90db202e407787b10c3e002c440800d13821e8c3d7883503760c0413f800705ca01740188323203606047554031800e03340298ddb054606b40c08220803f00f401880cf0052007c077804a803f013c00f8e1a809f00c40678029001a01e200fc25b009e004c01880cf005202e4043803d0612007c06080a3138225ec30f84e3057223c42d087c701261b8402d808b017500c606380130182089c06e80cd014603a46f58cf90f9202e449f80a1012e03543788030809f004c060801f09ae035402780bf01d2028c10180cd0166147402d404f814600f418980cf0402004c060801f09ae03543718309009e23c401486ef01de02643a3404f803e1c2402b94fe807b00f4166830100a100f616680bf00260304066801f00a20bdc007803d014633e405c8023104e021201ec0bf019a014417b801f007a033c26f84dd02fe01b201ec2790026019c060401f859a007c1848051003e)) (q (ReplayFast.packedGroup 5 0x3c5e68873107213fc363852700b649ec05e8ec88003021c007873d000a0004009861b003e13fc5e6879f10e621ac43a8839220a1d6436a806b14660b3403e801c803f000400782fd003e11cc0098001001e28c4038806302ba039a00fc087001e0004009827b001e03dc51940138002021c009801f05aa003c518889b112e28cc02089f70d8e13fc37184bf10c211bc9ba862910ba080c40a8065091614ec74988730722038c09d817b0f46088c9528224803f28c40108a37001e30b443591050c421b1c16a80410a4e016c2cb91c7003e28e2010c00f14621b1c16a873d008227dc314885d142201fc36f8597003b149c02d40138002021c07b800e8003004c5158005010e003c13f801914621b1c000834d1472471c43e8755003900069788a11000a09fc0108029147a1cf4180800f1466000424e8a3680431cf4007806b0f3e06c45194013801e00ac018806f010e0064978873d001e1b1c0108013197a020a009c02125e20bdc043800f002600a40248a1b031e2182009c021001e1b1c043801925e21b9439e86950a5e022440a8065005e14ec29e840b0026208c5768a9711621c1c3cc4001800200540368073040d008600786c7010e0064978827f0dca001439e81b1069a01ac293805b0c9602240118471104621f43aa93d3261a17c44fa8a0b0042281c44781bd0ada4464105803f096100c6053802a805f003c37284ff0d8e0194430817d177900ae3728087001e01ec52386c709fe4dd4438886b100644143a1873f0c96016c2938a4922fe11bc15a802e803f014c00a873d001e27dc36f806100ae01d451640138a4e286a007c00f003e0392007c2d501ba033400980ad006200f444091cf003e032402880150086003c02580a0801f00c4021830100560334188864d044e031c00980ad007a21fc4118881239e1ebc00f80c9002a1b9406c800f00da028c043855d0ada02ec2048099040247dc15d82bd057e06fc11985a1018600d498a824120dd012eaaf80bb00a6012a01ec02b233e033c1048078806300c401540138056004c018c63f0061004e00985f500634bc40184013809e028431180130c0e22ac051804f0142155c16a802b019a1b9488680dc8027004c040803d019d013e00a802b009e017c04080db0061007698689f6801f0074007400b8016003a00bc017001d006e333801a808f011c00740838cce027a021c043001d0006000800e8013002400740298052003a040c1a7001d01fe49f800e809301240074015802a003a03cc213001d01de087800e80eb1e94007406d965e003a033d643001d017e5bd800e80bb484400740578b8e003a029c651001d) (q (ReplayFast.packedGroup 4 0x3c0058003059a22dc0628005000e14340268a4706a227fa003c00f0002001c005861b0e5a00244358a470bfe28c2004c001001e002c30d896f10d64414983870a800b000c00082cd060204dc022800d036e0442001c0010a36003c000800b0c36000c5468ab115362904363896f0aae11bc4388069004a295a001c001004a0004003800f001618fc0028009061a28c451986c70005002600780550059001e000800f00160bdc17e80f11456016452340058002003c00589631492000e371896680030004001800514ae0c04000800f027e001a002c2d50002000c5208005002a021c007850705fa283c314820326a205ac4358a29225a097c414830902ba0024028828b015e0042004c003000a0054000806700ba0eb40a68077008e1632001c0050012009c001803a800b0014009802700320074295801a803b00640098027000a00e4043800f0c36476418b801d00b6141c4d388750eb22b445248a3302d6286a00ec52b002500662948013801e01ac002c087001e0014000871f00260adc5208a9b0dd6006452b8279151a00dc3638bcd097e11bc019887106ba4bdc034848b15622ae42fd834b0b8a39ecad58a0f035a1f1453540198002004c15b8a9b010e003ca7f811700322a343638bcd25562ef2009c0010a522a3400282cd010e) (ReplayFast.packedGroup 1 0x851f001e0004001806b002d000e000800f0016186c0018005260e0b3445b8007151a295c54d8ab90d8e25bc237855910e201a452040078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31654 : (runProg 6 (evenMask 217) (s31654,get4 s31654 0) p31654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h86 h90 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s31654 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7426,(R u1 Z4 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1972,Z5530,Z1972,Z1972⟩,⟨(R u117 Z2737 117),Z6594,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3884,Z7656,(R u68 Z170 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2147,Z5707,Z2147,Z2147⟩,⟨Z2901,(R (R Z6792 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z398 1),Z4206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z5138 u86 86) u106 106),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u14 Z2361 14),Z5851,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3074 u64 64),(R (R Z7000 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z666 14),Z4541,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1815,Z5283,Z1815,Z1815⟩,⟨Z2613,Z6242,Z2613,Z2613⟩,⟨Z3425,Z7197,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R (R Z7467 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1099,(R (R Z4932 u15 15) u79 79),Z1099,Z1099⟩,⟨(R u111 Z2012 111),Z5555,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2758 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4068 u15 15) u79 79),Z7728,(R u65 Z219 65)⟩,⟨(R u90 Z1335 90),(R (R Z5038 u15 15) u79 79),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2215 u47 47),Z5749,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2927 57),Z6839,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z493,(R Z4323 u91 91),Z493,Z493⟩,⟨(R u96 Z1635 96),(R Z5163 u86 86),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 Z2432 111),Z5871,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7057,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4580 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1853 68),Z5312,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,Z6314,Z2666,Z2666⟩,⟨Z3530,Z7253,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,Z7523,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1165,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1165,Z1165⟩,⟨Z2050,Z5586,Z2050,Z2050⟩,⟨(R u53 Z2809 53),Z6733,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4105 u15 15) u79 79),Z7761,(R Z306 u15 15)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z5054 u15 15) u79 79),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2245,(R Z5781 u106 106),Z2245,Z2245⟩,⟨(R u57 Z2948 57),Z6886,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4366 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),(R Z5190 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2481 111),(R (R Z6026 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R Z3233 u64 64),Z7091,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z940,Z4666,Z940,Z940⟩,⟨(R u117 Z1907 117),(R (R Z5466 u91 91) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2692,Z6406,Z2692,Z2692⟩,⟨Z3585,Z7297,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3860,(R (R Z7596 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1195,(R (R Z4996 u15 15) u79 79),Z1195,Z1195⟩,⟨Z2077,Z5678,Z2077,Z2077⟩,⟨(R u117 Z2847 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4130 u86 86) u91 91),(R (R Z7811 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1472,(R (R Z5096 u86 86) u91 91),Z1472,Z1472⟩,⟨(R Z2289 u106 106),Z5809,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3010 57),Z6940,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4473 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1760 u106 106),Z5251,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6154,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3352,(R (R Z7144 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z984 4),Z4698,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1950,(R Z5493 u91 91),Z1950,Z1950⟩,⟨Z2714,(R (R Z6490 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3647,(R (R Z7369 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,Z7432,(R u1 Z13 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z5536,Z1976,Z1976⟩,⟨(R u117 Z2742 117),Z6630,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3915 u91 91),(R (R Z7677 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u90 Z1315 90),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2154,Z5719,Z2154,Z2154⟩,⟨Z2908,Z6809,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),(R Z4216 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R (R Z5148 u86 86) u106 106),Z1553,Z1553⟩,⟨Z2365,Z5856,Z2365,Z2365⟩,⟨Z3086,(R (R Z7021 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u14 Z670 14),(R Z4556 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u4 Z1822 4),Z5295,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z6258,Z2639,Z2639⟩,⟨Z3469,Z7219,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,Z7474,(R u65 Z31 65)⟩,⟨Z1134,(R (R Z4936 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u111 Z2021 111),Z5567,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2762 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 Z243 14),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7736,(R u14 Z243 14)⟩,⟨(R u90 Z1339 90),(R (R Z5042 u15 15) u79 79),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u111 Z2222 111),(R Z5768 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2932 121),Z6852,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4328 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1643 96),(R Z5174 u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z5966,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R Z3180 u64 64),Z7064,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4599,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),(R Z5427 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,Z6330,Z2671,Z2671⟩,⟨Z3536,(R (R Z7264 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R (R Z7563 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1172,(R (R Z4970 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2056,(R Z5663 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2819 53),Z6737,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4111 u15 15) u79 79),Z7777,(R Z329 u79 79)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5059 u86 86),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2254,(R Z5785 u106 106),Z2254,Z2254⟩,⟨(R u57 Z2954 57),Z6897,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4378,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1706,(R Z5213 u91 91),Z1706,Z1706⟩,⟨(R u111 Z2487 111),Z6062,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R u111 Z3254 111),(R (R Z7106 u64 64) u128 128),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z956,Z4678,Z956,Z956⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5472 u91 91) u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2698,Z6422,Z2698,Z2698⟩,⟨Z3593,(R (R Z7306 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3868,Z7607,(R u4 Z158 4)⟩,⟨(R Z1208 u32 32),(R (R Z5000 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2081,Z5691,Z2081,Z2081⟩,⟨Z2869,Z6768,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4150 u86 86) u106 106),Z7821,(R u68 Z365 68)⟩,⟨Z1481,(R Z5106 u86 86),Z1481,Z1481⟩,⟨Z2293,Z5814,Z2293,Z2293⟩,⟨(R u57 Z3014 57),Z6952,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4492,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1764 u106 106),Z5262,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,Z6174,Z2576,Z2576⟩,⟨Z3359,Z7159,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z990 4),Z4718,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,(R Z5497 u91 91),Z1959,Z1959⟩,⟨Z2718,(R (R Z6530 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3675,Z7390,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R (R Z7443 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z4922 u15 15) u79 79) u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1990,(R Z5542 u106 106),Z1990,Z1990⟩,⟨(R u117 Z2748 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4052 u15 15) u79 79) u86 86),Z7688,(R u65 Z202 65)⟩,⟨(R u90 Z1322 90),(R (R Z5023 u15 15) u79 79),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2161,Z5734,Z2161,Z2161⟩,⟨(R u57 Z2914 57),Z6821,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4242,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1571,(R (R Z5154 u86 86) u106 106),Z1571,Z1571⟩,⟨(R u109 Z2376 109),Z5861,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3098,(R (R Z7036 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u14 Z771 14),(R Z4568 u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u4 Z1831 4),Z5299,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6278,Z2649,Z2649⟩,⟨Z3495,(R (R Z7226 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3792,(R (R Z7482 u64 64) u128 128),Z35⟩,⟨Z1151,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z1151,Z1151⟩,⟨Z2032,Z5571,Z2032,Z2032⟩,⟨(R u117 Z2782 117),Z6718,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4087 u15 15) u79 79),Z7744,(R (R Z275 u78 78) u86 86)⟩,⟨Z1347,(R (R Z5046 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2230,(R Z5773 u106 106),Z2230,Z2230⟩,⟨(R u121 Z2937 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,(R Z4344 u91 91),Z546,Z546⟩,⟨(R u96 Z1653 96),(R Z5178 u86 86),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2454,Z5986,Z2454,Z2454⟩,⟨(R Z3184 u64 64),Z7071,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z885 u26 26),Z4609,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,(R Z5447 u91 91),Z1871,Z1871⟩,⟨Z2677,(R (R Z6346 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3543,Z7279,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1177,(R (R Z4975 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2066,(R Z5669 u106 106),Z2066,Z2066⟩,⟨(R u117 Z2833 117),Z6742,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,(R (R Z4115 u15 15) u79 79),(R (R Z7790 u64 64) u128 128),Z334⟩,⟨(R u96 Z1438 96),(R Z5067 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2266,Z5796,Z2266,Z2266⟩,⟨(R u121 Z2977 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4402,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1726,(R Z5221 u91 91),Z1726,Z1726⟩,⟨Z2495,Z6106,Z2495,Z2495⟩,⟨Z3317,Z7123,Z3317,Z3317⟩⟩,⟨⟨(R Z968 u91 91),Z4683,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1935,(R Z5477 u91 91),Z1935,Z1935⟩,⟨Z2703,(R (R Z6446 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3620,(R (R Z7331 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R (R Z7622 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u96 Z1226 96),(R (R Z5005 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2093 57),Z5695,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2881 u64 64),(R (R Z6778 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4170 u86 86),(R (R Z7832 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R Z1497 u125 125),(R Z5113 u86 86),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5839,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R u121 Z3028 121),(R (R Z6970 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4504,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1787,Z5267,Z1787,Z1787⟩,⟨Z2598,Z6194,Z2598,Z2598⟩,⟨Z3385,(R (R Z7172 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1006 68),Z4726,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1964,(R Z5505 u91 91),Z1964,Z1964⟩,⟨(R u53 Z2725 53),Z6546,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,Z7399,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,Z7457,(R u65 Z23 65)⟩,⟨Z1090,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1090,Z1090⟩,⟨(R u111 Z2008 111),(R Z5549 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2754 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4062 u15 15) u79 79) u91 91),(R (R Z7704 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u90 Z1328 90),(R (R Z5027 u15 15) u79 79),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2199,Z5741,Z2199,Z2199⟩,⟨(R u57 Z2920 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z447 14),Z4252,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1594,(R Z5159 u86 86),Z1594,Z1594⟩,⟨(R (R Z2400 u78 78) u106 106),Z5866,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3102,(R (R Z7052 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u96 Z804 96),(R Z4576 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1837 4),Z5306,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,Z6298,Z2661,Z2661⟩,⟨Z3503,Z7244,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3800,Z7499,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1160,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1160,Z1160⟩,⟨Z2039,Z5576,Z2039,Z2039⟩,⟨(R Z2805 u86 86),Z6725,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z281,(R (R Z4100 u15 15) u79 79),(R (R Z7753 u64 64) u128 128),Z281⟩,⟨Z1358,(R (R Z5050 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2235,(R Z5777 u106 106),Z2235,Z2235⟩,⟨(R u121 Z2944 121),Z6876,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4356 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5184 u86 86),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2472,Z6006,Z2472,Z2472⟩,⟨(R (R Z3208 u125 125) u128 128),Z7077,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z913 u86 86),Z4650,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1887 53),(R Z5457 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2683,Z6374,Z2683,Z2683⟩,⟨Z3548,(R (R Z7292 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3841,(R (R Z7587 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1181,(R (R Z4991 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2071,Z5674,Z2071,Z2071⟩,⟨(R u117 Z2843 117),Z6751,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4119 u15 15) u79 79),Z7798,(R u4 Z341 4)⟩,⟨Z1450,(R (R Z5088 u86 86) u91 91),Z1450,Z1450⟩,⟨Z2276,Z5801,Z2276,Z2276⟩,⟨(R u57 Z3000 57),Z6924,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4418,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1736,Z5229,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6130,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,Z7131,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z976 4),Z4691,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1945,(R Z5489 u91 91),Z1945,Z1945⟩,⟨Z2707,Z6466,Z2707,Z2707⟩,⟨Z3637,Z7356,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R (R Z7632 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u57 Z1248 57),(R (R Z5009 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5700,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2892,Z6783,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),(R Z4184 u86 86),(R (R Z7842 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u14 Z1508 14),(R Z5131 u86 86),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5845,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3050 u91 91),Z6978,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4514 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1805,(R Z5276 u106 106),Z1805,Z1805⟩,⟨Z2608,Z6218,Z2608,Z2608⟩,⟨Z3417,Z7189,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4907 u15 15) u79 79) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z5523,Z1968,Z1968⟩,⟨(R u53 Z2731 53),Z6554,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3708,Z7414,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,Z7428,(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,Z5531,Z1973,Z1973⟩,⟨(R u117 Z2738 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3885,(R (R Z7659 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2149,(R Z5710 u106 106),Z2149,Z2149⟩,⟨Z2904,Z6798,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z415 65),Z4209,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1530 96),(R Z5139 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2362,Z5852,Z2362,Z2362⟩,⟨(R Z3075 u64 64),Z7005,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z667 14),Z4542,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1816,Z5284,Z1816,Z1816⟩,⟨Z2623,Z6246,Z2623,Z2623⟩,⟨Z3427,(R (R Z7201 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z7468,(R u65 Z28 65)⟩,⟨Z1100,(R (R Z4933 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u111 Z2014 111),Z5557,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2759 53),Z6694,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z225,(R (R Z4076 u15 15) u79 79),(R (R Z7729 u64 64) u128 128),Z225⟩,⟨(R u90 Z1336 90),(R (R Z5039 u15 15) u79 79),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u111 Z2216 111),Z5752,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2928 57),Z6840,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4324 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1637 96),(R Z5164 u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u111 Z2433 111),Z5954,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7058,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4582 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R (R Z5421 u91 91) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z6318,Z2667,Z2667⟩,⟨Z3531,(R (R Z7256 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R (R Z7530 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1166,(R (R Z4967 u15 15) u79 79),Z1166,Z1166⟩,⟨Z2052,Z5657,Z2052,Z2052⟩,⟨(R u53 Z2810 53),Z6734,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z310,(R (R Z4108 u15 15) u79 79),(R (R Z7762 u64 64) u128 128),Z310⟩,⟨(R Z1418 u26 26),(R (R Z5055 u15 15) u79 79),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2246,(R Z5782 u106 106),Z2246,Z2246⟩,⟨(R u57 Z2949 57),Z6888,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4367 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1692 65),(R Z5191 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2482 111),Z6030,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z941,Z4668,Z941,Z941⟩,⟨(R u117 Z1909 117),(R (R Z5469 u91 91) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2693,Z6410,Z2693,Z2693⟩,⟨Z3586,Z7298,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,Z7599,(R u4 Z153 4)⟩,⟨Z1198,(R (R Z4997 u15 15) u79 79),Z1198,Z1198⟩,⟨Z2078,Z5679,Z2078,Z2078⟩,⟨(R u117 Z2848 117),Z6764,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4134 u86 86),(R (R Z7814 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1473,(R (R Z5099 u86 86) u91 91),Z1473,Z1473⟩,⟨(R Z2290 u106 106),Z5810,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3011 57),Z6941,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4474 u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1761,Z5256,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6162,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3353,Z7150,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z986 4),Z4700,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1952,(R Z5494 u91 91),Z1952,Z1952⟩,⟨Z2715,Z6494,Z2715,Z2715⟩,⟨Z3649,Z7383,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R (R Z7433 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z4918 u15 15) u79 79) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z5538,Z1977,Z1977⟩,⟨(R u117 Z2744 117),Z6634,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3930,(R (R Z7681 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u90 Z1317 90),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2157,Z5723,Z2157,Z2157⟩,⟨(R Z2909 u128 128),Z6813,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4230,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1564,(R (R Z5150 u86 86) u106 106),Z1564,Z1564⟩,⟨(R u14 Z2366 14),Z5858,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3088,(R (R Z7026 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u14 Z671 14),(R Z4564 u106 106),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u4 Z1825 4),Z5296,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,Z6266,Z2645,Z2645⟩,⟨Z3471,Z7220,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,Z7475,(R u65 Z32 65)⟩,⟨Z1135,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1135,Z1135⟩,⟨(R u111 Z2023 111),Z5568,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2763 53),Z6713,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z248 14),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7737,(R u14 Z248 14)⟩,⟨(R u90 Z1340 90),(R (R Z5043 u15 15) u79 79),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2224,(R Z5769 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2933 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4329 u91 91) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1644 96),(R Z5175 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z5970,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R Z3181 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4600,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),(R Z5429 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2672,Z6334,Z2672,Z2672⟩,⟨Z3538,Z7272,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R (R Z7566 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1173,(R (R Z4972 u15 15) u79 79),Z1173,Z1173⟩,⟨Z2059,(R Z5665 u106 106),Z2059,Z2059⟩,⟨(R u53 Z2820 53),Z6738,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,(R (R Z4112 u15 15) u79 79),(R (R Z7781 u64 64) u128 128),Z330⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z5063 u86 86) u106 106),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2256,(R Z5786 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2973 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4382 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1712,(R Z5215 u91 91),Z1712,Z1712⟩,⟨(R u111 Z2489 111),Z6078,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨(R u111 Z3256 111),Z7113,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z964 u91 91),Z4679,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5474 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2699,Z6430,Z2699,Z2699⟩,⟨Z3594,(R (R Z7319 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3873,Z7613,(R u68 Z159 68)⟩,⟨(R u96 Z1213 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2082,Z5692,Z2082,Z2082⟩,⟨Z2875,Z6769,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z366 68),(R Z4162 u86 86),(R (R Z7822 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1487,(R Z5108 u86 86),Z1487,Z1487⟩,⟨(R Z2294 u106 106),Z5815,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3015 57),(R (R Z6958 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4496,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1765,Z5263,Z1765,Z1765⟩,⟨Z2581,Z6182,Z2581,Z2581⟩,⟨Z3373,(R (R Z7162 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z999 68),Z4721,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,(R Z5498 u91 91),Z1961,Z1961⟩,⟨(R u53 Z2721 53),Z6534,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3677,(R (R Z7391 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z7447,(R u65 Z20 65)⟩,⟨Z1077,(R (R Z4923 u15 15) u79 79),Z1077,Z1077⟩,⟨(R Z1998 u47 47),(R Z5544 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2751 117),Z6654,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4054 u15 15) u79 79),Z7692,(R u65 Z206 65)⟩,⟨(R u90 Z1325 90),(R (R Z5024 u15 15) u79 79),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2162,Z5737,Z2162,Z2162⟩,⟨(R u57 Z2916 57),Z6823,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4244,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1581 96),(R (R Z5155 u86 86) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u109 Z2377 109),Z5862,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3099 u128 128),Z7038,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4570 u106 106),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u4 Z1833 4),Z5301,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,Z6286,Z2658,Z2658⟩,⟨Z3496,(R (R Z7237 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3793,(R (R Z7485 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1155,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1155,Z1155⟩,⟨Z2033,Z5572,Z2033,Z2033⟩,⟨(R u117 Z2784 117),Z6719,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4088 u15 15) u79 79),Z7746,(R Z277 u86 86)⟩,⟨Z1349,(R (R Z5047 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u111 Z2232 111),(R Z5774 u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2938 121),Z6869,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4346 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5179 u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2465,Z5990,Z2465,Z2465⟩,⟨(R (R Z3205 u125 125) u128 128),Z7072,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z887,Z4610,Z887,Z887⟩,⟨(R u53 Z1874 53),(R Z5452 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2678,Z6350,Z2678,Z2678⟩,⟨Z3545,(R (R Z7282 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,Z7578,(R u4 Z144 4)⟩,⟨Z1178,(R (R Z4976 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2067,(R Z5670 u106 106),Z2067,Z2067⟩,⟨(R u117 Z2834 117),Z6744,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4116 u15 15) u79 79),(R (R Z7793 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1439 96),(R Z5070 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2267,Z5797,Z2267,Z2267⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6917,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4406,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1729,(R Z5225 u106 106),Z1729,Z1729⟩,⟨Z2498,Z6110,Z2498,Z2498⟩,⟨Z3319,Z7124,Z3319,Z3319⟩⟩,⟨⟨(R Z969 u91 91),Z4686,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,(R Z5478 u91 91),Z1937,Z1937⟩,⟨Z2704,Z6450,Z2704,Z2704⟩,⟨Z3632,Z7338,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,Z7625,(R u68 Z163 68)⟩,⟨(R u96 Z1228 96),(R (R Z5006 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5697,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2882,Z6780,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z373 68),(R Z4174 u86 86),Z7833,(R u68 Z373 68)⟩,⟨(R Z1498 u125 125),(R Z5114 u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2328 109),Z5841,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u121 Z3036 121),Z6975,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4506,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1789,(R Z5270 u106 106),Z1789,Z1789⟩,⟨Z2599,Z6198,Z2599,Z2599⟩,⟨Z3386,Z7175,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1008 68),Z4728,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,(R Z5507 u91 91),Z1965,Z1965⟩,⟨(R u53 Z2726 53),Z6549,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3692,Z7400,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R (R Z7460 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1091,(R (R Z4928 u15 15) u79 79),Z1091,Z1091⟩,⟨Z2009,(R Z5550 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2755 53),Z6674,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4063 u15 15) u79 79) u91 91),(R (R Z7711 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u90 Z1329 90),(R (R Z5028 u15 15) u79 79),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2210 u47 47),Z5744,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2921 57),Z6834,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4314 u91 91),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5160 u86 86),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5867,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R Z3103 u128 128),Z7053,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4577 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1838 4),Z5308,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2662,Z6302,Z2662,Z2662⟩,⟨Z3505,(R (R Z7247 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R (R Z7500 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1161,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1161,Z1161⟩,⟨Z2044,Z5582,Z2044,Z2044⟩,⟨Z2806,Z6727,Z2806,Z2806⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4101 u15 15) u79 79),Z7755,(R Z302 u15 15)⟩,⟨Z1394,(R (R Z5051 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2239,(R Z5778 u106 106),Z2239,Z2239⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6877 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4358 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5185 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6010,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R Z3209 u125 125),Z7078,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z917,Z4657,Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z5458 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2684,Z6394,Z2684,Z2684⟩,⟨Z3550,Z7294,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3854,Z7588,(R u4 Z148 4)⟩,⟨Z1182,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1182,Z1182⟩,⟨Z2072,Z5675,Z2072,Z2072⟩,⟨(R u117 Z2844 117),Z6754,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4120 u15 15) u79 79),(R (R Z7802 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1469,(R (R Z5090 u86 86) u91 91),Z1469,Z1469⟩,⟨Z2278,Z5802,Z2278,Z2278⟩,⟨(R u57 Z3001 57),(R (R Z6931 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z595,Z4420,Z595,Z595⟩,⟨Z1738,Z5231,Z1738,Z1738⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6142,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3339,Z7133,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z978 4),Z4692,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1946,(R Z5490 u91 91),Z1946,Z1946⟩,⟨Z2709,Z6470,Z2709,Z2709⟩,⟨Z3641,Z7358,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R (R Z7642 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u57 Z1250 57),(R (R Z5010 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5701,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2895,Z6784,Z2895,Z2895⟩⟩,⟨⟨Z384,(R Z4186 u86 86),(R (R Z7845 u64 64) u128 128),Z384⟩,⟨Z1509,(R Z5134 u86 86),Z1509,Z1509⟩,⟨Z2348,Z5846,Z2348,Z2348⟩,⟨Z3052,(R (R Z6981 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z663 14),Z4529,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1808,Z5278,Z1808,Z1808⟩,⟨Z2609,Z6226,Z2609,Z2609⟩,⟨Z3420,Z7191,Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,Z5525,Z1969,Z1969⟩,⟨(R u53 Z2732 53),Z6562,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,Z7418,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,Z7429,(R u1 Z9 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4915 u15 15) u79 79) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R Z5532 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2740 117),Z6602,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3886,(R (R Z7666 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2150,(R Z5715 u106 106),Z2150,Z2150⟩,⟨(R Z2906 u128 128),Z6806,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4213 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1533 90),(R Z5141 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u14 Z2363 14),Z5854,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3076,(R (R Z7008 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u14 Z668 14),Z4551,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1817,Z5292,Z1817,Z1817⟩,⟨Z2634,Z6250,Z2634,Z2634⟩,⟨Z3428,Z7202,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z7469,(R u65 Z29 65)⟩,⟨Z1101,(R (R Z4934 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u111 Z2018 111),Z5558,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2760 53),(R (R Z6697 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z228,(R (R Z4077 u15 15) u79 79),(R (R Z7732 u64 64) u128 128),Z228⟩,⟨(R u90 Z1337 90),(R (R Z5040 u15 15) u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u111 Z2220 111),(R Z5759 u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2929 57),Z6844,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4325 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1638 96),(R Z5172 u86 86),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2435 111),Z5958,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3158,Z7059,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z843 65),(R Z4586 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),(R Z5424 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z6322,Z2668,Z2668⟩,⟨Z3533,Z7259,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R (R Z7560 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1167,(R (R Z4968 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2053,Z5660,Z2053,Z2053⟩,⟨(R u53 Z2817 53),Z6735,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z323,(R (R Z4109 u15 15) u79 79),(R (R Z7765 u64 64) u128 128),Z323⟩,⟨(R Z1419 u32 32),(R (R Z5056 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2247,(R Z5783 u106 106),Z2247,Z2247⟩,⟨(R u57 Z2951 57),Z6892,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4368 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1694 65),(R Z5192 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2484 111),Z6042,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7096,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z942,Z4674,Z942,Z942⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5470 u91 91) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2694,Z6414,Z2694,Z2694⟩,⟨Z3589,Z7301,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3862,Z7601,(R u4 Z154 4)⟩,⟨(R Z1203 u32 32),(R (R Z4998 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2079,Z5687,Z2079,Z2079⟩,⟨Z2857,Z6766,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z353 4),(R Z4142 u86 86),(R (R Z7817 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1476,(R (R Z5100 u86 86) u91 91),Z1476,Z1476⟩,⟨(R Z2291 u106 106),Z5812,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3012 57),Z6942,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4480,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1762 u106 106),Z5257,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3355,(R (R Z7151 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z987 4),Z4708,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,(R Z5495 u91 91),Z1954,Z1954⟩,⟨Z2716,Z6498,Z2716,Z2716⟩,⟨Z3651,Z7384,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,Z7439,(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1981,Z5540,Z1981,Z1981⟩,⟨(R u117 Z2745 117),Z6638,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3934 u106 106),(R (R Z7684 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u90 Z1319 90),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2158,Z5724,Z2158,Z2158⟩,⟨(R Z2910 u128 128),Z6816,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4234,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1566,(R (R Z5151 u86 86) u106 106),Z1566,Z1566⟩,⟨(R u14 Z2367 14),Z5859,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3092,(R (R Z7030 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u14 Z672 14),(R Z4566 u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u4 Z1827 4),Z5297,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,Z6270,Z2646,Z2646⟩,⟨Z3472,Z7221,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R (R Z7478 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1137,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1137,Z1137⟩,⟨Z2026,Z5569,Z2026,Z2026⟩,⟨(R u117 Z2780 117),Z6714,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z251,(R (R (R Z4084 u15 15) u79 79) u106 106),Z7739,Z251⟩,⟨Z1344,(R (R Z5044 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u111 Z2226 111),(R Z5770 u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2934 121),Z6861,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4330 u91 91) u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1646 96),(R Z5176 u86 86),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 Z2444 111),Z5974,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R Z3182 u64 64),Z7069,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z864,Z4604,Z864,Z864⟩,⟨(R u68 Z1863 68),(R Z5430 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2674,Z6342,Z2674,Z2674⟩,⟨Z3539,Z7273,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,Z7574,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1175,(R (R Z4973 u15 15) u79 79),Z1175,Z1175⟩,⟨Z2062,(R Z5666 u106 106),Z2062,Z2062⟩,⟨(R u53 Z2821 53),Z6739,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4113 u15 15) u79 79),(R (R Z7786 u64 64) u128 128),(R Z332 u79 79)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5064 u86 86),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2258,(R Z5787 u106 106),Z2258,Z2258⟩,⟨(R u121 Z2974 121),Z6903,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4386,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1718,(R Z5216 u91 91),Z1718,Z1718⟩,⟨Z2491,Z6094,Z2491,Z2491⟩,⟨(R u111 Z3257 111),Z7114,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z966,Z4680,Z966,Z966⟩,⟨Z1924,(R Z5475 u91 91),Z1924,Z1924⟩,⟨Z2700,Z6434,Z2700,Z2700⟩,⟨Z3596,Z7321,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R (R Z7617 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z2878,Z6773,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),(R Z4164 u86 86),(R (R Z7826 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R Z1495 u125 125),(R Z5109 u86 86),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z5816,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R u121 Z3026 121),Z6964,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z656 14),Z4498,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1771,Z5265,Z1771,Z1771⟩,⟨Z2582,Z6186,Z2582,Z2582⟩,⟨Z3375,(R (R Z7166 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1002 68),Z4722,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,(R Z5500 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2722 53),Z6538,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3684,(R (R Z7394 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7449,(R u65 Z21 65)⟩,⟨Z1082,(R (R Z4925 u15 15) u79 79),Z1082,Z1082⟩,⟨Z2004,(R Z5545 u106 106),Z2004,Z2004⟩,⟨(R (R u117 Z2752 117) u125 125),Z6658,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4056 u15 15) u79 79),(R (R Z7696 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u90 Z1326 90),(R (R Z5025 u15 15) u79 79),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2189,Z5739,Z2189,Z2189⟩,⟨(R u57 Z2917 57),Z6824,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,Z4246,Z436,Z436⟩,⟨(R u96 Z1583 96),(R (R Z5156 u86 86) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u109 Z2382 109),Z5864,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3100 u128 128),Z7042,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4572 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1834 4),Z5302,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2659,(R (R Z6290 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3498,Z7238,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3795,(R (R Z7488 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1156,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1156,Z1156⟩,⟨Z2036,Z5573,Z2036,Z2036⟩,⟨(R u117 Z2785 117),Z6722,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4096 u15 15) u79 79),(R (R Z7747 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1353,(R (R Z5048 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u111 Z2233 111),(R Z5775 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2942 121),Z6870,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4350 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5182 u86 86),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2467,Z5994,Z2467,Z2467⟩,⟨(R (R Z3206 u125 125) u128 128),Z7073,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z899 90),Z4614,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u53 Z1877 53),(R Z5453 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2680,Z6362,Z2680,Z2680⟩,⟨Z3546,(R (R Z7286 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,Z7582,(R u4 Z145 4)⟩,⟨Z1179,(R (R Z4977 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2068,(R Z5671 u106 106),Z2068,Z2068⟩,⟨(R u117 Z2835 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4117 u15 15) u79 79),(R (R Z7796 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1447,(R Z5071 u86 86),Z1447,Z1447⟩,⟨Z2268,Z5798,Z2268,Z2268⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6919,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4410,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1734,Z5226,Z1734,Z1734⟩,⟨(R Z2506 u128 128),Z6122,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3331,(R (R Z7127 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z970,Z4688,Z970,Z970⟩,⟨Z1939,(R Z5479 u91 91),Z1939,Z1939⟩,⟨Z2705,Z6454,Z2705,Z2705⟩,⟨Z3633,(R (R Z7342 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R (R Z7626 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z1231 u86 86),(R (R Z5007 u15 15) u79 79),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2123 121),Z5698,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2883 u64 64),Z6781,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4178 u86 86),(R (R Z7836 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R Z1499 u125 125),(R (R Z5128 u86 86) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5842,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R u121 Z3037 121),Z6976,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4510,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1790,(R Z5273 u106 106),Z1790,Z1790⟩,⟨Z2602,Z6206,Z2602,Z2602⟩,⟨Z3412,Z7179,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,(R Z5508 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2728 53),Z6550,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3696,(R (R Z7410 u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7462,(R u65 Z25 65)⟩,⟨Z1093,(R (R Z4930 u15 15) u79 79),Z1093,Z1093⟩,⟨Z2010,Z5552,Z2010,Z2010⟩,⟨(R u53 Z2756 53),Z6682,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4064 u15 15) u79 79) u91 91),(R (R Z7722 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u90 Z1330 90),(R (R Z5036 u15 15) u79 79),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2212 u47 47),Z5745,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2922 57),Z6835,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4321 u91 91),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u96 Z1633 96),(R Z5161 u86 86),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5868,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R Z3104 u128 128),Z7055,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z811,(R Z4578 u106 106),Z811,Z811⟩,⟨(R u68 Z1848 68),Z5309,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2663,Z6306,Z2663,Z2663⟩,⟨Z3527,Z7248,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R (R Z7511 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1162,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1162,Z1162⟩,⟨Z2045,Z5583,Z2045,Z2045⟩,⟨(R u53 Z2807 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4103 u15 15) u79 79),(R (R Z7758 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1403,(R (R Z5052 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2242,(R Z5779 u106 106),Z2242,Z2242⟩,⟨Z2946,(R (R Z6880 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z560 4),(R Z4362 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1659,(R Z5186 u86 86),Z1659,Z1659⟩,⟨(R (R Z2477 u47 47) u64 64),Z6014,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3211,(R (R Z7081 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z935,Z4658,Z935,Z935⟩,⟨(R u117 Z1903 117),(R Z5461 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2689,(R (R Z6398 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3581,Z7295,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3858,Z7592,(R u4 Z150 4)⟩,⟨Z1183,(R (R Z4993 u15 15) u79 79),Z1183,Z1183⟩,⟨Z2073,Z5676,Z2073,Z2073⟩,⟨(R u117 Z2845 117),Z6755,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4122 u86 86),Z7804,(R u4 Z346 4)⟩,⟨Z1470,(R (R (R Z5092 u86 86) u91 91) u106 106),Z1470,Z1470⟩,⟨Z2285,Z5805,Z2285,Z2285⟩,⟨(R u57 Z3002 57),Z6933,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z599,Z4469,Z599,Z599⟩,⟨Z1744,Z5233,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6146,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3341,(R (R Z7136 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z980 4),Z4694,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1948,(R Z5491 u91 91),Z1948,Z1948⟩,⟨Z2710,Z6474,Z2710,Z2710⟩,⟨Z3642,(R (R Z7361 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,Z7644,(R u68 Z168 68)⟩,⟨(R u57 Z1251 57),(R (R Z5011 u15 15) u79 79),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2138,Z5704,Z2138,Z2138⟩,⟨Z2897,Z6787,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),(R Z4194 u91 91),(R (R Z7848 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u14 Z1510 14),(R Z5135 u86 86),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2359,Z5848,Z2359,Z2359⟩,⟨Z3072,(R (R Z6991 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u14 Z664 14),Z4531,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1813,Z5279,Z1813,Z1813⟩,⟨Z2610,(R (R Z6230 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3422,Z7193,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,Z5526,Z1970,Z1970⟩,⟨(R u53 Z2735 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3712,(R (R Z7422 u64 64) u128 128),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3722,Z7430,(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,Z5535,Z1975,Z1975⟩,⟨(R u117 Z2741 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3914 u91 91),(R (R Z7672 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z5716 u106 106),Z2151,Z2151⟩,⟨(R Z2907 u128 128),Z6808,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4214 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5145 u86 86),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u14 Z2364 14),Z5855,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3078 u64 64),(R (R Z7015 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4554 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1818,Z5294,Z1818,Z1818⟩,⟨Z2635,Z6254,Z2635,Z2635⟩,⟨Z3430,Z7217,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R (R Z7473 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z4935 u15 15) u79 79),Z1129,Z1129⟩,⟨(R u111 Z2020 111),Z5566,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2761 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z236 14),(R (R Z4080 u15 15) u79 79),Z7733,(R u14 Z236 14)⟩,⟨(R u90 Z1338 90),(R (R Z5041 u15 15) u79 79),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u111 Z2221 111),(R Z5760 u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2930 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z517,(R Z4326 u91 91),Z517,Z517⟩,⟨(R u96 Z1640 96),(R Z5173 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z5962,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨(R Z3179 u64 64),Z7062,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4588 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),(R Z5425 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2670,Z6326,Z2670,Z2670⟩,⟨Z3534,Z7261,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,Z7562,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1169,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1169,Z1169⟩,⟨Z2055,Z5662,Z2055,Z2055⟩,⟨(R u53 Z2818 53),Z6736,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4110 u15 15) u79 79),(R (R Z7768 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5058 u86 86) u91 91),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2248,(R Z5784 u106 106),Z2248,Z2248⟩,⟨(R u57 Z2952 57),Z6893,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4374,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1698 65),(R (R Z5212 u91 91) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2485 111),Z6054,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R Z3237 u47 47),Z7098,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z944,Z4676,Z944,Z944⟩,⟨(R u117 Z1913 117),(R (R Z5471 u91 91) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2697,Z6418,Z2697,Z2697⟩,⟨Z3591,Z7303,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3866,(R (R Z7604 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R Z1207 u32 32),(R (R Z4999 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2080,Z5689,Z2080,Z2080⟩,⟨Z2859,Z6767,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),(R Z4145 u86 86),Z7819,(R u68 Z361 68)⟩,⟨Z1479,(R (R Z5101 u86 86) u91 91),Z1479,Z1479⟩,⟨(R Z2292 u106 106),Z5813,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3013 57),(R (R Z6945 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4490,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1763 u106 106),Z5261,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,Z6170,Z2560,Z2560⟩,⟨Z3357,(R (R Z7157 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z989 4),Z4714,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,(R Z5496 u91 91),Z1957,Z1957⟩,⟨Z2717,Z6514,Z2717,Z2717⟩,⟨Z3674,(R (R Z7387 u64 64) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,Z7440,(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z5541,Z1984,Z1984⟩,⟨(R u117 Z2747 117),Z6646,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z188 1),(R (R (R Z4049 u15 15) u79 79) u86 86),(R (R Z7687 u64 64) u128 128),(R u1 Z188 1)⟩,⟨(R u90 Z1320 90),(R (R Z5022 u15 15) u79 79),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2159,Z5732,Z2159,Z2159⟩,⟨(R Z2911 u128 128),(R (R Z6817 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4238,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1568,(R (R Z5153 u86 86) u106 106),Z1568,Z1568⟩,⟨(R u14 Z2368 14),Z5860,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3094,(R (R Z7033 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z758,(R Z4567 u106 106),Z758,Z758⟩,⟨(R u4 Z1828 4),Z5298,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2647,Z6274,Z2647,Z2647⟩,⟨Z3491,Z7223,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,Z7481,(R u65 Z34 65)⟩,⟨Z1146,(R (R (R Z4955 u15 15) u79 79) u91 91),Z1146,Z1146⟩,⟨Z2030,Z5570,Z2030,Z2030⟩,⟨(R u117 Z2781 117),Z6716,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z258,(R (R Z4085 u15 15) u79 79),(R (R Z7740 u64 64) u128 128),Z258⟩,⟨Z1346,(R (R Z5045 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u111 Z2228 111),(R Z5772 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2936 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4334 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1649 96),(R Z5177 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5978,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3183,Z7070,Z3183,Z3183⟩⟩,⟨⟨Z871,Z4608,Z871,Z871⟩,⟨(R u68 Z1864 68),(R Z5445 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2675,(R (R Z6345 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3540,(R (R Z7277 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,Z7576,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1176,(R (R Z4974 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2064,(R Z5667 u106 106),Z2064,Z2064⟩,⟨(R u53 Z2822 53),Z6740,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4114 u15 15) u79 79),Z7789,(R Z333 u79 79)⟩,⟨(R u90 Z1436 90),(R Z5066 u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2264,(R Z5788 u106 106),Z2264,Z2264⟩,⟨(R u121 (R u90 Z2976 90) 121),Z6910,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4398,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1720,(R Z5220 u91 91),Z1720,Z1720⟩,⟨Z2493,(R (R Z6098 u64 64) u128 128),Z2493,Z2493⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7117 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z967 u91 91),Z4682,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1929,(R Z5476 u91 91),Z1929,Z1929⟩,⟨Z2701,Z6442,Z2701,Z2701⟩,⟨Z3613,Z7323,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,Z7618,(R u68 Z161 68)⟩,⟨(R u96 Z1217 96),(R (R Z5003 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2086 57),Z5694,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2880 u64 64),Z6775,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4166 u86 86),(R (R Z7829 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R Z1496 u125 125),(R Z5112 u86 86),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5838,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R u121 Z3027 121),Z6967,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4502,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1782,Z5266,Z1782,Z1782⟩,⟨Z2585,Z6190,Z2585,Z2585⟩,⟨Z3382,(R (R Z7169 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1004 68),Z4725,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,(R Z5502 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2724 53),Z6542,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3689,(R (R Z7397 u64 64) u128 128),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R (R Z7452 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1088,(R (R Z4926 u15 15) u79 79),Z1088,Z1088⟩,⟨Z2007,(R Z5547 u106 106),Z2007,Z2007⟩,⟨Z2753,Z6666,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4061 u15 15) u79 79) u91 91),Z7699,(R u65 Z208 65)⟩,⟨(R u90 Z1327 90),(R (R Z5026 u15 15) u79 79),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2198,Z5740,Z2198,Z2198⟩,⟨(R u57 Z2918 57),Z6825,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,Z4250,Z440,Z440⟩,⟨(R u96 Z1588 96),(R Z5158 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2388,Z5865,Z2388,Z2388⟩,⟨(R Z3101 u128 128),Z7048,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4574 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1836 4),Z5305,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,Z6294,Z2660,Z2660⟩,⟨Z3501,Z7242,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3799,Z7496,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1158,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1158,Z1158⟩,⟨Z2038,Z5575,Z2038,Z2038⟩,⟨(R u117 Z2787 117),Z6724,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4097 u15 15) u79 79),Z7750,(R (R Z280 u78 78) u86 86)⟩,⟨Z1355,(R (R Z5049 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u111 Z2234 111),(R Z5776 u106 106),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2943 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4354 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5183 u86 86),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2469,Z6002,Z2469,Z2469⟩,⟨(R (R Z3207 u125 125) u128 128),Z7076,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z905 90),Z4619,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u53 Z1881 53),(R Z5455 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2681,Z6370,Z2681,Z2681⟩,⟨Z3547,(R (R Z7289 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3840,Z7584,(R u4 Z146 4)⟩,⟨Z1180,(R (R Z4978 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2070,Z5673,Z2070,Z2070⟩,⟨(R u117 Z2836 117),Z6748,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4118 u15 15) u79 79),Z7797,(R u4 Z340 4)⟩,⟨Z1448,(R Z5072 u86 86),Z1448,Z1448⟩,⟨Z2274,Z5800,Z2274,Z2274⟩,⟨Z2999,Z6923,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),Z4414,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1735,Z5228,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6126,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3335,Z7128,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z973 4),Z4690,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1942,(R Z5480 u91 91),Z1942,Z1942⟩,⟨Z2706,Z6462,Z2706,Z2706⟩,⟨Z3635,(R (R Z7352 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R (R Z7629 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1235,(R (R Z5008 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5699,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2891,Z6782,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),(R Z4182 u86 86),(R (R Z7839 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1500,(R Z5129 u86 86),Z1500,Z1500⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5843,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R u121 Z3039 121),Z6977,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4513 u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1797,(R Z5275 u106 106),Z1797,Z1797⟩,⟨Z2607,Z6210,Z2607,Z2607⟩,⟨Z3413,(R (R Z7187 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R (R Z4906 u15 15) u79 79) u86 86) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1967,Z5521,Z1967,Z1967⟩,⟨(R u53 Z2729 53),Z6553,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3707,Z7412,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,Z7463,(R u65 Z26 65)⟩,⟨Z1098,(R (R Z4931 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u111 Z2011 111),Z5553,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2757 53),(R (R Z6685 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4066 u15 15) u79 79),(R (R Z7726 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u90 Z1331 90),(R (R Z5037 u15 15) u79 79),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2213,Z5746,Z2213,Z2213⟩,⟨(R u57 Z2926 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4322 u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1634 96),(R Z5162 u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z5869,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7056,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4579 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),Z5311,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,Z6310,Z2665,Z2665⟩,⟨Z3528,Z7252,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,Z7518,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1163,(R (R (R Z4964 u15 15) u79 79) u91 91),Z1163,Z1163⟩,⟨Z2047,Z5584,Z2047,Z2047⟩,⟨(R u53 Z2808 53),Z6732,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z304,(R (R Z4104 u15 15) u79 79),Z7759,Z304⟩,⟨Z1404,(R (R Z5053 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2243,(R Z5780 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2947 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4365 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u1 Z1663 1),(R Z5189 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2480 u64 64),Z6022,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7087,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z938,Z4659,Z938,Z938⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5463 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2690,Z6402,Z2690,Z2690⟩,⟨Z3583,Z7296,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3859,Z7593,(R u4 Z151 4)⟩,⟨Z1186,(R (R Z4995 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2076,Z5677,Z2076,Z2076⟩,⟨(R u117 Z2846 117),Z6759,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4124 u86 86),(R (R Z7807 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1471,(R (R Z5093 u86 86) u91 91),Z1471,Z1471⟩,⟨Z2287,Z5806,Z2287,Z2287⟩,⟨(R u57 Z3003 57),Z6934,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z607 14),Z4472,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1750,Z5234,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6150,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,Z7141,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z982 4),Z4696,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1949,(R Z5492 u91 91),Z1949,Z1949⟩,⟨Z2713,Z6486,Z2713,Z2713⟩,⟨Z3644,Z7366,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R (R Z7651 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2140,Z5705,Z2140,Z2140⟩,⟨Z2898,Z6789,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z392 1),Z4198,(R (R Z7851 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u14 Z1520 14),(R Z5136 u86 86),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2360,Z5849,Z2360,Z2360⟩,⟨(R Z3073 u64 64),Z6997,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z665 14),Z4537,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1814,Z5281,Z1814,Z1814⟩,⟨Z2611,Z6234,Z2611,Z2611⟩,⟨Z3424,Z7195,Z3424,Z3424⟩⟩,⟨⟨Z1023,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z1023,Z1023⟩,⟨Z1971,Z5528,Z1971,Z1971⟩,⟨(R u53 Z2736 53),Z6581,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3713,Z7423,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31654 ok31654)
