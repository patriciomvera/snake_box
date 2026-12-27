import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s27842 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 140752254074968) (lf 90117)) (node (lf 7046766629) (lf 15435874350) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 9371927886321861476428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023323630321834) (lf 7305586271203111387150) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1138699) (lf 9060057093) (lf 1138699) (lf 1138699)) (node (lf 3825639445) (lf 131956025983066) (lf 3825639445) (lf 3825639445)) (node (lf 52232641470487) (lf 1022418279878557708) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023669) (lf 6051225692985136201750) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 8926167086) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 1144039658134208556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 1022413883174158368) (lf 16980386013) (lf 16980386013)) (node (lf 1108019664322756792) (lf 1153018272367902752) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14832328853) (lf 125351037140999) (lf 14832328853) (lf 14832328853)) (node (lf 15503794375) (lf 8855446060660679245876) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041039229124) (lf 1022439174357893188) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 7674701315354766327856) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 3959791659) (lf 102266795671606) (lf 3959791659) (lf 3959791659)) (node (lf 53331750395977) (lf 1026943867054456916) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 990888684574605326) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624369291) (lf 14362386518) (lf 13624369291) (lf 13624369291)) (node (lf 34638441930791) (lf 139654083887216) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 1022408384407977998) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 6789194535126662774806) (lf 2007157) (lf 2007157))) (node (node (lf 10256777027746147745798) (lf 1026919677798285319) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8523341879) (lf 131948912214062) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 1130511269615927332) (lf 17114587351) (lf 17114587351)) (node (lf 1153060609606910172) (lf 990906277968871456) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15100813465) (lf 1135026961925505114) (lf 15100813465) (lf 15100813465)) (node (lf 13490512069) (lf 1144014369366638646) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 140754334384208) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 990910677089189936) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1613957) (lf 3260777) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 125356808634426) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948497) (lf 9298185951520720978006) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 6051207677487115059220) (lf 1974385) (lf 1974385))) (node (node (lf 79174434898054) (lf 17046757502) (lf 79174434898054) (lf 79174434898054)) (node (lf 105015642841239) (lf 1144013269854748716) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691792317210438467608) (lf 1022421578950361108) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800631) (lf 8560262110191096102934) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410069) (lf 1035927978779656246) (lf 3825410069) (lf 3825410069)) (node (lf 4228259873) (lf 819754093865517108) (lf 4228259873) (lf 4228259873)) (node (lf 141302345490641) (lf 140752723427366) (lf 141302345490641) (lf 141302345490641)) (node (lf 9408965512754617893054) (lf 7969786163542802956324) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 1135033558256893959) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 918836584202731578) (lf 13758980291) (lf 13758980291)) (node (lf 16175145189) (lf 5903624713299868942348) (lf 16175145189) (lf 16175145189)) (node (lf 3309863) (lf 140752253812792) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959857203) (lf 15033172052) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 9372081019704308629600) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314385) (lf 7231862348601457147924) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805715085) (lf 131948911886341) (lf 10805715085) (lf 10805715085)) (node (lf 101717107974297) (lf 126450682986540) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510733439179) (lf 1022431474689376278) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577798361) (lf 8560226083593100328986) (lf 16577798361) (lf 16577798361))) (node (node (lf 50031738707979) (lf 1135009369739460666) (lf 50031738707979) (lf 50031738707979)) (node (lf 97926090784102505085681668) (lf 9371864822732938641460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9445746397715736690848) (lf 124809335210040) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120682653817520134) (lf 688172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301387) (lf 8412697184591615311930) (lf 121510062301387) (lf 121510062301387)) (node (lf 614443) (lf 7969786150348663422988) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 7969930296323065118788) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 1153049062854688862) (lf 548871)) (node (lf 11342766245) (lf 100067638165556) (lf 11342766245) (lf 11342766245)) (node (lf 14966988999) (lf 9371954907919625748556) (lf 14966988999) (lf 14966988999)) (node (lf 7584194637) (lf 8559982882616152113166) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812062219) (lf 1089580) (lf 1812062219) (lf 1812062219)) (node (lf 101716973740197) (lf 126458870415456) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 1022425976460066828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 6493974572352735019030) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 131950455947310) (lf 14161240211) (lf 14161240211)) (node (lf 3959857197) (lf 1144052852273938476) (lf 3959857197) (lf 3959857197)) (node (lf 53332690034775) (lf 1022425977802244128) (lf 53332690034775) (lf 53332690034775)) (node (lf 1024123) (lf 8191183119025716002848) (lf 1024123) (lf 1024123))) (node (node (lf 14832377997) (lf 138547391594580) (lf 14832377997) (lf 14832377997)) (node (lf 8486466154191170060422) (lf 9298185932829023305780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 65427989127239) (lf 1022431477910601798) (lf 65427989127239) (lf 65427989127239)) (node (lf 3178773) (lf 1153025970023153712) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 119858981978166) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192721) (lf 1144040757645852756) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 1153025967741452302) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652990688889487364) (lf 15301910628) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638307581975) (lf 5637521452) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 1022425976594284558) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564565) (lf 8191147084731138834454) (lf 7852564565) (lf 7852564565))) (node (node (lf 118209782145171) (lf 1035926879402246196) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216672815) (lf 1135024762163740718) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 124809335046180) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902529086) (lf 8191327234213792120864) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422904355) (lf 1080987064931844192) (lf 3422904355) (lf 3422904355)) (node (lf 14027399365) (lf 8855401025763917086774) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 140752723837016) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211553) (lf 999920075367235632) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 62125695688749) (lf 139650460008506) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353681) (lf 8855446081551400173658) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 8559964871516177481748) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473615) (lf 100064484048940) (lf 3288473615) (lf 3288473615)) (node (lf 135801968320663) (lf 918836583665713196) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 1022435872601735188) (lf 14564384921) (lf 14564384921)) (node (lf 2089207) (lf 6051252716781923729434) (lf 2089207) (lf 2089207))) (node (node (lf 10268893333) (lf 1135007170716205110) (lf 10268893333) (lf 10268893333)) (node (lf 3825606689) (lf 7527109350565335220276) (lf 3825606689) (lf 3825606689)) (node (lf 141302345474265) (lf 1022425978875985968) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249067233) (lf 1153018272636338212) (lf 17249067233) (lf 17249067233))) (node (node (lf 125906229436579) (lf 1135039056419192944) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794251) (lf 8855355991966666555450) (lf 1794251) (lf 1794251)) (node (lf 16175145161) (lf 1153003977374351372) (lf 16175145161) (lf 16175145161)) (node (lf 3457327) (lf 7969930293024530235454) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384583) (lf 3391869) (lf 1384583) (lf 1384583)) (node (lf 12282405043) (lf 16912449620) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 9372081021903331885156) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464107210014928) (lf 7010555462912068419604) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14027071633) (lf 138547391594540) (lf 14027071633) (lf 14027071633)) (node (lf 12416622761) (lf 981902372551442476) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 1044959918186889238) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248985305) (lf 1153049058291286042) (lf 17248985305) (lf 17248985305))) (node (node (lf 12550627475) (lf 112155823800325) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311491) (lf 8043744285419708792884) (lf 125907840311491) (lf 125907840311491)) (node (lf 811075) (lf 1022424880303865918) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 8191210143922015158310) (lf 3211529) (lf 3211529))) (node (node (lf 819747502366670982) (lf 15301640236) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121510062301381) (lf 9298167921729048674362) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056429) (lf 7010591487311040937996) (lf 2056429) (lf 2056429)) (node (lf 3162439) (lf 140752253911108) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 117659824472116) (lf 11879653541) (lf 11879653541)) (node (lf 14966907023) (lf 9372081008709192351820) (lf 14966907023) (lf 14966907023)) (node (lf 7315693613) (lf 8560009904213916385294) (lf 7315693613) (lf 7315693613))) (node (node (lf 9597722763) (lf 12080685108) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 126459138850916) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1022439170599796748) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 7969714098252183502870) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 819754097288069172) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1024053) (lf 1144013269854748718) (lf 1024053) (lf 1024053)) (node (lf 1576329145255452758) (lf 1022439171941974048) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 2089211) (lf 7969849211738563002400) (lf 2089211) (lf 2089211))) (node (node (lf 120957017735316) (lf 1026938371845161046) (lf 120957017735316) (lf 120957017735316)) (node (lf 5973286983) (lf 9372026952319524274228) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 1044959921408114758) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293461) (lf 8191237171017337569328) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288703013) (lf 131953610063926) (lf 3288703013) (lf 3288703013)) (node (lf 101553901350691461164236816) (lf 8855419057754612645974) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 1153035863346249742) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797121270329483268) (lf 15436144742) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101717107957927) (lf 138546786975788) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 1022439170734014478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007269) (lf 990896381692985366) (lf 2007269) (lf 2007269))) (node (node (lf 963870386017198214) (lf 1135006071070359604) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 139650796044470) (lf 1080987063388209198) (lf 139650796044470) (lf 139650796044470)) (node (lf 1585320401457315872) (lf 1022418281623388198) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 141304358953183) (lf 140752253616160) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11476983971) (lf 1144037459110920199) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 8412724203990356328502) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960214593576) (lf 17181728988) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178789) (lf 1153049059767681072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 11879645328) (lf 123158993305676) (lf 11879645328) (lf 11879645328)) (node (lf 6107603027) (lf 9371972930014716657754) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363537) (lf 6493974571253223391252) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5435957261) (lf 112155286667269) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 112155823800364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 140754333892628) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 6493992588950267789338) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 918836587491065914) (lf 10805780629) (lf 10805780629)) (node (lf 13356277955) (lf 8412553066105004310580) (lf 13356277955) (lf 13356277955)) (node (lf 141302345474209) (lf 1044959919931719728) (lf 141302345474209) (lf 141302345474209)) (node (lf 17248952545) (lf 1153035864822644772) (lf 17248952545) (lf 17248952545))) (node (node (lf 8412526037914533249156) (lf 1144052852743716988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 1080966172667183162) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 6493992581253686394892) (lf 893027) (lf 893027)) (node (lf 3424567) (lf 1153040264614051902) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646725) (lf 3506557) (lf 1646725) (lf 1646725)) (node (lf 12550856883) (lf 125358687682646) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486623764) (lf 1022395190134030348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445818464106941382832) (lf 1153018271562596372) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1543675923) (lf 139646903238700) (lf 1543675923) (lf 1543675923)) (node (lf 4228341787) (lf 1008926169741606956) (lf 4228341787) (lf 4228341787)) (node (lf 9224371956933029609626) (lf 1022421579353014298) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16443449529) (lf 7010510433512864399392) (lf 16443449529) (lf 16443449529))) (node (node (lf 14698373275) (lf 1035940073407561804) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 9371909858729212428340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747)) (node (lf 3326217) (lf 1153040263003439142) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981061849222) (lf 17046683692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 9371972912422530613306) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056431) (lf 999920072951316492) (lf 2056431) (lf 2056431)) (node (lf 3293511) (lf 140752253927494) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 126455917625396) (lf 15637815465) (lf 15637815465)) (node (lf 1071978771065159822) (lf 1080981565829988436) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175177957) (lf 990883187016384526) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403045515) (lf 13691314252) (lf 10403045515) (lf 10403045515)) (node (lf 9002839869819446395028) (lf 131956831289446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1022398488803180558) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 7674584207470803320854) (lf 1859795) (lf 1859795))) (node (node (lf 12147957909) (lf 98961684070407) (lf 12147957909) (lf 12147957909)) (node (lf 4228341815) (lf 1144016568389681198) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862871) (lf 1022408385884373028) (lf 140202833862871) (lf 140202833862871)) (node (lf 1711436586065756268) (lf 1153025968949411872) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1318945) (lf 1135024762902249558) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 9371783759039157452854) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 124809335406672) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227927) (lf 7969930285327948841008) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3424613) (lf 565253) (lf 565253)) (node (lf 90673421184014633310388236) (lf 12482936890) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15101206729) (lf 9298167937122211463254) (lf 15101206729) (lf 15101206729)) (node (lf 1974511) (lf 140752253468686) (lf 1974511) (lf 1974511))) (node (node (lf 918813498284261508) (lf 16912449543) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802505339063) (lf 98961684070444) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1022405086275698708) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 990900779739562006) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797335) (lf 1144013270459334708) (lf 2214797335) (lf 2214797335)) (node (lf 516145) (lf 1135039055815114798) (lf 516145) (lf 516145)) (node (lf 123710025212065) (lf 1022431475763118118) (lf 123710025212065) (lf 123710025212065)) (node (lf 140203773386943) (lf 6789194542823244169252) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528894308389) (lf 1135032459349426276) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107537483) (lf 9298194941127789690934) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404873) (lf 5903597691702104670220) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 1153025970560024632) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3359091) (lf 204817) (lf 204817)) (node (lf 131953274978448) (lf 138552156323916) (lf 131953274978448) (lf 131953274978448)) (node (lf 14698602707) (lf 8855464099248444571744) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 8191075026037589147668) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956877) (lf 117656670355500) (lf 9731956877) (lf 9731956877)) (node (lf 3825655861) (lf 1080976068271767596) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388194831515674) (lf 1022413882503069718) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577781943) (lf 8560081968405024210970) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942553) (lf 1035930177802911802) (lf 14563942553) (lf 14563942553)) (node (lf 8338874188302428700867) (lf 8265060178308352278580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345375905) (lf 140754334122032) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227907) (lf 8191147093527231856678) (lf 3227907) (lf 3227907))) (node (node (lf 30239724199971) (lf 12080021548) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388872717) (lf 8265105217603160948794) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007727) (lf 6789194529629104635916) (lf 1007727) (lf 1007727)) (node (lf 3350935) (lf 1153043563148984382) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 3441023) (lf 1384601) (lf 1384601)) (node (lf 6863008549520194945170) (lf 139652339056726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 1022405085738827788) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 1153029266679037972) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 100064484048942) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 1080987063388209196) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103053766861) (lf 124809334964250) (lf 139103053766861) (lf 139103053766861)) (node (lf 15638143161) (lf 7674638256163890004000) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805797013) (lf 1144026464598868044) (lf 10805797013) (lf 10805797013)) (node (lf 12027664485213765386246) (lf 8855419039062914973748) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076773038304280612) (lf 1022425980218163268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260685) (lf 8191183127821809025072) (lf 3260685) (lf 3260685))) (node (node (lf 3825541159) (lf 688174) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629901) (lf 1144026463994544204) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 1153002877996924942) (lf 1859755) (lf 1859755)) (node (lf 3457357) (lf 999920077514719312) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90119) (lf 3260753) (lf 1153049062452035672) (lf 90119)) (node (lf 3825606697) (lf 16107044910) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 8412724216084984234060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 7674521152677973508110) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 98965106622469) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 138553095848026) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 1022421578413490188) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 7231817313704694988822) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 117656804573230) (lf 12013723795) (lf 12013723795)) (node (lf 483381) (lf 1144040757645852716) (lf 483381) (lf 483381)) (node (lf 16980353229) (lf 1022418281220735008) (lf 16980353229) (lf 16980353229)) (node (lf 1153056760108089528) (lf 7010591498306157215776) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14832328845) (lf 126452897726548) (lf 14832328845) (lf 14832328845)) (node (lf 127008023060679) (lf 9298167918430513791028) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229092) (lf 1044959921273897028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 7969849220534656024624) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 3154468899) (lf 112162400469046) (lf 3154468899) (lf 3154468899)) (node (lf 62127843418185) (lf 1080987063388209236) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980484301) (lf 1153018271159943182) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 14362402902) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930775) (lf 139654889193596) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 1022413881966198798) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 7010555464011580047382) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546404981246148614) (lf 1026919680147488820) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341871) (lf 139646433132590) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621479638) (lf 1022425978070679588) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1139548161054703836) (lf 8560226086891635212320) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15100813457) (lf 1026943867054456839) (lf 15100813457) (lf 15100813457)) (node (lf 14027399367) (lf 8043744286519220420662) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 124809335472216) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244315) (lf 8191327243009885143088) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 126456320278586) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353741) (lf 9298194958719975735382) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 6789077440436839301140) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 8925855788) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 918834384642424876) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210304249880) (lf 1022424877485293588) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986798679) (lf 1153040261929697302) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 1080963975053443126) (lf 5972893717) (lf 5972893717)) (node (lf 466993) (lf 7896026217641687826484) (lf 466993) (lf 466993)) (node (lf 123710025113761) (lf 140754334040102) (lf 123710025113761) (lf 123710025113761)) (node (lf 17249067261) (lf 990888686051000356) (lf 17249067261) (lf 17249067261))) (node (node (lf 88255274414894044026257412) (lf 1135033558995271782) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14698520779) (lf 8043699252721969889338) (lf 14698520779) (lf 14698520779)) (node (lf 132506789388457) (lf 6051198665889813790732) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457325) (lf 990899682912272446) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 3557187619) (lf 15301640276) (lf 3557187619) (lf 3557187619)) (node (lf 981902380672499858) (lf 9298194966416557129828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303419314353) (lf 7674584206371291693076) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456909) (lf 131950321729580) (lf 11879456909) (lf 11879456909)) (node (lf 12416639157) (lf 131948912214060) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439131) (lf 1022435872735952918) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577798329) (lf 1153035864151556122) (lf 16577798329) (lf 16577798329))) (node (node (lf 1270046982567772170) (lf 1144016568389681157) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 97926681079912863791333380) (lf 981883680853753908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746396616225063072) (lf 1044959920468590648) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3547567) (lf 1153022670817132582) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952419553286) (lf 14362001452) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082829) (lf 9371927876426256826426) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 990888684440387596) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 8560226106682844512324) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3473749) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 102266661453876) (lf 11879653543) (lf 11879653543)) (node (lf 14027382927) (lf 9371972922318135263308) (lf 14027382927) (lf 14027382927)) (node (lf 7584194605) (lf 1153006176531857422) (lf 7584194605) (lf 7584194605))) (node (node (lf 5033287691) (lf 1105964) (lf 5033287691) (lf 5033287691)) (node (lf 101716973740181) (lf 131956428636256) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1022431474018287628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 6789122477532624715798) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 138547525812270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389091381) (lf 918833285130780718) (lf 8389091381) (lf 8389091381)) (node (lf 69825498701915) (lf 1022431475360464928) (lf 69825498701915) (lf 69825498701915)) (node (lf 1040507) (lf 8560118000500578123808) (lf 1040507) (lf 1040507))) (node (node (lf 14832279693) (lf 138547525812308) (lf 14832279693) (lf 14832279693)) (node (lf 1646665) (lf 9371972909123995729972) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 1022435875957178438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195157) (lf 7674728336952530599984) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 123157516910646) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632368042000) (lf 1144046255204073556) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523751535) (lf 1153029266276384782) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887797105876965343236) (lf 15301927012) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424633159703) (lf 117653515911212) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1022431474152505358) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 1153018271696814102) (lf 7852564533) (lf 7852564533))) (node (node (lf 819738705199775878) (lf 1080962875541815348) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 140200551866551) (lf 1008926169741606958) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 1044959919126413348) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902398014) (lf 8560262115688654241824) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11208532131) (lf 1135030260326170720) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 9298122883533751631926) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227497) (lf 140754334449752) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244321) (lf 1044956071641022512) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 7583703087) (lf 13690896460) (lf 7583703087) (lf 7583703087)) (node (lf 8855446076609772716176) (lf 9298167939321234718810) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 6051225691885624573972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957263) (lf 102258474057733) (lf 5435957263) (lf 5435957263)) (node (lf 7010591510958326464662) (lf 1026922976333217836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 124809334915092) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 6493974574551758274586) (lf 2023655) (lf 2023655))) (node (node (lf 10805780631) (lf 1144014369836744758) (lf 10805780631) (lf 10805780631)) (node (lf 1441185969377509408) (lf 7896044232040197341236) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 123709890961569) (lf 1022431476434206768) (lf 123709890961569) (lf 123709890961569)) (node (lf 141304358904033) (lf 7674674287159932289060) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 125906229469349) (lf 1135039056553410672) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663115) (lf 9371864826031473524794) (lf 1663115) (lf 1663115)) (node (lf 16175145129) (lf 6051252709085342334988) (lf 16175145129) (lf 16175145129)) (node (lf 3522863) (lf 8191291221909447508030) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646727) (lf 3416479) (lf 1646727) (lf 1646727)) (node (lf 12550840499) (lf 17046683732) (lf 12550840499) (lf 12550840499)) (node (lf 64327135043605) (lf 9372026979807314968678) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014896) (lf 7231916391796985692180) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14027202705) (lf 138546786959367) (lf 14027202705) (lf 14027202705)) (node (lf 12416622745) (lf 1008923970718318636) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 140754333909014) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248985273) (lf 6789140497428692369440) (lf 17248985273) (lf 17248985273))) (node (node (lf 14698111123) (lf 963882479503720524) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 8265105214304626065460) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 1022431477373730878) (lf 1876195) (lf 1876195)) (node (lf 3227913) (lf 1153025969352065062) (lf 3227913) (lf 3227913))) (node (node (lf 1035920284480454790) (lf 15435874348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 9371954898024021098554) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 1153030365653811212) (lf 1941707) (lf 1941707)) (node (lf 3211591) (lf 1153049061109858372) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 12416524453) (lf 119858847760436) (lf 12416524453) (lf 12416524453)) (node (lf 1071978771065159878) (lf 1008923970718318676) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8389501005) (lf 1153009475066789902) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 12080701492) (lf 10403029131) (lf 10403029131)) (node (lf 828761849185206420) (lf 131956697071716) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881991) (lf 1044959917515800588) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 8560009908611962896406) (lf 2056419) (lf 2056419))) (node (node (lf 10182981044251920580612) (lf 837768495663366196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1024045) (lf 981884780365135918) (lf 1024045) (lf 1024045)) (node (lf 15101321435) (lf 1044959918857977888) (lf 15101321435) (lf 15101321435)) (node (lf 2056411) (lf 990896382364074016) (lf 2056411) (lf 2056411))) (node (node (lf 120957017735308) (lf 1035945571099918422) (lf 120957017735308) (lf 120957017735308)) (node (lf 7047028807) (lf 9372080995515052818484) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 140752723689542) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326229) (lf 1153029268558086192) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3514795) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 138550679928886) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206733) (lf 9371927891819419615318) (lf 15101206733) (lf 15101206733)) (node (lf 8523735087) (lf 8560262105793049591822) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731940491) (lf 16107233392) (lf 9731940491) (lf 9731940491)) (node (lf 101717107957911) (lf 139646432821292) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 1044959917650018318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007221) (lf 8191210135125922136086) (lf 2007221) (lf 2007221))) (node (node (lf 963870385950048390) (lf 1135006070465789959) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17047216314) (lf 1135030259721961518) (lf 17047216314) (lf 17047216314)) (node (lf 123710025212121) (lf 1022421580158320678) (lf 123710025212121) (lf 123710025212121)) (node (lf 141304358887615) (lf 1153043561135718432) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013854883) (lf 1144037459715145824) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 8486511180285328752694) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404901) (lf 17181925596) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195173) (lf 7674701319752812838968) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 16107577512) (lf 125358016593996) (lf 16107577512) (lf 16107577512)) (node (lf 6107619411) (lf 9371981937213971415130) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363505) (lf 6789122476433113088020) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 112159112134700) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 981896874993221676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844703002698) (lf 1022405086409916438) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114783959) (lf 7969732114849716273178) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393365) (lf 102263507550266) (lf 12416393365) (lf 12416393365)) (node (lf 14161584323) (lf 9297996781644673400884) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441489) (lf 140749300326448) (lf 141302345441489) (lf 141302345441489)) (node (lf 1157564759124345056) (lf 6789194543922755797030) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1026919682161262724) (lf 1144052852273938439) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921925) (lf 1135009369000935482) (lf 44535388921925) (lf 44535388921925)) (node (lf 893003) (lf 7010501415318493364236) (lf 893003) (lf 893003)) (node (lf 3473719) (lf 999920076306759742) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253521) (lf 3359103) (lf 1253521) (lf 1253521)) (node (lf 12282388643) (lf 126458199326806) (lf 12282388643) (lf 12282388643)) (node (lf 12544308434414017740820) (lf 1022398488668962828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445818463007429755056) (lf 7010591491709087449108) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812111379) (lf 139646432804871) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 1035947767908483116) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224362949183415074970) (lf 1022424877887946778) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248887001) (lf 6789194540624220913696) (lf 17248887001) (lf 17248887001))) (node (node (lf 120409073868947) (lf 1080976069815566412) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026932878448541828) (lf 8265123228703135580212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 140750239850558) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 7010591507102250238000) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 12214255662) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 9372026955618059157562) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958091) (lf 140752253452300) (lf 1958091) (lf 1958091)) (node (lf 3342663) (lf 1153049061244076102) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 131953475846196) (lf 15637881001) (lf 15637881001)) (node (lf 1071978771065127054) (lf 1135024762163740756) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980517101) (lf 1153012773601722382) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 688133) (lf 11476787339) (lf 11476787339)) (node (lf 1098977826827436180) (lf 138553901154406) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441649815) (lf 1022399588314824718) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 7969732112650693017622) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 963869285229969460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228341807) (lf 1080976068271767598) (lf 4228341807) (lf 4228341807)) (node (lf 17114603743) (lf 1022413883442593828) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 7674728328156437577760) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830169) (lf 1035947770123173978) (lf 6509830169) (lf 6509830169)) (node (lf 5973352521) (lf 918834385179476022) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 1022439175163199568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 990906279042613296) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3457381) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 117660227125306) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948553) (lf 9371954913417183887446) (lf 16174948553) (lf 16174948553)) (node (lf 17114718439) (lf 1153043559927758862) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 16912539772) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 981883680853491756) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1022407285298987028) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 1153030366324899862) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 837769595174993974) (lf 3825410071) (lf 3825410071)) (node (lf 516129) (lf 1144046255204073518) (lf 516129) (lf 516129)) (node (lf 123710025179345) (lf 1022435873809694758) (lf 123710025179345) (lf 123710025179345)) (node (lf 9445881521099734106334) (lf 7010555471708161441828) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894341157) (lf 1144039658738401380) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521091) (lf 9371981917422762115126) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404841) (lf 6493893502061884063756) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162407) (lf 990906279579484216) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335889) (lf 3391859) (lf 335889) (lf 335889)) (node (lf 131953274978448) (lf 139651667968076) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134467) (lf 9371972933313251541088) (lf 14430134467) (lf 14430134467)) (node (lf 141303419347153) (lf 8560009907512451268628) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10805715087) (lf 119852807585797) (lf 10805715087) (lf 10805715087)) (node (lf 31339772813353) (lf 1144026463994478636) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825607806998102042) (lf 1022418280549646358) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577650871) (lf 1153018271965249562) (lf 16577650871) (lf 16577650871))) (node (node (lf 14564139161) (lf 1035930177937129530) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 8412634130898297126964) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 1022421581366280248) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260675) (lf 8560081975002093977638) (lf 3260675) (lf 3260675))) (node (node (lf 56628540203047) (lf 12214255660) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531386436) (lf 8412679170193105797178) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 7010555458514021908492) (lf 909387) (lf 909387)) (node (lf 3473729) (lf 1153049060707205182) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1646745) (lf 3473791) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 123159932829786) (lf 1482805) (lf 1482805)) (node (lf 65427317923927) (lf 1022407284762116108) (lf 65427317923927) (lf 65427317923927)) (node (lf 974931) (lf 1153035863748902932) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 100064618266670) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 1135030259721961516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853197) (lf 140752723329050) (lf 14832853197) (lf 14832853197)) (node (lf 1153056760913527000) (lf 990888685782564896) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10805797005) (lf 117656804573268) (lf 10805797005) (lf 10805797005)) (node (lf 12027736542807803314182) (lf 9371927873127721943092) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076771388835266596) (lf 1022431477776384068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293453) (lf 8560118009296671146032) (lf 3293453) (lf 3293453))) (node (node (lf 7046766631) (lf 14362001454) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 8486466156383682871372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056395) (lf 5682272792713718054926) (lf 2056395) (lf 2056395)) (node (lf 3490125) (lf 140752254009424) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 140752388325470) (lf 155655)) (node (lf 7046832169) (lf 16912449582) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 8486511192379956658252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 7969669057857863204878) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812045835) (lf 100064618266629) (lf 1812045835) (lf 1812045835)) (node (lf 3557072917) (lf 139652607492186) (lf 3557072917) (lf 3557072917)) (node (lf 65427317907479) (lf 1022424876948422668) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007267) (lf 8559982887014198624278) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 126452897726510) (lf 14161207443) (lf 14161207443)) (node (lf 483373) (lf 1135039055815114796) (lf 483373) (lf 483373)) (node (lf 1135030266232520908) (lf 1022421579755667488) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1153055660596461752) (lf 7674674284960909033504) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10805747853) (lf 131948912214021) (lf 10805747853) (lf 10805747853)) (node (lf 15503777987) (lf 9371954894725486215220) (lf 15503777987) (lf 15503777987)) (node (lf 9003056068993060733092) (lf 140752723673156) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260687) (lf 990896383437815856) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 12214501430) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192781) (lf 1144037459110920276) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135039063399366860) (lf 1153022669206519822) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1155085) (lf 14630838362) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 98959536537644) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 1022418280012775438) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566549) (lf 7674638250666331865110) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777044238889312262) (lf 1035926879268028468) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 69823216705591) (lf 981902372551442478) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1022431475628900388) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 1153035864554209312) (lf 2089087) (lf 2089087))) (node (node (lf 123156108083344) (lf 1026943869403299936) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270279) (lf 8265105215404137693238) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243913) (lf 1022439175700070488) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277083) (lf 8560262124484747264048) (lf 3277083) (lf 3277083)))) (node (node (node (lf 122887) (lf 3359083) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169870) (lf 131953878499386) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579089) (lf 8412724223781565628506) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695729) (lf 7231799298206673846292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1140973581) (lf 9060073516) (lf 1140973581) (lf 1140973581)) (node (lf 105015642742935) (lf 1135007169977434156) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272279) (lf 1130511268542185492) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 140752253534230) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 1080963975187660854) (lf 3825475609) (lf 3825475609)) (node (lf 466977) (lf 8486322028001467220020) (lf 466977) (lf 466977)) (node (lf 141302345490593) (lf 1022418282294476848) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002353) (lf 8191147092427720228900) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88255274414894044227608580) (lf 1144040758115811430) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13758980235) (lf 8265060181606887161914) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 6493920523659648335884) (lf 15638241481) (lf 15638241481)) (node (lf 3359023) (lf 990900782423916606) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 15435874388) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 9371981942711529554020) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 990882087907393556) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940557) (lf 131948911886343) (lf 14026940557) (lf 14026940557)) (node (lf 12416639145) (lf 138546787287084) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 124809334931478) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577667257) (lf 8560262112390119358490) (lf 16577667257) (lf 16577667257))) (node (node (lf 1270064574753816586) (lf 1144016568860000314) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 97926681115941660810297348) (lf 1026919677798547508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 140752723574840) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 7674701309857208188966) (lf 3383707) (lf 3383707))) (node (node (lf 127005875314855) (lf 14630469676) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 8412724206189379584058) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 8191147079233580695564) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 8560262135479863541828) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 112162266251316) (lf 12416524455) (lf 12416524455)) (node (lf 14966988943) (lf 9371981929517390020684) (lf 14966988943) (lf 14966988943)) (node (lf 8389501029) (lf 6493974567954688507918) (lf 8389501029) (lf 8389501029))) (node (node (lf 2885902347) (lf 1089582) (lf 2885902347) (lf 2885902347)) (node (lf 101716973625493) (lf 138553498501216) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 1022435872064864268) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 7231844335302459260950) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 139647037456430) (lf 1220629) (lf 1220629)) (node (lf 8389091373) (lf 98961684070446) (lf 8389091373) (lf 8389091373)) (node (lf 69825498701911) (lf 1022435873407041568) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007707) (lf 1153022670414479392) (lf 1007707) (lf 1007707))) (node (node (lf 87971266199692) (lf 139647037456468) (lf 87971266199692) (lf 87971266199692)) (node (lf 4899528773) (lf 9298194940028278063156) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 124809335324742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227925) (lf 7969876242132420296752) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 102266058326154) (lf 125356540198966) (lf 102266058326154) (lf 102266058326154)) (node (lf 12396716465226405969936) (lf 1144052852273938516) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584210991) (lf 1153030365788028942) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 15436128358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855654) (lf 119852807602220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 1022435872199081998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 7674674279463350894614) (lf 7852433461) (lf 7852433461))) (node (node (lf 963853893275631750) (lf 1080962874132037639) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819316918) (lf 1080983764853276718) (lf 12819316918) (lf 12819316918)) (node (lf 53332287299617) (lf 140752723410980) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544365527102) (lf 999920074293493792) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11476967587) (lf 1135030260460388448) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 8486484158687564480566) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 124809469722718) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277089) (lf 140752253747248) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 7583703085) (lf 117661435084876) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 9371954915616207143002) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 8559982885914686996500) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731789) (lf 102263507337260) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 1080966172666970156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272217) (lf 1044959918052671508) (lf 15101272217) (lf 15101272217)) (node (lf 2023639) (lf 7231844337501482516506) (lf 2023639) (lf 2023639))) (node (node (lf 12416393367) (lf 1144014369970962486) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 8043618184630142189620) (lf 4765294659) (lf 4765294659)) (node (lf 141302345474257) (lf 1022435874480783408) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050865) (lf 8560118002699601379364) (lf 17249050865) (lf 17249050865))) (node (node (lf 810740302977712260) (lf 1144046255673950320) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698504387) (lf 1008908577555513402) (lf 14698504387) (lf 14698504387)) (node (lf 8855486620552901755048) (lf 6493974566855176880140) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309873) (lf 990910678028714046) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187973) (lf 3441021) (lf 1187973) (lf 1187973)) (node (lf 12148170915) (lf 119861129461846) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 9372081023002843512934) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8892402629997261095088) (lf 7674638249566820237332) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7674638256168252850316) (lf 138547525812268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 833265998702641304) (lf 1080981565829988396) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956933029675210) (lf 1022405086678351898) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16443580633) (lf 7010501426313609642016) (lf 16443580633) (lf 16443580633))) (node (node (lf 12550627467) (lf 1008918475777507404) (lf 12550627467) (lf 12550627467)) (node (lf 918844288368394372) (lf 8855401024664405458996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 1022435875420307518) (lf 1892579) (lf 1892579)) (node (lf 3260681) (lf 1153029267886997542) (lf 3260681) (lf 3260681))) (node (node (lf 8486322021408760414342) (lf 16107044908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960662733) (lf 8855464078357723643962) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941675) (lf 1153035863212032012) (lf 1941675) (lf 1941675)) (node (lf 3227975) (lf 8560262136579375169606) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 123157382692916) (lf 15637749925) (lf 15637749925)) (node (lf 999913480043151502) (lf 1026938369496236116) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8389500973) (lf 6493992582353198022670) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 12483354682) (lf 11476770955) (lf 11476770955)) (node (lf 1098979476296319140) (lf 138553766936676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653084887) (lf 140752723214348) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 1153009475603660822) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840614172431630340) (lf 918833288956182580) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389042221) (lf 1135007169977434158) (lf 8389042221) (lf 8389042221)) (node (lf 140202833862875) (lf 140752723378208) (lf 140202833862875) (lf 140202833862875)) (node (lf 2056379) (lf 8191210140623480274976) (lf 2056379) (lf 2056379))) (node (node (lf 120956615032972) (lf 1080981567373705302) (lf 120956615032972) (lf 120956615032972)) (node (lf 5436416069) (lf 7527109351664846848054) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 140754334302278) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162391) (lf 990900781484392496) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3375461) (lf 172037) (lf 172037)) (node (lf 3288702989) (lf 139650191573046) (lf 3288702989) (lf 3288702989)) (node (lf 16174948557) (lf 8412724221582542372950) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 1153040261392826382) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758472331) (lf 16912449541) (lf 13758472331) (lf 13758472331)) (node (lf 105015777091751) (lf 837768490630152236) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 140752723230734) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 8560172038198548529174) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 1144013270325116980) (lf 1253401) (lf 1253401)) (node (lf 17047216310) (lf 1144039658134208558) (lf 17047216310) (lf 17047216310)) (node (lf 123710025212113) (lf 1022424878693253158) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358756543) (lf 1153049058693939232) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8855446061760190873654) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 140753059471464) (lf 15638257893) (lf 15638257893)) (node (lf 3227941) (lf 8191210153817619808312) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204807) (lf 3482023) (lf 204807) (lf 204807)) (node (lf 131953274978448) (lf 126457528238156) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107586627) (lf 9372026973210245202010) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 7674566191972782178324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 5637505029) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 1008918473160097836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002650) (lf 1022407285433204758) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114783927) (lf 6789194537325686030362) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563877013) (lf 963872583764852794) (lf 14563877013) (lf 14563877013)) (node (lf 14161600707) (lf 9371783757939645825076) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 140752723509296) (lf 123709622460577) (lf 123709622460577)) (node (lf 3187075) (lf 7674638259462424887334) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682362613892) (lf 1144052852877934716) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535388921869) (lf 1144016568389894202) (lf 44535388921869) (lf 44535388921869)) (node (lf 892971) (lf 8191093036038052151308) (lf 892971) (lf 892971)) (node (lf 3178809) (lf 1044956072580546622) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384593) (lf 3383707) (lf 1384593) (lf 1384593)) (node (lf 12550824099) (lf 131955757547606) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486509076) (lf 1022399588180606988) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974965) (lf 7674674278363839266836) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 139647037456428) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 1080983764853276716) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 1022431474957811738) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248886969) (lf 7010555469509138186272) (lf 17248886969) (lf 17248886969))) (node (node (lf 120409073868939) (lf 1135019265209892940) (lf 120409073868939) (lf 120409073868939)) (node (lf 1026932878649892996) (lf 8412697181293080428596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 140752723623998) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 7674674293757002055728) (lf 3195149) (lf 3195149))) (node (node (lf 2751782949) (lf 12482723886) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 9372080998813587701818) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958059) (lf 1153049057351761932) (lf 1958059) (lf 1958059)) (node (lf 3375437) (lf 990910679236673616) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (node (lf 1071978770662473870) (lf 1035947767908483156) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177933) (lf 7010555459613533536270) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624270987) (lf 1089620) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296204436) (lf 139653412798566) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804250415255) (lf 1022405085873045518) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 7674593214670058078230) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1008905281503756340) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 119852807913518) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 1022418281489170468) (lf 14967070935) (lf 14967070935)) (node (lf 1153060609606975724) (lf 8560172043696106668064) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6509830161) (lf 1080983766396960858) (lf 6509830161) (lf 6509830161)) (node (lf 7047094345) (lf 963870381587464246) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 1044959922079203408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326231) (lf 8560226095687728234544) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1220741) (lf 3506533) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 119859250413626) (lf 26941189316623) (lf 26941189316623)) (node (lf 16175079633) (lf 8486529212276024311894) (lf 16175079633) (lf 16175079633)) (node (lf 1958119) (lf 1153049057485979662) (lf 1958119) (lf 1958119))) (node (node (lf 1215980696489771014) (lf 17046741118) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 135802102669463) (lf 1080962874132037676) (lf 135802102669463) (lf 135802102669463)) (node (lf 103971162662587912732344344) (lf 1022413882368851988) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800679) (lf 8560226081394077073430) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 918834388602028086) (lf 5972893719) (lf 5972893719)) (node (lf 4228325425) (lf 1144052852273938478) (lf 4228325425) (lf 4228325425)) (node (lf 141302345490649) (lf 124809335062566) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099734106302) (lf 7231916400593078714404) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88253503491431971867082756) (lf 1080990363466727526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521035) (lf 9372026953419035902006) (lf 6107521035) (lf 6107521035)) (node (lf 15638257865) (lf 7674485122781442850828) (lf 15638257865) (lf 15638257865)) (node (lf 3211559) (lf 1153035866164822072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598033) (lf 3424627) (lf 598033) (lf 598033)) (node (lf 1466419) (lf 14362001492) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 9371981940512506298464) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 1153009475469443092) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879456911) (lf 123154228576300) (lf 11879456911) (lf 11879456911)) (node (lf 3825655849) (lf 117653516222508) (lf 3825655849) (lf 3825655849)) (node (lf 122610379350227) (lf 1022424877619511318) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249001689) (lf 8560172040397571784730) (lf 17249001689) (lf 17249001689))) (node (node (lf 1269787) (lf 1080966174076698682) (lf 1269787) (lf 1269787)) (node (lf 46734412128323) (lf 8486421107193269551156) (lf 46734412128323) (lf 46734412128323)) (node (lf 8302034753247350751392) (lf 1022424879901212728) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3416479) (lf 1153018272770555942) (lf 3416479) (lf 3416479))) (node (node (lf 88858040197222780681601030) (lf 12482723884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386380) (lf 9371909862027747311674) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909355) (lf 7231916387398939181068) (lf 909355) (lf 909355)) (node (lf 3522881) (lf 990900782826569796) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646761) (lf 3506559) (lf 1646761) (lf 1646761)) (node (lf 3557187605) (lf 125358956118106) (lf 3557187605) (lf 3557187605)) (node (lf 52232775720983) (lf 1022408384273760268) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 1153040261795479572) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 102263507337262) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998013082) (lf 1144037459110920236) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353243) (lf 1022407286104293408) (lf 16980353243) (lf 16980353243)) (node (lf 1153056760913526968) (lf 8191147090228696973344) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14832378011) (lf 123154362794068) (lf 14832378011) (lf 14832378011)) (node (lf 98531217821732469624815622) (lf 8412724202890844700724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 1022435875822960708) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326221) (lf 1153022671488221232) (lf 3326221) (lf 3326221))) (node (node (lf 3288670245) (lf 14630469678) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 8412697194487219961932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 5903633721598635327502) (lf 2056363) (lf 2056363)) (node (lf 3178833) (lf 1153043564356943952) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286727) (lf 3375445) (lf 140753059414120) (lf 286727)) (node (lf 7046897705) (lf 17046683694) (lf 7046897705) (lf 7046897705)) (node (lf 14027415695) (lf 8855446073854818779212) (lf 14027415695) (lf 14027415695)) (node (lf 8389533805) (lf 1153003977508569102) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 8926167047) (lf 2885787659) (lf 2885787659)) (node (lf 7852171285) (lf 125359358771296) (lf 7852171285) (lf 7852171285)) (node (lf 65426780905495) (lf 1130511268005314572) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007251) (lf 6051252714582900473878) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 131950321729582) (lf 12013756563) (lf 12013756563)) (node (lf 1024059) (lf 1144046255204073516) (lf 1024059) (lf 1024059)) (node (lf 1826911) (lf 1022424878290599968) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 990893083829141536) (lf 2056315) (lf 2056315))) (node (node (lf 14832378005) (lf 131950455947348) (lf 14832378005) (lf 14832378005)) (node (lf 15503909063) (lf 8855464075059188760628) (lf 15503909063) (lf 15503909063)) (node (lf 9003074083391570215076) (lf 140754334285892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326223) (lf 8560145030894435418160) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3162463) (lf 1335435) (lf 1335435)) (node (lf 3154468875) (lf 117659958689846) (lf 3154468875) (lf 3154468875)) (node (lf 53331750395921) (lf 1144039658134208596) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 990896381156114446) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 15033491552) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239992635415) (lf 112155286683692) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1022424877082640398) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 990888685111476246) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782161559) (lf 1035926877187244039) (lf 118209782161559) (lf 118209782161559)) (node (lf 69823216705583) (lf 1080981565829988398) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 1022435873675477028) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529118) (lf 990910676015448096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 8486466144289054965814) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243881) (lf 1044959922616074328) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178785) (lf 1153040263674527792) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 3288719405) (lf 138550948364346) (lf 3288719405) (lf 3288719405)) (node (lf 132506252353737) (lf 8486511200076538052698) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 7969669061156398088212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731791) (lf 98964972404780) (lf 2214731791) (lf 2214731791)) (node (lf 135802505322647) (lf 1144014369366392876) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384969) (lf 1022431474555158548) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 1153049058022850582) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 1135007170581987382) (lf 5972959257) (lf 5972959257)) (node (lf 401441) (lf 9371765743541136310324) (lf 401441) (lf 401441)) (node (lf 123709890961617) (lf 1022424879364341808) (lf 123709890961617) (lf 123709890961617)) (node (lf 17249067249) (lf 8560081973902582349860) (lf 17249067249) (lf 17249067249))) (node (node (lf 99517145063587) (lf 1144040758250029158) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663171) (lf 8412634134196832010298) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 1153002877862707212) (lf 15638241449) (lf 15638241449)) (node (lf 3408175) (lf 1153030369009254462) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253511) (lf 3375485) (lf 1253511) (lf 1253511)) (node (lf 3691405347) (lf 16107044948) (lf 3691405347) (lf 3691405347)) (node (lf 64327403610181) (lf 9372026978707803340900) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419117745) (lf 6789194534027151147028) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879587985) (lf 131950455947308) (lf 11879587985) (lf 11879587985)) (node (lf 12416639129) (lf 139646433132588) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 1022439171270885398) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248985321) (lf 140752253567002) (lf 17248985321) (lf 17248985321))) (node (node (lf 10404369013426299748362) (lf 1144016568389681159) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 125907571876035) (lf 1144013269855010868) (lf 125907571876035) (lf 125907571876035)) (node (lf 843875) (lf 140754334187576) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 990896382766727206) (lf 3178761) (lf 3178761))) (node (node (lf 127005875298467) (lf 15033172012) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 8855446063959214129210) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 1153018271025725452) (lf 1941731) (lf 1941731)) (node (lf 3342661) (lf 1153040265016705092) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 12080283700) (lf 15637749927) (lf 15637749927)) (node (lf 16040730767) (lf 9372026965513663807564) (lf 16040730767) (lf 16040730767)) (node (lf 7315693645) (lf 7674566188674247294990) (lf 7315693645) (lf 7315693645))) (node (node (lf 5033385995) (lf 1105966) (lf 5033385995) (lf 5033385995)) (node (lf 134702591025317) (lf 139653010145376) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 124809334849548) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 7305631311597431685142) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 819754097153851444) (lf 46732801122323) (lf 46732801122323)) (node (lf 434221) (lf 1080962874132037678) (lf 434221) (lf 434221)) (node (lf 69825364451415) (lf 124809335013408) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072827) (lf 7674701306558673305632) (lf 2072827) (lf 2072827))) (node (node (lf 990879889287708812) (lf 1008923973335646294) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5436416071) (lf 9371981916323250487348) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 1022439174492110918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277077) (lf 990899681972748336) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3473761) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 126456051843126) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078722576) (lf 8265123247394833252438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523735143) (lf 8560226076996030562318) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797121270128132100) (lf 15435874311) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091763) (lf 123151745138732) (lf 105015777091763) (lf 105015777091763)) (node (lf 8191327264458147414166) (lf 124809334865934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072821) (lf 7674701301061115166742) (lf 2072821) (lf 2072821))) (node (node (lf 7896026202252887867526) (lf 1135006070465789957) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139650796044470) (lf 1144034160575987758) (lf 139650796044470) (lf 139650796044470)) (node (lf 1585320401457315920) (lf 140754334023716) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 115457101795695841518534718) (lf 1044956070567280672) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013838499) (lf 1144037459110920197) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 9371927874227233570870) (lf 14564335817) (lf 14564335817)) (node (lf 13282160193960348811304) (lf 127558584336488) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326241) (lf 1153043562209460272) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 91882494582086001678942224) (lf 119860458373196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 8855464095949909688410) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 6051252713483388846100) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473613) (lf 102263641554988) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 1144016568389681196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 140752723279892) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023607) (lf 8560009910810986151962) (lf 2023607) (lf 2023607))) (node (node (lf 14563877015) (lf 918836583665713157) (lf 14563877015) (lf 14563877015)) (node (lf 97322144410151951708749891) (lf 8264979113515059462196) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709890896033) (lf 124809335144496) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050849) (lf 990896382632509476) (lf 17249050849) (lf 17249050849))) (node (node (lf 1026913085091496068) (lf 1144046255808168048) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504331) (lf 1026922976333430842) (lf 14698504331) (lf 14698504331)) (node (lf 909421) (lf 7674566187574735667212) (lf 909421) (lf 909421)) (node (lf 3408183) (lf 8191327250706466537534) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384581) (lf 3473789) (lf 1384581) (lf 1384581)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 9372081028500401651824) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445818464107209818288) (lf 990888684977258516) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1204243) (lf 139646432804869) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1144031961552699436) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1022413882771505178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443580601) (lf 8560027928508030550048) (lf 16443580601) (lf 16443580601))) (node (node (lf 14698111115) (lf 1026932871938015237) (lf 14698111115) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 9298122882434240004148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1022439173955239998) (lf 1859779) (lf 1859779)) (node (lf 3293449) (lf 1153035864956862502) (lf 3293449) (lf 3293449))) (node (node (lf 1035927981128999046) (lf 16912449580) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510062301325) (lf 9298185936127558189114) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958115) (lf 1153040261258608652) (lf 1958115) (lf 1958115)) (node (lf 3260743) (lf 1153040265150922822) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 125356405981236) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074081079438) (lf 1035945568885194836) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315497005) (lf 1153011674090078222) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 13691297868) (lf 13624254603) (lf 13624254603)) (node (lf 1098979476296319124) (lf 139653278580836) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610110881943) (lf 140754333827084) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 7231862349700968775702) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 98964972666932) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 918836583665713198) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 140754333990944) (lf 15101321431) (lf 15101321431)) (node (lf 2072701) (lf 8560145022098342395936) (lf 2072701) (lf 2072701))) (node (node (lf 120957017686156) (lf 1135024762163740677) (lf 120957017686156) (lf 120957017686156)) (node (lf 5973286981) (lf 7896044233139708969014) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 1022435876628267088) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 1153030368069730352) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3391845) (lf 303109) (lf 303109)) (node (lf 3020201997) (lf 112162668904506) (lf 3020201997) (lf 3020201997)) (node (lf 14027432081) (lf 8855446079352376918102) (lf 14027432081) (lf 14027432081)) (node (lf 17114734831) (lf 999920073085534222) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758505101) (lf 16912523388) (lf 13758505101) (lf 13758505101)) (node (lf 105015777091735) (lf 918833285130780716) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 140754333843470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 1153029266813255702) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 1144013269854748679) (lf 1677910037) (lf 1677910037)) (node (lf 516153) (lf 1135033558256893998) (lf 516153) (lf 516153)) (node (lf 141302345490653) (lf 1022425978204897318) (lf 141302345490653) (lf 141302345490653)) (node (lf 140204310257855) (lf 1153012775078117412) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 55528357404707) (lf 1080989262411497477) (lf 55528357404707) (lf 55528357404707)) (node (lf 5167996995) (lf 9371972910223507357750) (lf 5167996995) (lf 5167996995)) (node (lf 16175145191) (lf 140754334580840) (lf 16175145191) (lf 16175145191)) (node (lf 3260709) (lf 8560145035292481929272) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598023) (lf 3506545) (lf 598023) (lf 598023)) (node (lf 16107577488) (lf 131955086458956) (lf 16107577488) (lf 16107577488)) (node (lf 6107586579) (lf 9372081016405773746266) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856721) (lf 7969714097152671875092) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436219409) (lf 8926167084) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 1035940071326973996) (lf 1515577) (lf 1515577)) (node (lf 12765696389844702937114) (lf 1022408384944848918) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16577781975) (lf 7231916395095520575514) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 1026922978548154426) (lf 12416458905) (lf 12416458905)) (node (lf 14161633475) (lf 8043699249423435006004) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441441) (lf 140749300523056) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195139) (lf 990888686185218086) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 376876) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8043744288718243676218) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 1153011673955860492) (lf 909411) (lf 909411)) (node (lf 3277113) (lf 140752253861950) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646737) (lf 3408255) (lf 1646737) (lf 1646737)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 990896381558767636) (lf 958547) (lf 958547))) (node (node (lf 3422773267) (lf 98964972404782) (lf 3422773267) (lf 3422773267)) (node (lf 105015911211163) (lf 1144034160575987756) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 1022435873004388378) (lf 15101305051) (lf 15101305051)) (node (lf 17248755897) (lf 7231916398394055458848) (lf 17248755897) (lf 17248755897))) (node (node (lf 981886983751221386) (lf 1135019265344110668) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1630279) (lf 8486484157588052852788) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 140754334236734) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 990893084902883376) (lf 3244301) (lf 3244301))) (node (node (lf 3288670247) (lf 13690830894) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 1080976068271833164) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859787) (lf 5534689832924518449166) (lf 1859787) (lf 1859787)) (node (lf 3391821) (lf 8560262142076933308496) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 139650057355316) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 1144034160575987796) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 7674638246268285353998) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 1106004) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 138554572243056) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 1022407284896333838) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 1153012774138593302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256632912558071889926) (lf 1026919680013271092) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228309039) (lf 125351037141038) (lf 4228309039) (lf 4228309039)) (node (lf 17114587355) (lf 1022424878559035428) (lf 17114587355) (lf 17114587355)) (node (lf 1153060609606975708) (lf 7969930276531855818784) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1297089471455625232) (lf 1135026961791287386) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047159881) (lf 981884780365381686) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 140752723771472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 1153035865627951152) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1351813) (lf 3457383) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 123157785346106) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206673) (lf 8855464093750886432854) (lf 15101206673) (lf 15101206673)) (node (lf 2089199) (lf 5903633724897170210836) (lf 2089199) (lf 2089199))) (node (node (lf 9961448974183116652550) (lf 17046683655) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015642841255) (lf 1135006070465789996) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691760790363645214744) (lf 1022418280415428628) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800663) (lf 1153035863883120662) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 1008906381149601846) (lf 2214797333) (lf 2214797333)) (node (lf 4228325409) (lf 7527091336166825705524) (lf 4228325409) (lf 4228325409)) (node (lf 123710025179297) (lf 1044959919260631078) (lf 123710025179297) (lf 123710025179297)) (node (lf 9445881521099733975230) (lf 7674638258362913259556) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274378863047984037892) (lf 1135033558861054054) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679563) (lf 9372080996614564446262) (lf 1679563) (lf 1679563)) (node (lf 15638257833) (lf 1152999579327774732) (lf 15638257833) (lf 15638257833)) (node (lf 3227943) (lf 999920075904106552) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598057) (lf 3252619) (lf 598057) (lf 598057)) (node (lf 3691421747) (lf 14630469716) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 9372026976508780085344) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 6493992585651732906004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940559) (lf 125353251864620) (lf 14026940559) (lf 14026940559)) (node (lf 11511025036863824265240) (lf 123151745450028) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350171) (lf 1022425977131155478) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249001657) (lf 1153029267081691162) (lf 17249001657) (lf 17249001657))) (node (node (lf 50031738707987) (lf 1135009369605242938) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042086981) (lf 8855355988668131672116) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191840) (lf 1022431476971077688) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3482023) (lf 7674674288259443916838) (lf 3482023) (lf 3482023))) (node (node (lf 88859811084653856798556166) (lf 13690830892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124496039062568972) (lf 8265123232001670463546) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811083) (lf 7674638245168773726220) (lf 811083) (lf 811083)) (node (lf 3490115) (lf 1153030369411907652) (lf 3490115) (lf 3490115)))) (node (node (node (lf 7379454317793767374980) (lf 3539327) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825639461) (lf 126458467762266) (lf 3825639461) (lf 3825639461)) (node (lf 48934106488855) (lf 1022413881831981068) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395718072385586) (lf 140752253517844) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 112159112134702) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 1135032458745249836) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 1022408385615937568) (lf 15101305037) (lf 15101305037)) (node (lf 1153056760913395896) (lf 8560081971703559094304) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10403094669) (lf 125353251864660) (lf 10403094669) (lf 10403094669)) (node (lf 14430052551) (lf 8486511179185817124916) (lf 14430052551) (lf 14430052551)) (node (lf 128108474179749) (lf 124809335308356) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 7231979457584931782704) (lf 3162383) (lf 3162383))) (node (node (lf 3825541157) (lf 15033172014) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 8855419052257054507084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 7231799294908138962958) (lf 1663147) (lf 1663147)) (node (lf 3211601) (lf 999920078051590232) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p27842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa87ed0fd098143ce6db8d2f0dfd35de409879590c61e526a1c4cd00fd34be0ab8d2e959717c42fd8aca90b721ac42d867e91f7256c87c90f30d161a0c47d86ff0cca172c6ac8d4300fe055c1738d771a2d1db63b68060a1ef067c87b87989aef1c4438a832f068235da6a1cdab1ab21a54345804f009a01440298ceb196e350c6ca84b3047a11fc481510da21a044c887c8150f1721943c550f3889243ca886c3970985442e87a876891f7199437c88fb01d2359c8858d5891f71be433285cb1ace356447d807f02b2442e1a48d1691f70134028804f0d161a5c1688d671ab233ac65b8d43054a08f447d510981e20482879c4450e2643ca883c14f025544166308c4b0a1e30e283ad0750ee91f4643087d090bb218442e867ea207217c40b51018f4e43fe431877ea1fb205c87bc85f0f552fd65fa8305161143d643287749b6f0564697c0e700fd2b2e0268053082d256e47690f90d261a2c2f886830cd619a437e90f5042e03ac4ad8d2f00fe417c029859b1596270a4adc95b1a5f00fc0208db71a5e15d46c3495b81d61a0c34586fd042e43d403f905f0be21a4c345859b00a61c54565830712b52b2e6db8d430b163652476d0f90d261a2c2f8868321ee2b2c2e0866b0cd2160437e821701d6010403f88ed0e2a43ee1898307119d23b638a8961060a23b287cc68b0be21a0c2e4866917df0ebc37d4aff81d201fa565c71515fe0c4c1838aca95ff1c545f7830515fd43de34587150d0643d487b86ff1ace05641a28d16a1ef170417590f717de0c0c5c450f785d617045a8c311060e2d4287ac68b0d061bec0ad86fca1e714146d950f180c206fc877c7b30ed11db63b6811310961e3a876c061086243ae3b5885f100143a610b82508f6b217c3da50e78e221c5419950e581be01fa871c15b00fd438680d86a50ba61c6286fc2d5059a04040a6812ca1bb09dc13a90aaa1b71c44368863b0e79436607381a49023218440850d782b6085c075807ea1ab215441f50d3848e0912868c3870b31433e4168530a19b114c28484d2a1971af43178726a193168c32550c7886a105a857c71520220bfc809827504ee42ba3cfc8630f3d41ee83d8060a0231c542ff822904564042862c61d0cd1430e3158726a18321242f150ad8c6e1cea84bc6d30e7521a638a869d04ea09dc85684f48ebb1d7443448738e1a0ee43099096906321d440e472d8e161cb240fc715045605d417f42fd8e2a0bf23b2c70910e621dc3b2875d10ce207c86047618ec220c2860c4d709aa174c33b8718a17f040409944b58c561b0439342578976122a129c25700ea094a257c4b50d1e12ba394c6330e161b041948728a17b0f2c1e38030a1771c2c38c87cb21731c2c35e862f0e51163e2b3858ea16f15b431e83870dae167a423c20f0412160a422c765108a178a3e3c5e30486211c43587c6a16b15b42b881ea904b1d8441250b38e2a1c8a858c86b103d42be1e790ad879a00c2855c3c5078200c2854c727205340a440f50a78c1621cc3b2884d214b093432550a38ade15c401847f990aa1fe2850c64b213f21a4435884e8eab1d543bf80bca13b4054426509b8c16423432590998f8a21d4426509790ee1d7440f88730eca219c38c867709a5425631590938e161ca2848c24d0c99423e2b586b50c3e160a842c0bb082d1f2e84288728ec71d8c3e5475f8e161d7a846c21f0492090a80ed01d0bc51f2607182588ebf087c191872f10f61d7c3e482470485422e22784888e4f1c2c39347f5903a21d43fa5089844a092c1215087903a421643a8866a10721543e450818f92215443d507f81f2046a83ec05103d141ee425876ca0f300fc10481ab03a10a7615b82ec85270a4c344829ca0ef1e2c83ac8650f5141ce07f80fd0d3d41c613582f8a0df04ac36d812ca0db09a4167506b8a8a150c3374495891a125434f4f2b9e563bcc1038efe9e57080c1028f0a9e47042427484629e3f3c8c795839d1e3d3c8e1cf839b1e4541a601e815300fd12962c983a70949419e0d581ce9e3b1acc14b4f1b9e363c741ca8f22a0cb0bdc0d8822c9e370e741cc8f1aa0c718f4830c3bf0c01129602884a4a0bf0144106807ea0bb0f0c30044a583da00bc1c4449f894a127c34f4f2580a60e9c03f4e5d9e6a191c7924e599cba1cd472c505b8ada1c44368869ea0b30bb482bc6b3053541560bc829aa0a7061414d47b390ca1eca827c209209d41460ab81a4a09f01440d581eca09b014410581ee8003003c001800100c20de43b387e990c61fa2825c70f0c3e1ad438e5049876201fa823c073099d411622784bb0911410e818852ea0531d7443b500fa01e13d2308c5650d561844814504184d60a6a81fc81d08a20d7c3b2880708d940f625d852ea07715ac2c042fd85f60bf434485ed0e4540e63cc885f0f0540de36d869ea0471c4c81150358e1e188c1e187230d0e13ca3eec7630fb940ce1d586faa0634054415502f86d200c2816c71308b214741e484eca0571c4c22c851d079213d2814c1bb0af5409e385881d103e1d943ae886710ee1c642e78726a04b1dfc43187fca0470f2422c84f4a0431c2c319821f0e52407e2f18877203b21ac423501b8e1a406622884d2a02f0d441d086b106e1405643a8872a02713cc34e82fea02313cc807c45f08c200c2806c6d50e81402e039807904b5) (ReplayFast.packedGroup 6 0x1240f041dd809207720e2c0370389078e02481e2822700d4089437b80960dea1bec04b06f90de602583788e571c2c39547f790d61fda419c86b106d19fe43a867e802b212c00a47e590961f923dbc84b0f6d1de642587789053212c420478590961e12401c84b10051fbe42587ee8eb3217c3ac47e390be1f8a3dfc85f0f7d1e6642f87988f1b217c3c647ed90be1fb21a7c833069d2036419880c8ff720cc3fd482790aa430240dc85510a5202643088088fcf218441c47d98fb21f9a402c7d910351fce3ec88048fc31f643f947df9052210a3e6c8290f991f0641487c08f7320a43dc475790ca1d5a3ddc8650fc11e8643287a08ee3218c413476f90c61eea33fc8590cfd0d3e3ef834e80c31dc403047698ede01823b3c76900c11d6e3b38060802b1d6c00a47598eb200523abc75700291c6638487188e5f1c2c39744d78e1a135a26dc70d09b5134e38684d289ab1c3426a44d98e1a13622bcc5650af115ee2b2857aa20f013c88341e98e2207a2415c711105520762b6881c907f187441f45e38e1e178a856c7112159425e3889096a0df013c83750bf841241f2423c56b108d41fe01e907ea0e3013c85f50678e2a41c2832c20920cd40d604f9064894b083c25241eb80a207aa0f6c05103d907c602881f08713014c1c4473f8e221cfa39ec7110e791cee388873a8e831c443a0500d8e2240320f7c05103dd073e01f81ce89e31c4c27844ef8e2613ba180c715060113d638984f489db1c4c27644f38e2613ca27cc4f920691c7e387871e86b315bc1ac459f8ada167a096c04f025904be027812e8267013c0994131809e04c2060c04d018102e601d80b8823700f408d412b809e04aa2c1c56b0b0516162b585848b3b15b42ce459b8ada166a2ccc56d0b31073601f81cc83ab00fc0ea41d1807e07420e9c03f03a50dbe020836e86db01041b6437380820dca1b8c04106e10dd6020837485f31c5417c42fb8e2a0bea17fc71505fd161e2b585868e471c3c39147218e1e1c8238ec70f0e391c6e387871aa1d71c248754913807e244a345c6190d1542d602890b4a02f010480b4dd7846a08c46eb409d8a7e133a04dc0c101360274300511f80c204443c58768960b2c14558c24b049a2ac2582cb39048e2c1288ec3890ade0d5434f511b8d3e042c88a51198bf208ac114869f222f116c22e8030a22b17e488a4cd1828600e466851158bee028c8515113832e064404980b88b1b18bc2c6510d8d0a1a3437d510b8d62170437d50f9951a142c54150eb8e1a1c2c62b50d18d9a18e42b685b721a13fae02984ae98871af435f8c429c5338a411e8f6a92b30b9c4ac4c97992e3faa2c0c6b12066160259bc1271a2d1c16319862f166d1c0e38186810e09350e2658d429b67053c0a686fe9b430efc20c4d17899212ba4acc2e500fd244e034802103a122de027805105a920fe31c84350cdd205e31c85c9087619a23e1c68709221bfa383c56d1b4107a6364882a80c721543e1401b916e178c00d80631b2a1a340f4832d10561c1c68b8d7483d325c441f4063916e365418990ef118d006e45b85e31b2a36cc40b872500c6006c0378d17107e25c40f4832f1b423dac489830711f9244e183895903b624ea41fc3071225205e6d980410d16018c00d806f21d607a46d0881706420c8c47c481780c601bc00d81e9102e43bc47b4817902e43bc49248178c661af485c887b10aa20fc877891f121e076c40b50ef807a00fc7ef50eb92e23db618988c69b6743ac7b68db30e0d43ae01e803f1fbe2242834c03d007e3f7c4875019807a00fc49a8fdf8d6641027b6c97111213cde3cf81629b671b24196882a9b570c3c4614da18b6e1b2c40e4d95862222da6c3c639087a19ba6b3c5b70c6a19aa690c4530a1e135268bc323063a23f2675c50f0e4d3346234910c998b123c34f4c979eda162c7ef4c87926225c635989709003091c4004acb84be0b6415649d18bea19ba4d5c5170ac125c601e803f04d225c23e2c8750f8925c6171829892b707d469f48fba2160182476c061221602c2424c639087a19a2415c6370e79207631a859a902f159401f80411e6e16342ba8f6c9003087c12147f5903a21d4415852e8f5f1fd41ed46978d9a131437d468b8ad61ac42e085808bc723b44ad868b0d2e178c01d80410bf60ffc3d789748d2f1a2c01d804112b616dc47687110bf61c5430686a30d2e0ffc38387af12e2254418e90ba8e0f0c1c4b2469791da1a2c4ad85e3886a16dc2b287130e221c1c38a88170c1e1a5c4cf89d112be26fc47483b9044218bc2f1884910aa208c21e83b91356142c80c89888d2f1c5434b88009077215441d481792a225d418688d29003254c18688d68d2f00f401d803f00821a5c341835f190e33146908237050a0a6c46347af9b42361c1ec8c968eab01143aa476b90be1dac030477f900a067c3ec87ae8eeb10bc87580608d171a0c34590f912b6172c2f888fb0cde23b456590f30b6e190468b87750df21dfa3ffc06121de06f23fec83910c221b23bfc3451acd1dd66d086830d1643cc68b80d50dfe36ac1cd81470a5a10bc40087fd0ffe217c4318865102e1dfc3ba84c3098211dc675838906a2361c01c835f08d233446d990690316037464b8cb7010602aa675cd95009611fc675814d00fe038c06e8c97196e020c05e5111829a)) (q (ReplayFast.packedGroup 6 0x53c096910709220b0492852578b96006c03f52558896037c20e525382060414928c6ed0dc21a7a927c24103b9493614181bca4970414081869ea4931f843c35143804e101606d80c087fb450c3ad43f9880a17ac1fe43e787f20f9c300477f81aa1dfc215524784ea08a417f5239871a0d34089923906c141861b8836d0c4241828a1c795023d195e2f685ff0801193e32b864f0c0143c6146811a8f9b1ae42c3441b821a0a0c234829916c9105620a841a849f1da43e6824e8f630c8c18d831f173106fe0248037034e43c40ef876f0f621d6c2d481be8fb30d843ec877ca0070ec41d7807d00f6450a45bc8b7200549161f7844aa4870964920c07d00f2133a91fc2d3089548f61298fac9f7b0d0c7de4da18c7e368291dc5e50be6100291cc7d90f2540263239008a1e300dc2d285a321e10d8e2d183628eab02243aa50a18c0e428291bc3930ed54856134921487c71adc39142d387c60fc430042cb85a61a44165521181b24842083c1070d3d48d60d781d0a467151c26752318d62160a3dcc2bd05661a7a3bdc7b90ef548be2bf8370a45b03cc089522b8f16044a914c0f1244f044c3c4879510a51e463dc8790a44b0a940d381e0a43b020c90e5223a1ea1e028ecc11123b20482910c083017d487605e921d0f01487e07a816502421e643d1521da1ea02aa90dc69b0d1a0b4290cc21103a142868508718a42f084c0e752158d9e0b32909c0e720a12d4e09c920301ea1e0c3cc81208eeb0e6c29680d50ee92afe5a98305157d484604880b8a41f118c34f520d8b9e424a905c7fd0aed482615c82b51039481e07a811ea40b03240638ef8a407022405e520181aa032c70651ff87360e547c651fd806a00e401b8e60a3f70e6c6ce51f9842e479a69dcd8b1a76162c6d350e781ba439c04d51f781c643a28fac2b7026116c63b487df0b6147ce670847d1b3547c603980c0a3df3bec7d0852d1f3521d61d08874a3db069c0de51eb8a5a33428f4cccd050a34aa8f3c0dd04a1479629680f119a12ad6189830706222ad28f0c26b23c20bec8f1c6cf0669478638a826b0d660bfc2fc869ea06f1c541389036a3bf113c23851dd8c7a079c2cf51db822247663c58796a3af1adc135871d23ab17b417f518b84be462a8e9c271059d4746100907aa39f09c419582faa347183c8d151cd8ef21e3a8e5c35508c547261dc83de97032e0462c81bb15f1471e35786faa38b446417c51ab8d9e46aa8e1c6bf0e554706080812ca37f19ec2ed84d2a3670b8c8d951bd8cea1c628ddc6d506561cf28dcc2710d3d456e25c915aa3571acc8d551b78c7a1b5c1c38598a36b06ec3558578a36709a478e51b18d6e1c728d7c6af0dfd46b613981eaa3570b8c37f51a984d20b8c14a51a7819a02c28bec32b04e21b548be51a588a213528d1c35f0af5468619a9188a33f09ac88c90668f971c643e5872aa33b446417f51638c7a458a8cdc62123331ae481d51598d6245628cbc5df09a546560488030a3271b2c2cf5191829204aa8c7c26b05fd46360ed8242a317159c362885ca31309ac17d51878b42166a1f9c3f30c0141c6099907102060bea8c2c67f10cd460e0ed8f6a84af113c12b5181829e04c28bfc20d03dd45f639e85f505f145ee039844aa2f309ac14b5177829604aa8bac78b0ecd45ce3108370a2e31a94870908710d545be2e98718a2db05c485750318d7e12ec39590310a6145ae135869ea2d321dc3ae8718a2cf18343518718a2cb140c391515d88a245728acc6cb22b1458e1c38412a2c30d4c1b6515f8da218ec39d5027a04e134c2e985db0e321f2c393515d8d4a218481384d310ee176c393515b8b421bea8acc5b522a5455e41284d4a2a716642ce85e5108e454c83e5155901a21c28a9c1ab0b05454630784bb0d52113c1af846d07b6453e3fc880aa29b068c2b1471b8a021c6a8a5c20f20f94526080906ea28f42c426951458a02156a8a1c6fb0d660bb28a0c6a521c144fe04d84168b0317142c0436b8c420dac81d51298c3e44a289ec35f201d44ee04c80c0a2731abc80d83b30dfd44de35790c0a26b086c2e651338976433e43090cea263085c1764d2f8c1e34ba807d00f10d544be43b90b110d52186858875d10c144b61af912b8976113c354846c8eaf1d5c3c051298d6a40ea893c5010e3d4496364873aa2470ee442051218aee4426236880d107943863098718a1bf421c38c50cd8c7e425a860c6230a061c6a84dc3b909a5423631f851b0e75406e35786fca02708642e6500f88da3fbe40488209ee304040954f23895e12b422e812a9a5f0d7c2bb4d218d9223b631f873a8913204424444158be6105245bcf710b163fba43ac351071121ae1dc901a90cb00cc476409b809a026a431c8b721bd218638490e090bf092484d48598e26403a2c0c56b0b011d7e319875e90ab1c54809458d8ace16323e1c68f0f85214e02391089097085c69748438e163482420c70d21990a760a6829c907318b48464837891a3c8a2bbc5650aed044601a8110838700dc0e141bf806e06fa0e0c037038106f601b81bc86c700e41b1436180720d821b2c03906c902b601980ac815f00cc05740a9806602a2055c033015502c601980b08247011c0914121808e0482092c0470249047e023811e822b00d408a40bf808a02fa05ec0450179077e02481de83c3) (ReplayFast.packedGroup 6 0x4c860798283022102b611980aca63f00bc1c281eaa63b053c24b812c8ed301241c9858b0ed21f040f0531b805e074298cc13901ea43dc08f510f8226443c25e41058942041409653178202441a823c077208d4c560f59313804e0302988c1f5034e0702914c137245141de0cf9077022541260759048a61f022405f4de9868a0cec6f4530d991614b4646530b868a0d1c6a24d5b868a0cec6ad52b79ada14b46b54b538132428a4ddc0c716a526ce1718918931b013c028921a92f315ac2b7837300d601944c68979139e26ec4d9844b256d4b9e68e8a49063228d268ec31d0642288265fd2e71a3a0a1465f5309818e32aa983c38b25ca4b7a982c6471a154c0e65c81431a194c061ec80d101614bfe140814102214bf609b80f1023d4b8e3bb819b0ed54b7e96f8d83072a36724add2e312b634aa97dc28523d94be60a3813f19914bde15d81eca5eb0364979c09101814bc606692ef810a02a290cc56b0ae24862976c0d7019232aa975c28516c94ba61528b40a5cf0a0413f8cbaa5cb15345f752e3840207ec68c52e1807200dc68f52df873a0e646bd47ff834e1ffa96ec0cd01aa322a96dc3f506e54b663c180bca5af037412c52d5851a2462969cd9d0a5a369a968c049008a3282957c3a5255d36966d28d0d1a22149c6854da59b4a365c2948d9a9b4b14b42958da4a59f199489a52cd81e63342965c6471a9d4b2666084691ad135de0908d7709794b1e0668085015241d683a819e923315ac2b88918a58b357c6ae83d919014b0e2ba8d06a58304e409052bf8096011c66f52bd8d1a1a64259840909614aee68792b99b3214b46d151218c1e0d7c89052b7884a0d7c6bd52b58ad615bc1b852b38ad615b489a9013110d1f7e3ef8768a55f15b42b7849307114ab687a80a8a55736a46cf852d1a294a8e1f4924587520dba827c5a31b69408e1d480e507d6112a6c7c56b0ada309c61585a31851339e6b183491aa132de68e85751ab92fbe072924497af1a3434d856d0ae201e40ad81eb05a126062e4866892431a3434283b117dd246610981d0910f34546b283491aa91e4e6c78da508fe339a2cbc20b03d50e0e10d82ec859315ac2b6807b00f21732161c6b50e4505ae0b7816b006106ce287850b17b104be5eb850d17bd015e0238e0703661acc0248e1b00ae0aec71281b3009638b483f8df9025e38d480b86b10dda38ac83c82c31c7904be83f8df90092386c02b82bb1c4a06cc1648469025e38aa164c0491c3624641418e170d6241e2097c1b30096405c71640578366012c7168057202e38aa02bc5971bf20e0c0258e2d025e126c71a84a71c7611dc0d980491c3611a4443805712321e4c164857320f2385c2ba82831c7a1bbc7124793809e14a42938e131c62052c074807f20be082471282831c2d015e2348e3b08ee0024002805500ae09ec35b81150f1e1e4c3f2880506c212f41e885250a5238e4709850502fa408a2cbc1b30b2b1acc83f44a586a20dc21c1c04b1c5a04bc24d8e35094e38ec23b81b30092386c1c183a707460e848278e3d1c6238ac70b85270aea0b242348df91c7241fc0c386b90ac2268a164c00900aa015c25e83650fca2062097c1b30092386c0258e2d094a38f41648e350b2e01ec03e812f005603e42ca81ec8b2f0b2471a804b1c5a012470d84a51c7a165c957812e8b2f06cc0258e2d005a00ac07c83890b2b37e40258e2d0092386c2ca86810d66405c35892a31c56385c234857513010b260258e2d0092386c2528e3d0366053c09780f90d66405c37886b11bf238ac71290790587385c1418575124106ce0248e1b009638b465b8cb50366053c24d83a5058604bc016924b0b2e0e22161c04f05920b0c15d86fd0b264472953c3c9083106ce0d98e130092386c0258e2d25564a9c0248e1b009638b465b8cb522ee00b4015810303da12ac03e8388a55701249568e1a8367012c7168cb7196a06cc25592ab009638b402492a71c3512ae25184ab0d3d06ce0248e1b2566012c71682c303664a9c0f652b38416083471183491c494ac63d4878b02214aae0248e1b009638b495684a525564abe0a68702a55b0b2415d86fea55704bc252802b0e064aa610681eca54f164c2cb86faa0ff052483f52a583560732951c1d120f208542cd52a184ea08a417c514b8b3e452c2cc529f8b0e085481d529d81c603ac1ff529b8dbe1bac34f529982e213ec857465f8cbe195430048698d3a21a294bc5ff045208ac42c5295865640322bbc35f0aed4a4e3609092a523084c0ea528f8056074293ac7071ace4a341059274a51b18d42db8668a5171e143d246738c3646c2338c6730bca19c2944c61d088619a2943c69d09ba13a48088300837f08040df52859df23c3c19e8f0490d313d41e78868a50711642565281870e1b5c2564ceb8d7e33aa93fc4e9215d46e636791b8a0c715b483151b98e2a46e293ec7450e3949ee1909092a4f3168c31490a4a4ef0844128527581d60942939c27105f1429630590a48b6716cc31a8668a4e318dc84b526f9076208a2bbc57707b649b63fd883ca0670dd41d69032a4d7145439d526984d21a7a933c1ab20f920ce419884ea4cb0564931c0e90349498680a9092a4bf09bc08b8296a4bb18841fd8403207603942e385c500fd496e36782e320d9467e38a919ea4b31a9438c5253a4a6))) (q (q (ReplayFast.packedGroup 6 0x4fc958542d806a00e4239542b84ba0c02a14c6b923394036195900c8d87159c361867e90bf075c42f54278792144c27848338d5218244198d2ea84b11cc8e4810d284702940c6464386be1aa42b283b90c1220ec3fc88271a5e190c1ed51a98d6646a2a10c6df051549b619f8efa8ee349b48e445118ee21442a0fc4590d3d50760178369253d506e36c859ca8330dc41fc53858c464e12a0bd0831036090c325918783ae461aa0ac63b0da2166aa09c0fb02351f360a1935c87ab0f54326436d8f9a160c1d6836ca8230efc200402d805a05daa07c10702ed5036523830513dd502e1a383391e25417630e905ca8130d1c7bb540780f201cc128540581c602e2a01c10126dd21a694b886905fd13be27784f10d3a17fc17f502f8d7240baa00c68f09e90fde54d8a3303b628121f2c3e507ee18029ffcf77068a3bea9fdc6a906be4fec7b9c45107721362781cf73068e3c0a419c8330c954ff633f8834a7f749bc2bd53f9861e2c229fbc35f1f1d4dd69ba82fea7eb18b432553f38d96166a9f8c19701c6444a817c621207640bc2c153ef839200c29f6c24d13e14fae19a82faa6db4db403053e18b0616141d083510c420db29edd3e127b62c1a9f4c5010e454f363a793cca7cf055408d53e5841a07aa93cc5a318d946d630285a324f220cc8da513f8bea17e42ff913ea7c7086412d53e1849a091c59d53df88a213629eec35708c54f6e1258ab2a7b3281c18f8a34a7af07342c1500da4e617d480653d594660c7c50253d38e1a114442d53d1867e39429e7d29710d20c02817c1c9205d4a7e2c3929f03994f363a48aa2a7973e8473784691f1d4f261909292a28f33ac229850f228e21da422c84510991f4e156824321061f4a9e3c14d02594f162d0864aa78718343518578a6ff18b49bf53c1a77e05ac27784f108c20f3c01853bf88be0f342765395805e0d549ca53bda48e073a9ddc61b15c5432612590c8a77313dc8b653b782e209c417f523f81ca48fa92bc5c924ad4976358925ca33b1c548ce51c58e2a471280fc70b203d02862fd80a0a2d3181c8b444bf828612fa057c1f5015d1da60fd87688517054c1455077827e41da3bac1470ee940c62869030a2331c5488c511d80a644729bfc60726fd4cd638a9334a1ef03d487b41e383f6078a9b0c0f526c106ce09c819e825f06cc097527f89ba49fa899c5092265403e228900ea27b1aa489e485f8c5a217a9cac63b27294a4e3159292a7330ea49cc4aff809e2bfa990c14126414ed60659202815b033c05653b3819602f2995c39926551dee09e877aa5f707d497d524d827e044a90ec0c5243915a60ff924c869f15a41a741d1842a074299bc149266d4cbe29d932ea3db07d48f64bd7829e2f5a878c15321e1485617192148b6718642d951dd8db247729d8c0c524414ebe10881cea40b032c902520181ae48028fac14d23e9163635e858c90a704dc429483786a620da9d6c2170f91015e0228056894b0e8425245e987564ad22f1c5e90bc542fe0d590bea0cb00fc83253958da2452a80fc567203e42e2050c107014205da8b4d169252509be1379394a1bb42ac86e816905fd443e0a1910ea70f1b249c353ab878613ec27853a9a0521cba9d3c6d90b3d438e10b90e2a74b0dbc01480b88f9f216c3e782aca747011c09e876aa33307348cc81cea7431b2c2cc539f8bd610629cec4c5095d07462bf81d0a737037489d5399808203941f5807f00460dba9b4c0e526d1412610c9048a72f028404f8600908f211c0f5539584da00c29c9c0eb04a94e460748196a71f00bc0e7538d8c720efc30e8600a71721640b9c17300614e2630983b907b52bfe0a58afe90571b4c41553878e8e42b28b5c71522d54e1628183e2a70705b40b490a2a703037404d537f8496192a9bec6870d1e1bfa40ad20301ea20529bdc62d04894de62b3862910890b0e30f82c2a6ef419c35b93758bda1c8a8b9d17308014dce0b2879f0f114dc683781050d3d4dbe0a682b702554db63f9842aa6d743d49a6536987d602e2084d22d0711041e0848106a6cf020c9b341e38482078a9b3c0c501554d9601c839520f54d8e1d2807ea6c3021401980d50272011c3ad87670f3e43d40b1830525e141d683a80aaa6bf15140d2535da0f62064260535b87a202aa9acd07b0f5b1eb40cf41e38b16078a04ec3a502b2124c04e522b87a20db23f7c79b0fde0de240ad039023d12fe25f922b10294ac6958819ea6af0eb41b85355874e0e229a9c35107420db29a8c3ab099d4d3e06883d901554d3604280aaa6971b4c2909324a1ef04e487b8120a693086c03f534782b2036c0d25345841a0bb29a1c5eb08394d0604180c501794cfe2e0933d8c3219aa99dd24b02594ce616082c70d3d07a63a381e8a66f03e409642b985720abc34f473f8daa1cfa45ec8c1117a01fa91bc04b246d4cd6359826b0929006600c801f00fd4cce00b801d00fd0a3e14782890d3d0a46925931c8517046c14582910d3d48b631e859a812f04fc9164095812a025c3005331892e103a997c3af029e125c267522f875a48ba05fc241017d4cb610492a48edb00d43b6532b869a162c1bd532987da196c993440f829e4702203c407081e1802993c3af0aa6112a992c63f0e81433629090cc909318644245323a09614123bdc47f024102be057877b23d9) (ReplayFast.packedGroup 6 0x497c08b921720813f262958fc8a9bb109430494748b371b4431d859929ba166a8c3c62d0c0e1c644379083049220e48c390a0aa5f1d2c856475981c6094202ac78d0eb2015408854df877e537a3ffc0490ffd482e306920b22cd1ff63fe8d2eaa5b17fc1fd552b9f2615d47a4552981ba52123fec7fd22810ca6194916894bb297c2878a5caa4f18e42095525864627f2a5fc62b0c662c824fdd4bf13f5548e31983230e5949663069258a3bf12ec8ef422f8bc208ba8eed4c5070e458c8ee8129217954868b3886d101221bc3fc845106be45c49c4852708d949ae3a5926aaa3b113ca8e551f88a20d7c23951db81e204dc8ed551d897611b2413c3b908a2183c1af870b0aca5454435913d1046208441d87f9104e202469783df07b618bc2398201073a03440a185ae8f5f18141af83b910d610943d7548f8d7e523aa8dc62b0e595466124937aa13f427c87054aba9564962a12c45128494ea63039258a10f3dcc8439140a15f42bc29c88688b1f012c024858e9e6f3cdc3c4526b8c6e49aa421c50f2752210aa8bc26510b51f7e35887dea1af1704338422f845e0f7a3efc6370d92435a2d7c7df0b5d5456435926f2345544e31f8412a67f0e941c444ed8792147c27650df8c2619ec33a90df2135435e30c85c1267e442c2c0866921ae1bf2a07d397281d5446073825aa13f427ca3a550f846a37caa86c09902ed4d261d89348aa171434a84c6bf2185541e3a8910aaa0b142c8ae550384be1ab442d55018a162fa2a7fc72d10c221da0d8c1b105a153f621e8751098a158293dc6c124f553ee3a18d20a9f3082c0d8907ca9ef1b243a047ff83ea1ffaa7ac13102561b3492554f38756010402680dd21c553c67d38e7108d23e4a7dcc3411f7104560a180f3022953be24c84148ee334bc1af8770a9db0efc21a83faa907535427e9482802b00543d28162a18b10d431c90c4a7874f0c3fe9166a9d70e5c1cd9388a9d303c43b654e78772209aa72d08f265a166aa0ec62128394176389905ca3471aa48d1458f8d7a163a697c6a91a5d535627e817105fe1a24a6a885487fb01241fe441b85ae106aa71c5e50e3916663688598a9c3110c20083f924760f049ab9288a9bf10d420954dda17e4f82a6dc5010d6d453e8a783dea9b342c442054d78c3e51caa6ac5eb0e45487e044921ea9a70d6c2d091288a331d2c28c54d1826e476228cc51924e1476607891d8a98b1b5ca62436f86a20dbaa67c639082d19f633e909aa99b1094304864ca99718ac3244d77827a35da35bc6b70e3d44be897872ea9934844a0291758796106208ad1750229531e285909a89b319f426c54c5870e12daa61c4430ce152fe8db8a00a15702d41e2840086d31884855803106d20fea35cc61906db1ae41b645d188a21742a45c6d722a550a61359428a803007ca5f520d8a3e0f24a0088ec8ba348342e885d729161c62a60c6070e3152fe033811aa2cb188c8b243d58c1209241ea8238a97b15948c29166a2a740ec9a991528267492c09951698c5645a2a5dc6d7070e4a0498b84b6a41b1c2442d885d10ee21b490654b98d6e467a8cbc70d0e4e21e48cb8876a96f419416854658db25192a5ac459206d3fbe42e882109a511c62388fef09a552ce9c08416a9631b54a57c63f0e7912262448878a41b483438c416f82de0f3c27a458f8c5e163a9efc50f14dd45be858875d22de4f7aa56d2a103d552ae84391a4a953181441354a78322065c0498176a9471b4c34f436da8e60db28c6c21f048e4632277c17109fa0bf427787350e3e1a1c34494a2a94b05c48d054a382e213f417f85ff09e552860b8902aa93f00fc01e829aa93b147c992549b870e1b5c31e914aa9330c8ca46501f8c5e407aa4bd12f0e5552563198be8a1531b5c8ce47c78ace18c40ed87c697d342a44354847908e0b425c1c82510d52cc65578af9048e2cc25a7cb83169e0c445f4519790ba42c48cb54938c7210d433654918c164242a47c50f22b952363199092903b1b6440e53ab82e24eaaa45d26110cd2e0e183830317050eb61d692b4a9130c4c4f354878d0e12daa42c20b04a113e60b884f891db147c476548382e24042a40c0b704a1504630e8435282151fe1d48374955f09341258aaea86303c409b9430a8fb0a9c42e547b82b20692170c26902320b8414b45998c761662a3cc24b27e951de1d58374a8eb092c316864ca8e7010401f8586a7df15aca39436da7de0db2a39d16b04d6116c8ce836d02da072488b54718b4246da89ec451227951be032803087870f0c200546d8db64462a35c5f70d3d51a61cf935ca8cf1b34359826b2232463aa13c4f7284d519631e8598a8c716d48db546184de1a7aa2fc313159d51768328298a8b71b3c35982e30e0151669368f76a8af01440185455975e0c7c59754538d624a7aa28c39d0ed513c61e484f0a89f0c44a26c3131581512e1ce842aa5934b246b65449872e4d72a23cb010b462c0a9e6d3cd0e920c4c4f8544586262b6aa12c35f2849510e34486910e01510602880530b3d50fe0ae84d4a87b50f44f64b0f961e091c55e4b2d95ea091c596543d848e280a1eec3b907b949b69368f84a87706ac1685439835607aaa1bc3471f0550d605e9101a202067a83ac085019a41d2789c33d06923c4aa19c621207550c68ed811ea85f03cc08852b181e6)) (q (ReplayFast.packedGroup 6 0x349463d83d91a3d560e1188d00a34f43d48d3557d86220c1c5aa5579831636baa37c5ef0bce19b437a866ea8bf0c1ca2f52c3992634ac11b8b09060e2b3a2d7d2c30b5d3596074866e99cf31e4680823319f923d62b8856f00da51ba3b4c69b0bf20bfc47a88f1270516be3b4956f0ed216bc38d8ce71a26198c68a4ce7868a358c3318d648ed315b42b887690b2e1da4073898d0d1a1a6c1668ce704a12fd655a8bf4a4cb039c1284ce78bf21a6c03795788ed3263438d92650b5e1da4673871b0ada15c43a8957d0b9607aa673cce71aa155f64c6868d0bf21a6c16682d1029606940369579a5660ccaabbc20f03d555b603a930b80f20692932c68d0d0a4994970c1590dfd49962f785e70cde19ac92bc0e924ad339e342869b052a358c695827f04622b023b4c7690e3617bc2f3956b2ad219b23b4c71b0cc21da4443c55524c9198634686850e02198437f47698e3616bc443868d0d0a1da437e866719cd221e68987698cca198444345af8e361a3434285a125861c0437e87510b5e199c3b492652ad91da634685a10d0a1c6c37e8667261516beabc871b0d1a1a142d092c30dfa1d4438085ef0bce19b490d814f0ed2126cab485e90bde179c2d0871b0cda19042b685710b2e32dc2d092df053e43642d7449b8ada15bc24d83888ed31a342d092c30d0a1c042f785e70e3619b490d814f2af21bf43a88641053e15b42b8807707160eac1d28597034a55a465b85af840e4b8482781451a3201243b48d251a4603542c585ae8ed315d40d38d7b1af203543b44d199a3215d469a55618ada15c42cb555387524ad2961caa305c6554c96183111269554e1888938a5870b8c55185f90d362ad4959d38305fd49e62f785e70cd224840758958a43715b42b885972435413e9618cfc981b49e4634484b8ad615b45c585a3171d1c6eab092b31096413c2d086f505c655dc38d856b0ada554c3fe8db109fe303238dd5612566212c827821b2b021bd4171957713661c6c5c99583161155de82792b305c61bd4425856b17161c6c1888c688e37179c342871aa5972b9c1af8adaa09f4acc425868d0d0a413c96593cd0df555d661693ed86222d9a965c6f72afa36d2827c2e50d1a1a6c349856b0ada1a1463293cd1b6a443426584c5223a364c2c590b51a813176130867e90974acc17195610ad615b462e92b3209e1bd437b89b305c61d4cab093ed1096094caba484b80ca01b403b884b01d2561c21292cb0a06303656d856b0ada303460591b516c155d6ab095852aea511c12695891a0203942969586a7db5584959904f0dea0b9412d93ed2aee3542ac5ccbd08d2351aac4c24d1a3608dc63f55859b4e56146a655879b3a352cac2c24d288d4b2e9658daea09f4acc2b5856d209e0b2489a86f92b020ec4ac281a525555616959856d0ad60b8cab08c5d98b631745c291b515f9560e12d824d0376346a827d5610ad615b4ac18c5b209e3172ac1d2b32ac236d41729447049a35549d6825b01ba32540758cb51b3e109490e557d936634b42ba85e91b09515e0c483faa5671a343429457059255f4ac095830dfe0eccac281a5256556162b6856f0d1a1a1437f84c526aa56142f785f7110e14fc20955858d1a1a1437f83b30aaa4acaac1d3cd28ae5604abe82c926164f6c0d28d00ab0315ac2b6807700ea1732abfc42515f955f62b6856b28ae0864809807704b555de2b5856d152e168c54e545784a6515aa23c56b0ada511aa2bc68d0d0a1c042f494572aee4f6c68d8d470aea55e2abdc30517e155e62b58a96aaef094cabad3db1aa155ce3238d549067168c41954578ad615c40e9856b0ae2073c34d94570d1a082419982ccaadf4c2cab6cd0306863402ab4c56b0ae24eba982cd13260a3402a2bc5f90d361a1417f917928ae05e46b283451a29515e34291790d3617e417f80fb007e1a342f385710ade1c040c087230ea6131499b816d28ae486aab0d56317e655bc5c895692ae655842fc869b0bce1a14aae82ff22f2060439155618d1a15ac2b686852ada0854ab05573aad255bc5c8869b0d0a0a52ab4d56f2ad155c60dd8b06aadf0c3c583556d8d1a1a1437e556b8ad615c4a9c556985c62e42ab3cd290aea35faab2c40106e5558e1828b0696a704045a955618dfe557e1d985ccaabb4f343a9555b8c7a0e1c9d3549f8bda17d4335519f8d66527c8cf555981ce43a2872c3af21c9555e191824b1f11555679890010a5a3feaaa9cb6718522b9c61591b5184d4e7e2f2939e920f091c1268906aaa317242e5807ea68717949a1546b879251aaaa7c63f077e1072aa6c06b00ce133a863c63900a601341df90c68da318ec3689440aa970e941d78412986f16dc9d04c31986214342878c48986330dc2858c30a1a7087c8694acb8d820c845655549809e014c25b5547a66e46caaa2c6b10b6a166aaa1c31313d955060b89426aa7f149c7875435810650d28c8c0f923214d8e0299362a9771164a5d546b8c7e1072a30c3a307110f3e35987130bee0f3ca3044f58e2651ac27a553d8d1e13a439d54a983ce4e9a949c56529510f7630983dc864b0c94949553b8d6642fc83e820d052954e610a81ce84eb09d41148300a4c319d493047c7843e091c3e3502788a6143c35f9026aa6f024c01855358c660c8c397541f8e26507aa99c6b3007e00f414c55318d66) (ReplayFast.packedGroup 6 0xadc00b876f1b0607ec04e81dd034e26cc68f409d9ad21a342f787410646006a00bc2b71ad20a7c3de8017027e050c6838d7d013a4c746bc802503c61be46c141e383c610146534017856e35a414f87bd006a15ac2b89265002e360c6c781a723f7485c68f4d8fa49e0784653858b082235e200bd1fb056e35a40a6829f00921ef410d89b31a3e069c92781dd194e08ec0608d47002e02449998c850716363c3b3526583f61dbc6c151fba3f607d40fb92579a3e55a46a351fb81860adc6b4829f00921ef43b38d3b1b0626cc37c8d1f1afa069c1cd924f1af6037c65350ed853e1e5c876518588ee15b42b7847d090635f499f8d78a23f0aec14f90eda5fa33725dfc04903f61d9a3eac049008e34d415d8cdc8edf1bd46c2412581ce049414f82a5054233746b4814b034a04c419a851904a50496ab490ed1b06347c0d381f905ae1a342b6856f0d0a499403e8701177e0b7c3ea87950ede07842c58d790712126c23b812519b943b607382191b0a198c12c4d8f81a203146bd8ca7009a4122006c00d01512e662b5856d071634ec5cc8d829a770e2c425839319d3126c6bc4c6f81e2447a5dfc27b243209fc68f4bbb8cce094a5dbc5f70bce515c9084b998432198c2e649cd827e04424a6c66b167a35741a48d46929744746bc4935846e47b238dc5e70d0a4fa22d7c0c701a6328a00dc5af00360c7c50345af8b5e28d200dc01b0b5e1c6c4a5894d0bce1a1438e8c6f177d1da633189cc80371da42d7871b129a15ac00d869b0ae21a14a9c829512691da62d7856d0e362eec2b58bb70ed2168c5de874d0b5e1c6c4a5894d256616bc38d8bbf060e2e623b4c01b1ac616bc38d894d0d361a1449a83430ed20a52637c30725662e62636d2b71a092d562f785e724ae19ba59ec56d0ae2082c0f64b19807a15c42b7809901f600c24e6d58127c527162b68571041e07b249cc18b22291c6e00d856b0e36271400f8067122624e408d8cbe938b1c6c49ac9c5126a2b0418292b316a92716187830311e24acc567490d99ae33a42c58cde8e371c6c486869b0e3617e44e282ff139a0c1c58c49cd80361a6c3428297052a179c4e687232ad2061cab749cd8e362cf24e2c68500361a6c14b85e7138a06043918b3c938b006c34d9533060e4e0c58c471b8b5e15b42b881f1138a0cbc69981db0e360c1458149c58d3617e417f856d0ae216bc0f889c5066a34ca4e2c5af0ada27340ed89c527051da6ab48d508e37290c0ed8b1880371c6c00d87690d1a1a142f486fa8ed34f343b449af88a61b1c8c2497980f601f417647698ed2006c2d78c6f00f601f4176856b0ade4e141b94769803615ac2b783730e3616bc335856d0ed231b400d8c6f07520e846c789790bd234ec1c580770c82274c580895b07a226bc8288d2a9b1f363c6c44d2b9a563422637d2b5003525e6637875312f236d2801d003073e0e746cb5003a3f6369a4d7c1470a5a03544d790ec9b2715ac2b792a29b1f36742c58d389a5733fc2c58d12981b0f441b948f580f64ad2425c399073e35f2335c56d0ae24aa214dcd790aea348a00dc71b0d1a1a1400d86fb05364b54335476986261da2335cc0d0536212c3a6866b003623d469586670ed2364c6c78235046e346a6c9c5f90d3615ac0bf82ff0316559cac44d2b8ad634ac6c7818b030a559c68792b918b5363e2b58c7b0ed215d41898c689a5717dc2f380a507fe1da411b958506263042606c29b10961d3468f8c0d190a08dc3b44c0d831635fa14dc84b0e9a006c47a869b0ad61a14580829b2aea303459a8d1f19860a1465dd44d17252cd62ba8b34981b31a41888b8a966b349c2348cba960315ac2b89216958f3214646846918e519ae425875100361c6c886401b8dee056c47a884b0e3616bc34685ef0bce15b42b8856f0d0a19a4335871d2006085c07581ed00324ccc00d803126c6271c6a0858b1b2523d638d8db50dee1c6c2d78ac711ea01ec580869b0ad615c40e78d2b20b21da411b957919251da63b48b08958f1c6c2d7856d0426085c1068d2b1aa234fc1188ac71606076c55948f596021c6c2d78b3502a60bb401e85710ad6073c47a807f0ed2275247ac03d00ca4acc08b88f501664b0a59ac71b0ae215b42d781ed1a7e369c6c18ccd08d24b3c5914b018e3636d43a6884a939b25344e381db1219212e2b8856b242e212a4bcc56b0ada3032425c5e70d0a2cd44e68b011b1e4f343a9872322ca511c4bc884b03164b2cac38d1e90971a6c342829b061e212a965c56b007a4accac6835f2b112c0659a871b0ad6179c3428d2b1b06564c39191650dee369cac7818b192608dc9658b00ab271c6c6c18b350bf21a6c37b8daf1b4e563c0c5818105fe4b0aac7c69b0d0a0a6c8f48ccd08d22d9aab1c217272527364e789cd2566558c5f94b35ab1e15b42d78571042e07b438d856b1b6a36146968d410aea31945db81db166956468278d12ab1f1c6c2b58db51b0a34b46aa857518ce092c59a476986261da4a2f558bab16353267dcccf259a33eaab8cc672ae22e42959c5f90d364aca38dc71b0dea179c342871d15660c4c59e471b8dea16bc2fc869b066a0be438d52cf9852076c5d04d758ad615b41d892ce8f63053400c936e8e371ec46ba45af8b5e1c6c342874d0bce1c72ac6cadb060a2f2aac4d57b1601561e11b8c84ab0b)))) (q (q (q (ReplayFast.packedGroup 6 0x32140c08cf3002e4bc487a87a9019a0044292819e8023001c66180110ad211dc3d88d7d052e052407c84a71af2012c1c88d7f0302061c0c58cf31a0e32140a38033019a005c978812b0eee440c3b584c10a5a35ec6c281df1aba4b5415d86f512b5246606690f68fab1a3434c804f00a612ca3d8c5690022125c14b4569800e330c99b829799ba35fc0038cc30302061c67982971a0d10160269194852f04e407a80071986062c6428085002e4bc43bb87730f321ed43cf811f02c60a7c1818345129a357469a92d523da347a0dec3af099d049607c931c802335fc0038cc30022061c6838d850dee0d146ae4011802236040038cc31afa14a40de4011800e330c0088d7d0302061c0c58cf31a0e32140a381248467013458c41e38ada15bca3040118022001c661868d0d320ebc0aa84cf2a9206f40038cc3031632140aa83af099e11dc0c08cf3007a1a6c34280cd21ee337407c907f222a43941748d5d052a051410892c7046a351a008cd811af6078c1198d0701aa0044679829719ba461487b42978466341c14b8347068a351c8fc8d5c852f001c66180f9007a013c00889388467001c0c38cc283c735ec6c08007198614ac0dec1871a0d04969638017846e08d492b4011800e06046614007800e005c6ae820303fe495a003c125002e35740a0800719ba03c40de81110f6200420dec0171aba15ac2b8827b0809004607880471af6005c6ae8141006a15b42b787890f1e1e5483d838b25be0e3c6bc838908ee048c14f82a5138a34d2003c1251af6005c6ae8141006a013c0f180070f1e15a41198ca7008a1d9c3d982971a3e0a0c990811119e603bc00881bd2b0e1ef62b8856f007654da14bc017021a1a6c34282970f7908ce003878f009e005c6ae81410ad615c41198d1f007e2d4c67980f3022209ec0e94233800e1e3c3ea8d47024a35ec2b481e3009e005c6ae8141006a0a0c990811119e600140088b530ece00ec3d98c85046606f23eac0171aba55a468f9321273633ca2b4c0c3019603446c74007824a1ec40928d7b03c6005c6ae8141006a41ec0248d35000e01f485a4007806a04946bd81e3002e35740a0907b008a329c0258d79000e000c3db87791006126c2088d7d1b02149c2178d7f0faa15a40548d1f190a55a40c4956e8fab011465380491a6a0934a948d4683c70e2c1cd838f19d235f2092c0171aba04940f18d06824b005c6ae81410ada15c43ea81250b2e34d23eacd47002e0d0c6ae47bd8ad615c40e94775810a033c05444058506074c68f41e3869236145dd8d4683bf15ac2b681f3040e080c6c18d470cca0ec42e640178f7a005c68383471a8d005e5db801721ea33cc0ef8c85080a351c0f189cc880b033c5cc92ee83c733cc0ef8c85080a005c87a92f11732351c10b80eb04b6199c6c241df99e603cc3ea8405002e1e2c57f8d07027e044413d89191a3e077c3ba81fd0402351c6ba8d8283bf101402e81e30df2360c69d839303be35e43cd87850816480c65341e381ca00ec6be884b03c60e446c1814d1af2086c79247d580921f543358d3495ff35a46a38aff01e6005c3c5811104f60a1448c8d1e95ff055c20280e50076005c3d98143026e35f466e83af20be2bfc69a82131a3e08c497d4d69880a00ec07980170f16085c6b48111028604dc6be8cdd075e2bfa6b4c5710ad64ebc1428d1e8eeb1dd48fb8d468eeb341c09f8cf3006a034c3b587830eea329c987823d047e34d46b482b50cd51dd601a8d07027e034c3b587ab080a10346c0819f0a5243b2202c7bd1a8e027469a8035009207dc84b8d071af610143ba90ed9afa1bdc6c24405880a361284bc7bd1a8e005c3d890f5212e32140c48d7ea12f2e649778cf3176f05f46bf4b998ad615c411991fa8f7b005c3d9809d1a6a47dc64295690f7a347a4e6d5591a0d252e07989cc8f7b08dc97d47b19af6032c06880d5194e32145db8d06813b083485a40178f2e005c88f866a802f1e5c08680351a6a012400b809d19ba04dc93281df0ece1ec44a58d7a8f63027466e80f10f621e5c1d783a30f7a35f24a5c69b0ad615c406b80d51a8e341c10b93af02ae41623d8c09d19ba1e5c078868d0d361a4c2b686850f6235f495e911d0f7b1dec6bc47b1813a33743cb815b10a611dc8c28d810edf14ec26741df99ba15b42b7838b03be078c37c8d83072635e41c4874188ee214a0f1c38b0d1a1a6c349856d0d0a35f41c892bd1295077e5cc8d7a813b005c3c0814d03c61dbc6a39097013a32148768ca701820094095409d8f021d046b481e30ede351c3d8838b00e2425c10b814d002e0bb40278d3500921ef401a856b0ae24ebc68f81a703ea4eb40ef95511b06162c6bc83a5074635f46bd8143013a1d9a876c78103c64ec23d8d097042e1ec284bc0dd01c6329c9d88c848edf1dbc06180cf0192363e64292f3194d1dbe69a87411ad2053400b80350bde1dbc6c18d3b177e050c6be86f702620cd424b909683c7053400b8d35009200d40f18d4703ee08f4653812b004a030406180db01be341c6bd813f0ece2e661cd92df0df235f23a0c1e30672351a202c6470dea360a0f1cd85042e053400b8d35009200d437a8b991b060bb437b81fb1afa050c3b380c3013a35ec0eec66704b1027634d856b0ae21a1406a80d11a0e32149d79052802f34d43de829f21da) (ReplayFast.packedGroup 6 0x12fa106cc75041a31cc078841b090600041a685ae883708340038c791922106c64580d718fe558463e849b085619ae29c8c8e893731cc63a800106b61a6c342815702b255a4640921b158e31ec14c828325d110ae0038c790186069220dcc9108361034638441b841a31d420d80c918fe31cc02c91d904f60a1490c8c7a8837032c6458c91000e31e42a1847708fe32340ac81bc841b001c63c8091830e323a003c007019a10ac0638c712ac231f496e877d1926102c644858b000255a463d85750ad615b454840078856001c10b809123ce0832003c09101aa001a048c0c70122126c21585710ad64ebc64f803b0bde17dc20e87c1265e00ec0488571085615ac9d780c7193e126c3e0804f195200043be8cb30aea0174061869b0d0a32b43f887b31942082c335807f194a052420d8c988f6700041a6857526561fac3d987bb26220d9413d846920fe32623f8c42b08764eb4215877d176d1f060638ca9000210ac3be8cb30aea1a3434c856b0ada15c464d87c1075e32b4259847f187a162c2cb8ca08f83031c64d8001069a10ac3be8cb30aea0174061856b0ada1f0465692bd08fe0de461e89910fd6162c3dd8ca106ca2cf41058469243601fc0a98c988f83031c64d80010aea10ac02d80c30ad615b44728ca12656162c3f889b50f82438c9128ca491cb014459e90e3243516be02c805d0b5d126e21580c701221a3434c81e307461024657849b0962151c5f786671969126e063842b012200043be8cb30ae215ac9d78c9f0aea0e8c2048caf1962126c6568529195a0004472846903163262472c56b1842153488647ef850a47623d8c00106b60a6c2c58d188123024406180c08efb0ec457f45af8fde0482218c34d06f110ae06980d50b5e27346a58d4f07de48421fec0cd012e47349a643ad871e41ea056c39320f5001e1a28d5e8003001c2f48007075a0004007800103e642d2007c1f30ad615c40e7895a8003001c4728d93200602b42b5856f0002365c6d380d5001e0ff496d92b506e632340c0807700fa0f4467b934d0efa1fcc21886410c8e096c6a643fd80021ec46c5800f015a001c4728d931b2e03546d392f9199200d491b842a801f001c2b584a5176e0b5c60a8bbb00023234056800711ca364c6cb80d5200625341fe83d1256a003c67b92e32699003e00388e51b26400c0008c15191a2edc16b8bbb129a0ff41e880ad1b2e03542b5857100fa060497c876721ea02c40e782371a4d00060568001033a02b40008bb7000e23946c990030f6225340a3856b0ade2d4c01a876700c243d43c587e106e6001c4728d930f6202b42968d8907a20fd464580ab0016003c92684bb06f12d4e05680010a5a2edc00388e51b26400c3d8894d028e0b5c2b5856f25b60dcc6098bbb19160f449b587668003001c2b5856f181a23940038d9320062edc3d8800088571eac0cf80ac80032534056814705ae001c6c980410ad615bc95a837300d60fd496e8bbb0ece018487a87f308563624645934d19ea02ac9b38001195611fc5a98ce0977700d401b8033177631ca4a6c94d0cd64afa60ac00711ca15ac2b792da8edb03cc3b64c13998e060467a47b18f62001a330c56b0ada19842e64bbb98f64b546404b018d1a15ac2b68685182e305460985a30df61d4460c48e5800e554c47249cd81a6033463f49c5828e04e467148e58bde001c4728ca6929b012c0248d3691cb001c95a807725e6239247ac9cd1b192396472800687fb2534003420d81aa4c22056c00719ba02b41fe820c91cb554c4e243fd81b617bc2fb856b11ea4ad425283a926be104a106ccc3000e17bc2fb8caf1b263212056ccdd1986001c2b5856f193a4d5caa98d13160233f41008037009a01042b685711a160e7447285e91a1a0ff46808bbb01ae02b43da93a319a603e4851809119ce337c10692f699bf33fc8f6827b20fd02b61198ced0eee343c2b5856f25b60dcc63c83d1010a02b21fec56f1a160ff40688c790ad64b6c68743fd960233f4ab08cff01ba23942f48d0d0466344c685839d040200dc02680410bf21a6c2b8856f19be31e4048803101de03e4669813d07fa0aa414f82a51a0a340c10b825905fe1d1c1974cdf99fe01246768d131a160e7467e8201006e15ac2b7808519be1d9c87a935b06e5337e676808519fe17a4686813d19a625341e8907f04f602be11b80ae91cb344c685839d19724bd463c80d111ca337c0a081431a0653cc6864cdf960233f4ab08cff0092344c10080370ad615bc3b390f5273633b4606934c91cb342c97a8c7901a232e4689839d160233f41008037009a01042f785e7260a19b467388e519be2d4c66981370ad615bc606886499bf239463c8cb919da4bbc3bb876b028617a46864bbb8d1a1a1425c870096032c045dd4cdd800e17a400383ad2219330e0039553000e02ec2f78ca78bee32163d88416977717a45dbc68d0d0a1c025ccc13729d12c660a581a495ff15ac2b68665202519ae15d866a939b368c23f8ce4938b17dc2b585e70ade55924a6c56b0ade0dca49ccdb52ae6367a3d8c56b09491e4e6d68d8d090633922b4c6a324150a5e3c9829708f211f466f42979b16120c67141df809e04043de4017a44602a2008c1210f3a201426040079afe00440038cc3030e341c00b81471afa15246c24017800e330c0c38d070316)) (q (ReplayFast.packedGroup 6 0x9643a9824b0846010401e8e6b1cde153473683d909fe25d2211c3250d422724194824b0e4a1d4c036806f04b21494192804113122224446846902863e3c2a884ff09ee153429b8ef712ea267c7c58f91019a108c2878891a1fa067a446c0411f1a3e8427f854d12ea0f647cc4889807600fc02086f30a921ba42a9858507f226e49fb89748ffb0c9435089c906521c94036803d0076010403782590ea6092c6e28ddd131211a46f085491bc51a8619283290ffa0c8c350821f0c66091c444949910f6420c12184bf03ae24c43838971137e076c4a348898ffa0c943608889190e251a444c6bd0d821ff430d874d24ea24944b889408ffb0c3c350c32511d212fe30d86af0e9a1c72194c3290d6600f401f904111fa0c1446143299b5623da192c32512e2222418a8890864b0c9425f89cd06260ca446444bf8d421a9435188e512fd0ca619484be8d17230c39488c8864b2234191832521de1ff448786a7097e45a434547fd912e25c43fe88770eba450418889168ffb12fc84a90b90d7e228444e88ad236e16842da87fd11510c9647c88ff120223f48a08867202a0c9446c48f9897e23e4183895312761a94194490f897e243c48b86a522d123e618388f9064612fc4a9914110ce4054437881b0d4a181c85d909514861afc4aa947126fd23e64a8830b12e22452192c4bf11fa0c944b888f8923718d461b44bf862612fc46b468b91920c5448744bf928612fc3458307062241a449d48d991ee0c24461468b92e21a2c433901511b223dc18a88c28d170104345831124b2247a46cc97111b2526453886bf1235236653894990d7e0c5446c4a7194e21af4a4c4a71a1a222b24a1c4bf128625c4495831511c512fe25f831311c512fe25f89cd8626230a25fc72910ee1d74020868b0d4a12fc38c49b591d20e8446f49578e9a19ca472c03f008218842c348278c56192a24dc61b09351fc631590a48fdf1aa441347c1808e2e623ddc6cb0b6e1bea3d9c32122d11e461dc91468cf706ec9e1466b8cf6430a2d7c3bf0805164e11a8f448aef0a14775455792ae0e844af44bf8c1a185446f40178106031400b9220897b1aa4890449b8e9a1c8220dc6db0d6609a4a0f440586be18421d3c60721750e8635a94d686fb083c1d385930b990dbe178816285370e841b740a781964d92048c60f0aed0166003809100b2334c0c48ce480b302440038059030a062c68740598122001c02c817b0306343a02cc0a7012200ec0038059018600041ad86990d3615ac2b8810b02a20a6c65c8c9d01e2032c0648d0b1a020ebc9d7877d11ca33f4ac88cff050a04443c8931085371a6434d810b014e024402c856b0ae205640c4829b019603246cc8555075e133c23b8d4f275e332c3f78d28853706240a88cae814f0244202841b031232bc34d809106fa101420d81890d0a15c42b593af20a6032c6cc8da30ae215ac9d792bd03c61df4665800106b615ac23480a71b22348c14d92ea814f03c4053441b800e01640008d0d1972327423480f10196044c6858789257a078c3ca877b1a11101604880c30d321a6c0a8913b02150df6003837d1a02343465c80c901ae03c464e8d0b08163424053c47f014d0df604886990d3606240bd810b02a20df420d8cad08fe101220dc477019603246a58d4d03c611fc6a44405994632a420d92ec86fb353c0648c9901e2029c6564151807615c42b78404814f01740008469097d0246003805900020d6c04880cf06fa054495e81e3093635246808cd91a9a11fc6a78187197a562c0789239014e2b7224dc49b02a20df4061877d221a077610b81dc893705443be837d176d083669f82a51ac505461be820d0122033c06880070186000434d86851a1633846a58d972ac234e48288d5f24360a940d28151198e55a414c84691a4a0a0c5a0437d812203441be80071a1605640678d4b041a43621bec0c3041a51ec1be442b80020d6c2ba8d19196e0a9466a437d8122033c0628007193a3404206840b000e1df4ab08d2b1a263424669800106b61a3434c856b0ada344425b8483187a55a4827420d8122001c106837d0aaa151c687437d81a2001c68585571b3d08363468699041a145c258420d8122001c106842b093612f41be8cd30a9e339225ecd0d0a9e368a24dc00106b617dc2f384030a9e153468a437d8a4a033c003805900ba00042b5856d09363404684877d2ac20d3423f8d2b06fa2fec61e87e906be204c25e449b8ab2153c6d8442b841a024406880070bde17dc6858d990a72104a106c52501220314068805d00020d6c2fb85e70ada15bc0f1935507fe33846558d971b3a10446cd847d093633d41198cc708d22c02048c00718f2083464480910b5e322c065842b18e116be2aa841a885708346448091085614940038c7900ba16bc2ab8c948b5f00041ad85f70bce102c1ff8c9118ea1a3434c856d0ade3234258847d26aa324c24d8c7704662b1c580449b88fa00042b580f51aee29c41af8a4c8857001c3358c7888374af40f14091800e31e4048820d1912106c648842b03c6126a215c00106b60834644841b19224abc5638c73085631d224dc4111916032c638442b88ee03c402c9226883708346448c75000e31e402e80c30d1a1a64283841b28f612c220dcc7301e200041ad868d0d361a4c2b68685223a0e945638c8d08fa) (ReplayFast.packedGroup 6 0xec93c4c81807655421e7c03b079d31f601d936298f700ec8b64c77807647723efc03b0fbd31d601d90ae98e700eca41436980760da2638c03b285121a601d8868986f00ec8544c21807652e260cc03b28d9305e01d93ee982b00eca334c13807640ba606c03b27e12fee01d93c0977700ec9dc4b9980764372137c03b04dd2d5601d938a96a700ec94c4b4180764a5a0b5c03b02d52cf601d925c966b00ec93f4b018076467257fc03b23892b1e01d911694e300ec88c49cd8076444a4e4c03b223526fe01d911492b300ec4ac49b98076350a4dac03b21e5267e01d9010931300ec85e497f8076428a42cc03b10b100c601d803080ff00ec03f49758c66210a12ac17904aa1b248f14255a3660cd48d984bf04aa039c074807300ca1acc38887470ce22d54083817d12ea3f7c1964975807646cc3a386710fbe1c443599539005e09b4196869f22da433423142558d6609544b88747270e1b2437e86fb0a7e41424b8d1b30669095601d86b323660954aa882eb02b23c7448e869106621d1c37f4255a366019c0d2875104aa0cd24b2c6370669257e38894a292bb07bc8bf820f0e0525562b286ab04be216a099c6990d1e1a54343813283d718ec0f54953a04a4d0202ac03500a925463549520928f184c84f43ad80960eb2483cb3500011ffe135919e8bab00dc3ff422f8baa08ba480c02b2a61210e35f88428e131a8c38445fd8bfa241a0b9c6051201027e04f8172814f01140534661876219824a1c51d29752506354951e8ee3183c3b8493b8d4a45ba498c60f27f524ae359905491e304dc478492581e64bfa218c38d0861247e28f946a85c31acc170491d8d6645e248bc6b322d52456359925e852b1acc14a46838d061a14343868105150f562f083d4921f1874a7047098e1252f22e8c6a50ba1241e2f6913e920318a486448ffa56a4182321c70d0c8523f6789926c814317dc05048f980760ecc10c8db691ef4ecc295910091e303c408843ad81aa0eb2472c3d90d41238ea0688c1860e0c4c4ee4727807605c494393ce89f30134029841511821c9c29188a71146014c02683c9082e18e4459950b10f621dc3ae888f1036537444c88dd11c622ec27c83e311162254184889291c74ea444f47279182013402988dd082a141c81688e31132229439188bb21be21cc86587271162189c47248df91be063a474c6af21651c8e357872291cb1b5ca2048e380a601341df84170c7a431c81688c1082a141c45988e310f6432c45848e380ca014c02880691036229444788b1113e114486588772162134c2e98259049651e47ca858b1ead237e032801d017123762f285eb082d2366191888e91a7014c027845911a5235e30f83e291a71b3425948cd80ce01940d248c990d649bc6974173807608a40b94759a18a20fc10c875928210b06160869e85331acc14c4755818e1d543c448c7892e4602461c0db20a122b60a681050f7204ac09884a9249522a60008c8307b235aa32fc61d0e0e15b42f18d67251a53e41df865e849f00ec9a441bf83ee011c09e839f037e093a450c48321ed22762ba846916c90d961a6838d06c9225e109828d251e43c2446d4b10a45222616591ad059d1a86066934c8d1700d40198dc08cef0b8c359827128b9161617186b304e2496c90a933728b908f611f823d1ecd155e7108e190476389a15bc2b71e320cf478642b786923ee214ec2b7053a1acca7a4475806e4742237c13d0241108e23a867708dd0e863a894c2865300ec03f90e304321bf2036c03b01d6412487186fc807f18642e09230807b00ec0279110807700f4183803a807b00fc01e88cc807f0c4c01d403da1de01b201dc06d0d6600f401f90410076257c18288e880e317fc1ff406f8d921d24846406d807601b47b6893080db00ec6ca40418e0e16dc367874703d20ad437e403b80da01bc01d84bf04b100ee02084bf120e01c401d803f064b379c11b8f488083010425f88e2808300fc4618717136a01c401e8041049618147388f492a5651e41428851118e1f9c9c288d31a5e235a038c74300e223c4182830f2032259212ac6c9211901c6038825512e20c9418188c6864b0c14038425580e20bbc194842304960c8c036806f0d42096412a83a10e4a00fc020832f1e763dfc192884d0aae0c1446f45578c0a15d4a3c432580e24054182868a80e30ca4211824b064601b403786a104b218cc1928725007e010403890ef12e2155c466832f12763cec7bf87290aea429a038c5850652108c125806d00de1a8412c8255118e1abc036803d007e01c48b288d30ffa237422584251cda0a1479f47fd8d5e1ff22c2c3290846092c12a86af00da01bc3508259061e45942c287fd8e9e449a2c2c91500da00ec01f8071123a112c2128ddf046e3cfa211c6a108462574877892b061e238a211c6a1060a238a1ebc605064618cc864909d2171095612a86a100da00ec01f806f07ae09647a484231ba10f5e19286a11392092c1944255864a1a844e4832904961ff419283d71262095447443d780da01bc350825906520c944e495570e4a25c4877832e84ab1ff419286a113920ca4319870b00da00ec020806f043e182c0dd825513723e4c6f38d530d621614472884f12ea0f5c80e47fd88461ff22c2c03f008251cc2c286032789108e19286a113920ca4392806d00de))) (q (q (ReplayFast.packedGroup 6 0x8140fb8f609b3736547a981fb1ef536560fc820704063d6a255cf6303ee3df2099c4ab0265364e0a78c7c9b1f081ca284d8d8a6a0fb465a4c1984e230623ecc4510b9d0b06017929e80271244160400b99a211a400580130fb132ce11b8e148cb3414497081a486b3196412d42ed80de1d0c357871f1b2636340ab8d8f0e861b24357870f034a484c2818187031213f403b8075018603a406d871d209612fc2f285e70bd617b439d873d014622b417686fb226a0d6414f82af057246ac15a81d5274e0c9424f835513d2118c07789df19663d4473d8ebf19123dba659cd951b3632cc668835f084a4eea6cdce2b1dbe39e475b8143102936566f783d91fcd0d661c191d706590bb60328075208e12542468493055e0d6413782ec9b271d0c36486af0a06412c8194d8f8e861abc0be871e9b1b1d0c36486af22721bfc6488d7a9b1307fc1018f48864b375c1924aa99f7a3e7a4d5c5d7232d1f8ea71873c8fbf0934554467d898a26aa2afc60910361fe41ed94d30c91156e3a387de86c7157c2ad81c582ae03a412741c38e1a10941dc864d109e42c433e901c8077013401d405b869a1fb43f1836306f50036478878f0ef21edc0e281c300b600326c2c1ad0399360e07a839b002136062fb85ef082d35fe282846327ba062c1a983fe820304049e34d7d81e24b026bdc159099d2c36ab18fbe835f15ac2c39453005606bc9074ab9957209245864d798976542c28690429a931c946bb8d4915e135de6bb850b0a1a2ba26bbcaf70a122bba5d3c6c10d7a1afc5d344c38736130a6bac52d1cf535ae06e807e9a7734d469d8a8e9ad312441684d67a24a141c59c4d5d8d5240fc7b94d498a1e2baa6a3c43f087201fa6a1c5eb0bca0134029841c96d3350c285850d16d1350e5b9850f16d52dc65c28b7b0a122dc269dd3df14f5164e2c98231046e37922c9c5931ba934e611b857513d134de76d8ee30c8e3ba25eacb6706062f5269acd35150a142453c4d358a1a142c536489d850a2272695c42517e50ab636082ac926f1b2c2da94e4924f249c2c789369a47081c9b045b18aea0e642d84d1f9046448a68cc6b304d64dd2688c6230a0623a2683d21520ca337267fc26d039d1cfe35982e30df90f3e195873e879b0f341e74cf5865607a2679c6af0e864302674c02f0056118a670c1d7216d337e03982ec99bb09a4171829889b3057426c4cd9960e55fc56d4cd588a20ee41af91a32a2a331c41e85270ff60f6a663c35f2212468a26cc60b0e1a087c31682490c9a213c85884d92039330e38f87210d12475265bd261109932d603d917a9967371c1ec8e7a996323743374caf8c2e4242625c50d0a1e312a656c35306e132ae0428162995303c497f4ca7818a4bba651c033019e41ea4a1c13d072211fc2604011827a0042094c45920561474094894299231d0c86645d78bb6175c7f747d9a69e0f643ec4b1b81ea0592539c24d048e2c6a50cc56b0d621a7a2e7c5cf0a16455a3dfc2710d7e1af435d88b114e632446518a9b062228643598b0083c307843df92d899471af464886bf14e622c413886bb0d5e2c02648c6bd14ca05c453f8c9119462a6c18989ea99471abc3fe9165151229545c1c5cf0a162e0a648c6bd06462802396c50b0b9e1cac3968825237d2ce6464915b227921c613482948e5f05549a8471984220a522efc6c10b9e2094285870b08a2134c2ed85df0e5e540c43b47058d9616d435886fc8b9f3244285887d2a3621c43828ca30e561cb433a85cf0c661c6459c4ca38a1621f48e147058a1621f4396887d10e2142c2e78705237a1caa594c63321a22ca2648c4bf10fa142ca8d872d0c66280a59ccb2921a22ce22bdc565050a09f49fe857a966f179439d481d903a2cdc283850907623244a7d8a7699231424283863b07624a5463bc30714752cde283881d0c7e4a54521830729f62a6a4dbc3071485207640e850b153926d61049438930b186c3a69274903b141c1d885090a1629e22ddd0392681025604a80b8895b07942dd881c87631b6431e94412ab60e1c8db81e7041e04a456383cb22c610741d880df166e01fa094d1b72ab6083c0f383870db218f4a208c77095a5314094814f131200ec20e496f8c321704336496984924fd2470c70d29cd02d61f580b506d1235636e8c9e91a3188438a8601045650740184881806600dc01c80351cca370c1fa8e608c1b170433443a199460e8444045698d9a1314a8343a191aa0e8446885a10c1a1d4465380390ad225bc27f87588c1b23541d0860c91a323541d088d10c1b26dc30686a3192220f440689b51309234646a83a10ea24314653896f0c1a1a8c648883d101a26d44b443a1994e0c4c470803f0b8223443a884ff08860e84944923b0422520246ac31311aa1a944da91552981329e649831311a92eee6e48def08fe37aa46dc21305d9232e224914c9103328c189830711b622045dd88ca994b1b249354ca38ffa22d2650c03300720ee4304914f1369327e83993e6909317044244c9b8a06188c3914c998a060b0a4dac451285926064c082191369324e3528451285a202c3fc80330072184c8e44c91806e00e4351857a99170c441838b4891f70a94a18429d842605360a6829c8eeb033c0fb88fb0ee9322697d82850f6e1e3c478403b80764392643c03b2705321601d92b29907) (ReplayFast.packedGroup 6 0x60c1f49433052607540ff85991baa390c0f78de91cea033490e85a510ca093465941ef8c8215dc6de8b05155e38048678ab8816b146c3748f1b2482029c398851f016a190412d947b0dee55bc3888107294d02d6320851b0e861bcc14884090b320ebc78d844b0dd2490412d947b0dee5534053840f02ba1cc439a851f0a0e18fc3888c871ca607bc05a8eaf07ca39440fb86411cea3bac73385a528b2034c3228b051c0252ac3e042919e36029c89d851b0e86029c1a08f09077e1ba478d86412482096ca3d86f70de6553420787310e6a147c31f8e63082e238c388810702da394c48e92a1039a2344018907d06aa1a7c12e82a1052238843238ef68523285c5098a1d142228242b286a322ce1c344d740a78a36190478d947b014e0ebc0c892e50319029e28d86e91e361904920825b28f61bdc3988711014e55bc14840a78e2218fc28f851b0e6a1d0c32086f30dee3c6ca3d924104b60d04053833f25ea0b2a19ec86110590b2e28d8f1b28f61904920825b1b9e1d0c37987110c7e147c39a86f70682029c20885991c8614141e882cb1cce39ec323839d1cf20cf498a81f6867b011c01a87670eb61e2c3ca88f125fa0b646ec93611da90b2e6e78e430d163a3c752833d1dfe3b2c6e68d8f0eee4d32053c5052482398c0c683f507ce3c146c2888103fe029c72382cb1c863bdc7338eeb0c8e0e747448c6e814f377405385e91ce50d0628d8f1b28f61904920825b0dee1bcc1a04f1b8e92411a78bc3af0aa6133a789c549099e552c787c3c9077e1412786c4fb08c5160e1fc8657077e0eac47f835108250f963108583286636141f24d5b812602e20d8c32d045a09cc0d845e9a3fa390c2bb8d5a80e317b403843f38bd20fca785c5e91df90f161fc8029078a45ca05ac293122a3c74757919b04da02d21a0c735068138867448e209e13137c2824f07805e118a782c3f523360a4a46ac6e92312321446a4eb9808e3ae277ec5e70bee0fea67fc5e70bee100a149cf1d19fe0a4a77cc2411ead042e34d869902153bde19f8e7b1e0a3bfa744c28505023ce2728cefb06863c1a6adcf1b1ca23a24637c04718dd34166ad8d049dd33abc26f8edfa8f60632757d47b032d37560238dd49d1f012c0238e8e95234efc01648fda0fa04221a0c341152107ae0d581ea83ff07fc76f8f3904023dea1a0c8fd06823eea548cf091e4116962d285a9152104b60a7812c9d3b08646b543898ade15b42fb83891d1718fc92a9512847b08f42ab4e63a55e3602165cefd1df10a8616582931cc60a845044e75868a0d1c7bd412d8e2204b48c086d5249539ce1a38ef883db0b140f64e439c863a2a729c32b23a5393e126824b15490d264ee830b13dd0d061a49458867b0cf474e433fa50a0d0419f43498c8e3aba1a0c34906823eca2bbc5771c9e09fc7294e679ce6399a731ce75050209fc7314e6d9cda3dd41418f3e8edb04fc3b64e759e960a1473a4e0f839a48d477442b1856242d434f4dcf9c1e373a6eac04b1ba93a2e7458e3f0276394a73dce7b1d5f0d041a48fb683ff3b7c0ff4e0f81a6383a6e7ce0f01ae033c6e7402d805200b2756c2f50d3d354620a83a51ded339eac88ce713d1346e0008c7f1aa234e468d4e9d9e2e191c78742a3877e105a150c2a11f663abc1528f6485430a8c75682a11d390a8e15182a91ebd25fe2f6952c8217042c4bf47ad81aa011c09c93650f593a2674486471d253c2677d86471e5d3c161a18ea49dfb0d141a38f749df33be41a18f049def18fc72ac419082a0f1c1c44e4781a6391a728ce511ca937766ee8e469dd739e41a483411e0539ce1a483411ce5390e09f8e429bbb035c6ee4edf840a07f41018edf1e9907fe76f81fe9dd315c434f4ee380520e2276fc1f3254a07da0ffc1ff040e3d1a529ca53084a2a1a75bc23113d1394672886471cb53a9677986471e1537f60238dfc8aef0a042bb40db81b62c626fec0451bf9398606a8e609d17050409f81371d1523ee47d8e6c9d470bc47c44d6b809a35aa706d3330171029e77c8ef71de639447958ecb1c1a050449280a70f1d3a8678083451ef90b7e15282de91f73dd475288fb1ea939a6711921d1bcd383e70780cd01aa377a707cdcd01a23be26dece0d243a37326ddcdbb1c1a03146e64db99b7a383c06880cb1b71383e6e780c51c1d36f606680d5018e36f2733ce691ccd0cfe7ba833f1f013a4606390f68e7f1b3c39f4e7b9ef60cfc7c34e799d420cfc7514e69867e39a2721c1450272390a735cfa90a563e6a732c04d01b201fa730c0c71c61391e90292011c3d370e1d48dc29b7703340638dba9c43399c9e88e689c3306840d1807e9c2b3df4780833f1f113806126824b1559370e0728dc28b5f16bc2254def849a37ae1258aa69bc30d1c1a18f0c9b8f04fc6e34ddd8192383a261c52d098537260288dc89baf093412589d69bab011470049eb8b4627aa6e8c0c9019e36e2091c0f10245372613780310356415a6e3c143026e3a426e2c139028e391a462c24d049623126e1d33326d137061a38f34815b012c0564db781ca112a5b8c61d29d90d86358903a801304fc04b876d0f1e00243f2836096d32da45b847418f2a1d042674dab8bce17dc1ff4da7a76a49242184d9d8eb643fc9a04d9b9e120d0c77e4d958e220cca009d07f0d66004a0fbcd951b36)) (q (ReplayFast.packedGroup 6 0x1be419f40a5819e03447cf4025878e36ea00cc019004a05fc0528019004a060407d8155023605dc39784cf03630ebc1fc41778d92145429d84cb07f20f147858837122e05da09acf431a723e3a052c019014a026428d904701810296012801901f6055408d86b30d9201ec38886410c7e147c28d9241208e133c11e8c7d0766398c20b93dd0149024e39b8eac804b146c01283af012604b60ad84ce81270064049807b0c8200941d7851f0d9218fc39e8db707e2408c388812d03621bb42c381350ada49042e641b18c8201ec00c83af0d9218fc39e8db707de0fc439087110dfa1a1491f82f711c504b636483af0c7e1cf4388812d0dfa55ac09acdb707e248fc17b940e825b0ebc34286b3247e49046c240a1818e03346df40938d9201ec3208025208e18fc39e823d077e0ebc267815b2a9a0064998871101420cb45eb80931b1a4e5c0d8860081431b2439e87110c820bdc64380931b1a1802049d3911d5d00b64f589e8804b01ec01290470032356c89b802d0c820ecc26782c9025a0284049412d8d9252ba050c17111c5024e39c86c90dda1c440838093076605dc17a812d25ea494488e93dd082d009628f86c9005a006432083b3099e0b246bd924100f652bc05083bf032e33cc471863f0dda1be41d986c90e220bdc48e812d07e600942e640a180f600b4376904724821be428380a10a0a4c8c38e835905260754278412d8d921bb4388810705ea0cac9288109a72a118a050c02d076635ec0cb402d803200b40c19241005a01ec32087c9057d00b609a86c9003201ec388830d077e52bc39c954d2482411c0cb84df052200b4050913b0de21ac435990472482190420b83a5202e042412c907902590a463888641190e0bdc129913b0c020fcc20b862118fa056c14981d5025b2aa419289e9025a0a42186d0471dd2411c920830d0e7204d4364801900f6065c28286af0e3a406c2f5815b18fa44ec20b40a18dfa02840ad8c7d082e4e6ca868939020d0c36364807b295d0b2e357871c826b411ca3d40a786a6118a012c621283a06ba00cc64104a60064299807b0aad006600c8025075e133c6bd8155014e0fbc0c840a780f619048238025081a15dc00c405b943a27641868a0a804b411ca3d924100320f4403d864104b2009437c815b1a6e133c63e838b0756029c97a8dd71f3e3e5c7d88f931c464ed402d8782814f34dc05383d105961a843bb8dd71f2e3ec402d8f92804b411c920801900f6009497a947b0c8209640c7863f077e105c6c98c7d026a05546eb8f011db63df47388eab1c462054901878305b21e344a5402580f60064823947b0d92160c0608025031a05549f384cf0d660ecc37e45838c82411c2bbd24104b20f446eb8e688aaf375c7d6437d86fa3ec21f3c6850d361a644e443c781a637421becf5d0b163e5a0c7ce471bb904b63238dc08033146c3209241208e096400c40a58dfa41cc14540198c82411c11e947b2482141c03d83c720960d0435784fd0e3a006409685a107661be42678155031a0a4c052921103aa23741f3837d1bae063c529830f141e28343b88a12825b01ec357871d0d920d0427e904b24821904823823d025a51ec388901b02b631f446e9211031a41cc87884f1864a0f9e4f489e513ce277c3d789e0878f147c3209047047a51ec03d8505078d0f961428f4887970d147e043c7857e1be46f08fac87131ce430043418d5e1c7a19fcde11d410b2e6f38df50c8e37b215fcffb1f5a191c80342a1a43a388a148d52b1f6108f61d7844a83ff092c9bd412d8c8215b42b5955f1271006603d931d029e04b400c83b3127107de06e832883df038c04a418f9cda23ea05ac23d0aae3be47c240a79cba3c0203dc07b02aa3c5c03d8155014e03ec08d818f0e92055431f84cf2a960f2405a418f8d663c6c31f851f0a361cd439884cf074a063ca8680a1082d063e2fe9066814f1d0c03d81550c7e029c78984f1016b055431f87110e921b7437484cf2a9a552c2fb83c7079641cc64f826f241d029e3a1807b0e22146c39a954d11aa238a03dc63f0e221904053818f00f60ebc2a980b51e36133c6bd86f708964ca480586dd0dd253dc0f7956f09f6503a0f7c3bf0c7e1c4417a82f72276418c88e841c816b063c78d913b0c7e029c03d8553031e07bca7b8641075e3c6c22583bf0dba1bcc6bd8a910e2210740f18109206a02d20f7c07b0aa60ebc0c780a70c7e1c443208f1b1af6112ca7b83bf05ee44ec20e81e3016b48fc0cb407b831e029c31f86410e863c6c0f785491e261bcc03d86dd0dd202d489d81f6816b18fc94a80b5227636820f7cf1b031e029c3a4947b03dd07de95380a1083107be89d8da11399063e320818f0aa60ebc78d81ef25ca3b7a0f7c18f0aa63c6ca3d8190831f1d24053863f0e8619043798f1b28f61b7437494f7031e3c4c03d81ef03ee0efc2098da1065a03040148025267e042415f8f0d20b507de31f8505254e48440c641efa48218fc94a80b5077e368420980c10052009c47e40b58c7e1c442828389254e026c05a859b0c49063e053863f0e22063c2c192f51b41063e0538f1b28f618fc0c792f522ea02e205ac63f0e22354404d80c10bd600a4aa5933f1d15029e25c86410a0e147c28d8735014e103c3a18f1b24821bcc37b947b04b61ba41488409081a0ebc22583d1016a) (ReplayFast.packedGroup 6 0x31866158c0f1aba319a5d1c323291a42044004b138ace18c447047d386460c8458942d983b60c7c12f82d90fa523f66198b250e522e8a1c2c6d928ca48b41c288fc98b30c7c318918c835f1ac40d74aeb8d7e143c5754be78d9616d48a945bf8d7e143c89745bd8d6631621c0c63d070216f49d041e58d9616fc0f241ff844a0c6c0ff45b98b722f9a62cc8650dfd312e88184c0986306d414a4c258c7a4fca348c6910dfd0b569f282d498471aa40484be787025192122c24b048929065208d9a974b1afc5d24bdf9f6a3acc1528f6897b317bc0f1841c83cb07949164bcd8bd617cc3344a658dd2371c72b420383f2080c7ae49f380020d6c6d545a58b4a27d418c89f294c7299c4f08a65141e46d45314b818456028a5b5ccb524c501ee03d828f03a91c0610981cc84334e4cab182190e010b06a058f8506763bea0d7c2c1035d1a3e18292ee835b06b49d746658d1e1a1c9be86fb0cca558a5b2c047008a38121a4c5eb0be619b202dc34900b52d66074905095f316dcabb4af1886a18e499e924495cb1b3c3014adfaa1e3eb2520c347068a3de2169c01d004208b416946ef87320e347f646e38dde1b8c34f494b8bda17d4336411182860442468c34706763e2207ed42101fa4a6a444c6670ea5211e0799373129513c6278928b24050d261a48309062a291a1b9c37506e601f498d477ba0023b1423f8ff08eb303d43bd46a39f523e842948efa8afb15f40e488468c471b3c444461191a22a82301c6b324d1136e5d3872a84ef1a9435186a716c9071e0e38294825f04bc6428c4a825f1d643088c61025e12fc391862304ee0b0c6268c5f184a316c6048afd06be2b9468c815d1ee624c441187f9045e190a17ec30f170909de09784bf0e46188c30185ed058609dc9bb8a41066909de56f82c30e1e2bc412684db05fa0bfc0c883170d221a7413882770516510c2d083c70d7e1b045d244db82ba34ec26d4af19892301c62c8c2318622e04a8a44db951618ac53d84db061e2daa26dc45319d621dc85884db07720c3c5ac412f8e4612fc311812f17d60c1457e412f95be0c145ef8bd9178a04bc5f38c6f17992bae3158be895bf2be45788aeb15be0fc456a8c6f8c561afc5f44c6198f6312e3088b0d947e0c144f34ae5970a0c3c57e46118c222b9429188751a6a3ffc7968c4b068a2c32625c529068e3ea261cc6af2371184663d861097af50c48ef4bd3860a2ada5e8c4bb22792e662128d7896e32bec4ee46118eb22b943088b3794760c144f146118c22292418289f09483551c58d46118e46188c161861114820c5c9738d07266e496a520c50d0d7e1cac43c8809166e0c1451c8a41166644aa59bc9e113d244b44ef4b1b84d20b8c8d486cf296d184628686bf0e46188c161861116362cce51c8a4106be28da308c61121862344395461190f620ec58d8a0b148218444ee4b1b860a2bee18189d895cb12fc3ac4ab9861e0c145a54aab95ca0c145e947598eb231ec471486585d6219243acaab10ea14a42958ff495573c9c79685271e412a463288a9095530d1c7284953806e01142d8c2010b6121d67fc852d1ffd0ce643a8339066e3bca43acf0306863bd23acc7590ea63cc41a3923c8eb321d43ac8aa90a46254a554c3f1062644124a9cfff200a3cb431c8641068e0d147d48fbf0cce085c7fc94c923ce03541cd842f1be2254c71b48759a6a148c43a4a918cb62a4243ac87520092a4607280948ebf18cc3c847598eb21d7c1898af115d62bf4a478ade8eb334ec3ac852310eb3ffc796852d068e3fe43338fa88ebf30e46308c4b15f630e435f8639077e10d45b88b33064654d4319875f10f6075c841870721a621d48424a538d9e442a11fc5c9047d04be0978bea941319445044a0d8c7210d4a59883e8a2b53bc28a49ab8a1611444d54a098cb618024f5cebb1d8e162c74f49c99cd63bea4ddc38f072a3f724d7c639083925f61d983af0ce106c61d581b092db00041cc838d1b2125a64be89a506be25b22e8c6c10642097c2e84939809a014c20a48fd83ce00c2238c45108e123ee509831513c923de1838bd0854718e41514329865201a412848d580d2019412848d1948a0c9c50148bf863a0c8c4fa449b8a06126a457c5e915cd08fe30e85c11902111405b823e91031874a49486585d201fa2efca7315b10f0619085de847f08fc20041f7809a07da11fc3c1283108ee714823b047e386a3adc0890eb521869a08e2290930fd49a94837877e544a2c7c8bf0b1e22ba3e3c9bb1c451d6e06a88f68c4b04fc31241f1a2fe07c239cc53f28f5130e0a384c28e5f182c4b4471f9cc61062091c13702451b5636a8e528dd304fc6e2468b8c72537a104c751109107ae10481ea8d03183ca1246458c5a505a0dfc037037d01b61d7806c822b00d408a43d58bb60f52312c0cd286917a618f87c68b7717fc5cc45a5863e0c6c510459b80963ae22c1c5f10bf610722bbc681290d155e6f98e7f1c723b142dd8852856f0adc70a4515882a331420cc5f70bde1062278c08916350fce7fe90091f5d0fc66a48d7715f90f1e84a909d104d0f16125824d15550d6611882351b9507c685f81f104da0a52186cb5b0b462d7217ac0e9264d01ee14981d4803301ec00c8d20857f037c89d42918e3e1c843408b36826b3eac09a8de282ef032c06b8e22819f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c82c82b112b60e8c4a6800106b64c1c67b8039000e1d9c3c58347197a562c04b8cee801f002c012868d0d321a6c342818d07de141427a800f0efa443428f8888801f1a6c34286990d1a13d400580e5007a1bd428f800f000e10340648d00801f006c2fc869b05fe00041ad868d0d321a4c2b5856d0ae21a1469b82131c1e26cc13d92a9065e003c68e92c91ae234cc6b68cf11982212c0248114807b1a6c34286990d1a13d4268800b0df624846aa821b081a00f402c834719da32742788cd283c7199c10c40b381d60772005c02500020d6c69a800b1dfa4aec0598d19000215ac4b487bd01de33446d140b39966002e059802500020d6c2fb85e70016369495586f50466060c1ff81e31e1108ce000835b0ad6060c10a8d1b068e339a005c0b3004a00041ad85f70ad6179c2b8856f0016060c1ff896902d6333c28281e38e9a094a005cd350002060c6468347197a35346a5800b18fd02ce05982170ad615c40f192ab031a4ebc119869b20ae17e44e2437fa61a31e20f1c0b3042e00942fc869b0ad615c40f182ff031a4ebc82b8b4f04671d343e441e3816600942fc869b0ad6179c2b882ff05962d3c0a8d3af20ad02ce0a886f50bf21a6c0f182ff031a02cc10a8da5004a34dc27e85030e864844085c6930d0a129c29140b382a21bd410a81e30d3605440c685f905fe34dc27e874300363694012868d0d32148c3ea84b306fe042c05989590662347463641e382a21bd4a3780250bf21a6c17f81e3042b00041ad85e70ae2084c8cc41e3a0ae34dc281856b0ada2a2c5438a8914c629443148aaf106505462b5868d0d0a1bec2fc869b0bce15c417f82cb2a7234da012c69b02a22afc0128bb70cc201e410a81e3052a504a0f1c02502a21a1434686ff0a9a2afc0f181df032d078e0128bb702a21984342868d0dfe153410781f30a4a016495e8cd703c612c44bd402582a21a3434280250efa44343a88218804b05444838153157e504c17181811ee24af40f184b1027a08cc2b6857125524b4496a852502fe009445486f512b6342a47ac8f512d525ee67b8d0a920f241c0cb88a90dea05442a0874f19ee2afc292800100721a3434c86930ad615b42b8868503be016495e81e3129a25b414b897b0426383c4d9827b2552003c3b3935d0f1633244788ce292f72afc0ef8151257a078c14b8d3711463212483c1510d1a15ac2f3856d0d0a241a4b5c0010ad625ac4bd835f13212afe0a8868d0d0a2afc37f8bb70cc21d3c10a869b052a2aaa55fc8a90e9e17e434d82ff11c522a60a8868d0ad6179c2b686851151241e2a688a98df624843be8d8722691c6e07280b88963337c00041518d0a1a340a886ff176e1da4ab741519a6a14942b685710962054c96a81510e3603ec11981811b72158c08d86f505c64aa48c8895b25a22afa38dc4b125aa054438d85250bf21a6c2b6857105fe064c48387490dea14dc55582e32552464409e801b065e2ed468e88a8920f054438d84b125aa1494472c56d0ae22aac17192a9232204f466b890700b21a3434286fb1a6a000401c856d0ade41ec472881908ee4d549ac8d0d19a6250c68441518e3612c469a85250ada15c40c5817f0ac61bd455582e3022e4aa40a8800f25a2464402c8abf827a342a555c5f90d36271617f805a920f34b40fa8d408963149434686990d2615ac34289c5191a33ec88687490036241c1098e0f13660bac0cb818d09ee14dc7b884b11a920cc419d800106b635bc9648a5c920f44343a7869b0ad6415c0cb85371a922ad455f8aab23d20c3c48389e89a9324e46424cfb8a4a271437a8cce938b33dc69a85250ada15c44e28cfb03be01646a489b32552003c66b81831a15352667d89c5221a1d3c000835b03063bf46a44cd199a2332a6a4cd5b00ca321469b4cfb938a44343a4874f0a4a17e434d82ff19f634de34d8d07a0ae016a67dc9b31a0d271637a85630306149437a800119f636a2472cd35000200e4472413d938a04f2685c00100724d646874c8d9a6a00046868d0b191a32e2472d44911ca343269ac001072a0e5c6cb4d0780360cbc68e8d0699ef4be49814c8d801631e2472c00100721d9ca2490f51b2e33dc4728c8c9a3300046d18d991996002c6474ccf800236a41cb80011b52367c667800b1929341e0008d6d19824b3467840c981923272681ccfd18f234e468943638ab21bec1b186fe976b256c66b8bb4827b343409e8cd2976b0164000835b25be00e49b68d9723e62ed266bc049008e335a67cc06b00ca112a66dc61b24f912ae2558d030276334a255c139028a336a250c6db0c06128483644a99bae50f21c4c4a90942245a101c20309550b5638a82f707110b3e16a82ce99bf0e341cb8d8a878718741e144a7894e360445641bf83f602b205ac0b51f0a3d9c7a78fd51d62389c7e680c9037d33167cb8e231f26369c76d49d18bda2742532c79908dd1ba63748a64996700046658cf9259a368a24cc499198929966e38a65027a38fa5d9ccb317663fdc1cc8fe099670e6c1ca839d1fc92ed69ae9469072e3f8a5d9c397073e3f8a5d8cbb3176a0f5c5d84c878992131c03f4c7d8b6a0d82587c52d1b051b167278b0e8c6301d466f42d98d8a18c416c4c6fa1962a62306c6190c190dae35885c506d526be0268053135d319e5978c5303b62eba576c24715d9) (ReplayFast.packedGroup 6 0x437c86140e98d521a02064c6b3182d02ce30481c2815f03fc6bf409d8d5615ea02cc985165101260a38890808700dc2d8403d8bb2175a012c6a919a9006e0fc82de801f0c6c844400b8d52331a003c2310ba900062fb800b00020d6c01285e700360194035800f000e155401e85af0e7226ba01ec00f000e00942aa801b0016013c035856b030a35ec23b8ce51996534413d8285122634a2012c025001e002c032806b000e1a3434c8d7b0e725522012c01b00020d6c77e800b001e014c0278007098a25ac29f87928037003c005805300a2013c003869b0ad615b40c380250dee1bcc4c68f1d122632fc491892912221ec4106890c801f002c00388cd001e002c3ea8053009e001c000835b0aa215642a28efd0035003e005800700020d6c2fc869b0bce0094390803d19fe06140bd800e807b013c02987d511e9009634280070bf21a6c2f3817d030e1c74007c2ff0d36002c03485710ad6003a00dc29712d5002e00d8007110e002a00dc007001603a401e801b176e4c2c330401b8086001c00580e903ba002c003815701d2093c00d80248087002c003868d0d0a1bec0e286fe807b006c00580070d1a1a142a183628037006c00381870d363c74642803d0016010c02d84bf0a060bd2021c01b000e061c34d8f1d016500f600d80070016153c5db866100f2498a00dc0070016153c5ac400b808655a4003801b008623e401e800b0bce1c8c642869b052a00041ad856b1ac236bc694956704fe2d445c440438016010c01ec00b015e006a005cc85000e006c0ac854b21b2001c0c489f3030e00041ad85ef0d3615ac2f38571007a3c740e98cbf00921bcc3368d1b0686002c9628b5e8093001c0c38189007a179c34d8f1d0d0a1c7402d403d8dee1be410a809c80371a34342801b0dfe2edc01e8769008735841a18d4e807b1a6c00d8007030e3c74342868d0dfe15445db8c8500b612fcac082c90349009610a803c8037006c64285e70e46238a00dc00700360624642818702fa154437a869b042a415c02d82ed09fa1a3434988c307ce042c20c401b8d1a1a1437d821b0bce1c74003869b0ad615c40c38c85001f073c68340078d3600940248115004a012400380c90de6003c028813d00a625b400080390086013c02c84ab0ece1e2ca00898d00a60144027869b0ad615b4ab48299197e24444918929085624346b18ca91999003e00d8049001d006e00381510092009434d81810316077c14a8915042226fc06e8c87266e006a09ec13d040e07ec698413d9ac607e469f401b804a17e434d82ff25ae0094024921b01921d1c197813d0035077e012816b02a206045554151804a05440b5c4bf04a505460128049190a55a434d829900b504f668e8d0481930094346868500921bf43be80070192013438f4115aad20a52059c6850bce1c7405940c9804a1a1402485e70e3a1a6cab482950167321402d40498092001c057c6f71b61012602480070dee1be496a818b01390126012856b0ae21a6c0a885e7004a00041ad85f700924a74874404980923034012409d800215ac6da8c951a7234b2024c049004a179c10b800106b617dc94e825080930094003815b2262179c34286f70e3a1be4024818d013a151c0b59562813b179c2f7866904a5012610b87c9280a0074641403d80020d6c2b58d4f1b5e34a4ab38eb6804b001c01286f72add009601e8d148017357c6a286471ac5001e003800a801f343c1a28d60801755bc0038bb70d0a1a343b486fe800f15ac00592d5000e003c0bf8049004a4432024c0490dea36c2024c00b0302003e003800b25aa00041ad856b00921bd4059800f19fa5644ac189e8801f003c024800701660d1c6a740499b62003e005800703164b5400786f50ad60092007c00b000e062c96a85f90d360bfc0a9868d0bce1a1437d871d0efa02746aa8d410092003c08b805a809301240008039009e014c09e84b1068e33b463c83590ee900960f180b30229003e12780df137d001e00592d502a60094000835b0ad615b42b8856f000e03eca09827b05c64aa40078efd257605fc4b48031010236646948c8f1a7a0f64057400f80160604003c00700164b54000856b001e1bd40ef837f03c64b4c69c80c883bf003c37a80070016077c3a6856b25aa078c1a382531a35077e00592d5000e003c37a81df03c700042b58d0283bf0094003800b001e4b5437a800106b617dc2f383ff0ad62aac174811712d226fc1a391e71a35003e00392ab0bce1a1438e800b25aa2392003c00703be343a003cd3500164b540128001007215ac003800f0dea077c95d8da31a5236bc0a382010aea268c9ac41df8316002a064cd270a5a3492007c00b031636c2005c0c9032e078c37a8215004a002c00780c903c6077c95e82190bce1c8c69b42198bee17e434d8171190a0be410c804d0e6a2f6210ccd3b0a4636b20f1cdb10193032410c800b0d1a1a140f140c984321bd4064800f030600041ad856b042a339a10ccd150193032400580b3001e032437a8215043105ae2fb85710ade141478489af02d508660c1856b022b0d1c68d40c98d1a1a1437d800b0efa00f61a38d54801f0644000869b0ad6179c342800f0e3a1bd410a9057007a343465c8d13113a33f201ec00f0bce1a1438e86f5042a1a4c005868d097e086434c8503031a00945f7807d196a)) (q (ReplayFast.packedGroup 6 0x13dc36791ab22160d741c493ed04ee409c28b81a887130c445b1435da3561b3c885850709fe0e241d083a706ba51121d3c5070f7e45721d0c50722e2322a1c4d1ab09ee23ea10dc74b087a0e22104c31313b100f6037850104362a8c10d850114d2086c2808a330a02086c19086c1011a190427f8751074e00f435987bb074210f410485610a0e296489785dd0c5e318c4e087ee807b1d441908641087a08242b0850714b21b04897803d0bba24cc49787ef17110e9e10d82e789ee1404541421b811a086c3a882e5887a158210dc2e50a6a141c046875109ee13fc173833512ba0e9c2b386a50fa6086c30a861315a5086e3e590bb0435159ea2a8c671ed511cea039130874f307c5cf8b1d183a1f4c8c1435d86220c4c56089e90d662ce2172c535011a1d4417282e78f7616dc38386b30ce21c0ca03934485cb141c27b850121d613fc28b82e522e2296c5d3915c85cb0b941898ad085cb27e430983b905ca1d7c0d442e5974222bc614421b8d822eb20d4c31315b903de35287b2811b01bc28084f7011a2a0c04684f7150206a42a6853701ee023427b84ff14be293c352914110ce40549e48a290d9e086c9e48a2913fa0c8ca4c86bf0f7e10fc592863d230e2ba20d4c08d09ee2a0407b808d0351086e1838a3c835318ac27b84ff14be293c8a08867202a49ec51491ab11f503de04684f71509023627b850109fe086c29b854d05ca0e9ca0682e70c9e43ac292866d2282219c80a85bd011a10fca478c76811b450443790d50ff2219c4369087291e163c4db88091926184c1dc86a508a2159c35e937910ba0c1c04681a901ee058c00a87a306ba440c236847329d6050c26045bda7920c1c51043a789fe14041d38a590a0213dc10d85370a9a0b941d38a6921d60ee454f862b0c122bac53b85bd140a0c8c21f87bf1536159c81089ee8b7b114410c8a3310f221dc3e890b11ee6057460a8a1d0d5a462c5658ce115350e9e172821b0a9a14dc27b850121d613fc23383a7291e421c8a0815d10ce40542de8a75182a286c2e88a31087e1a1450145bda282219c80a886d210e057430983b9291e1a94228862b0c9216f46eb90a10b4227ec340843f0d0b1efca4c46818626278a2ded14110ce4054437883b0b7a4f2451791b70b4216d46978a2c8c9340542b386bd21724de442e8317043a50aa2ded3c9144d119e18989e0887f18f48b19281070e52a422e898885cb4f3410dc4ff0a02086c2de82e514b214945348a9f148e18ac3048305087e46ac02d443f948e0c74198821914663c647e88d7310f621dc3608265028e1fe485893d31ee6119c96391c885cb0b94173c307146d0b96336843f0c9e450443791710a0e158420f881b0c2618ac32485a10e060b9c1728d46887f184c3278681291e4504283886f10ce15843fc881b202a107c9c4835f087e19b61838a448c9f0c1c51c45bd84361404a2f8aa2887316d4a45421b89fe1404336821b087229641d3ca4b14ae27dc352948f0c560c8c12583a7149a4284a388a54887313dc28083b9087216f4283856114d22a7c0f18a05083e1824a3a884f109a1fdc80a83db29320d7c3df9463152916f65348a9f140a21ac191882510fa546a21cc6130d02141c2b0841f08724504437881b2a8618ac6eb864c8873184c53394bf13f20c8ca3a8cb7128d086e33684ff0a02086c52c8a4b14ae288c190864e843719b427b85010d0a141c2b0841f0872086c54f887b0c56182440d8b050c9910e628385610c26107c28783b90872421c8a0815d10de219c8d087f9103640541ed835f087e28c42e88a1a887f532c2d093c9144e28b435886968873299c52e8a250d9a0c8421f84390b7a45a43538a0e8d0345c434046858cda1404342886b104a21f410d85010cda45c4342ca690d03042c533466d89fe296c53585010cda141c2b0841f1546184c8a0886f10362a84a3a8a068cdb29ac2809171154519863668ac7072d193e35291691445191e31594fe8c07380459646019232379a2fcc1bb001500f6356832104be114401e912e8bef29cc2efcdeb0bbd17be3048617160d179e12587de8713146c2b0400180020e22250c00109410b5600082d48bb300043274499800212620f7c00103dd0b4e00082d280f7000403d45d780021b8a2d8c001267116be0008ae48af700045064575800228222b8c0010c0515be000929a81fb000407e456d800230e22b5c001152113d6000933a802700040094133800204ca0a6c00102990a76000829c812b000404a44f18002327a258c001115912ae00087b8894f00044af449f80024dc220dc00108351256000941e88570004a7a4419800252d2203c00127010f9e000905c874700049c643978002245a1bfc00126690d8e0008406820f0004083428f80020a3a15cc00105710a2e000828a86b3000492542f5800246e2176c00124a50b7e000903685930004873409b8002026a158c00120e50a66000849e852f000424a427f80021802127c0010d3d08ce30a861315b5086e54f862b043349ec5194215842a219c80a950914d90856a6083110d4a2d8a108c5ed0bea19a2049c0010e22024a106d49924f62c520f1ca770a1e2a0a0efc26905a10776000826b253624720e2c6890d21070e5d3909282a318cc5d1413d95e219c200dc13b0035003e316800e822b0e5c377410b90e6) (ReplayFast.packedGroup 6 0x41bc1348b0111c5051e0a38de7019a067c3d5910312863e5c3d390ff0822218215ec7410f4d081e13d82850e023d22101c20103f63d247ae82b5217d07b61c784111f2d06ae7be81f30406081c6c481ab03da0b147d8859122950ace06a840d1f3d05166ac8147028a04e409f8fa71efa3aac738919101f24cdc15e82b30d06124412743a983063eb21d3c33f0743500c46840959ab203941f583a9012a18649d2438582ee480a193cd751cf9092610f82490c89082e3598c2116020c5c10543018c361d148d8406f862201bc50f42f9898a1d4417c832706010d76aac867086b30d7c307856510d6232489e95151046208410087f911c22024117894111d61f32193c7032ab21d4417c843d0ce10c063a8843d0cf90be628b85c905f2172c70c94fc85f316842b484c501ae07fc46985071132227c45288c91155035e27f82f901ae17242e584430ea2158c8638e1885f30be406b85cb218e02dc4dc42f981ae17043a884ff121d07de071927681af1d4486240618922123c22d845d08b2123434a84c70d9a13240fb84c508ee104c2f585ff077e1c7447f85051ff63eb47f88fe91d8a166c4dd80d7086200e43f587e121ea0be40f98061026e04ec73f8fc105d24f9a17cc4c9098e399456f93011be50b9602e819e859b02240b142c98d1e32aa15bc57104d235a213ace1b054a381a12bc63f241a54f4276424586b2441a073c2450cb2039c6b24245a0d6150c4c08668847736cc27a421b807a157210ad0fb117507fe0278fea83d71abc3a186c909de44dc165904b14f629442f28d67150d07660aa89b519b90676366849480ab1ff402a4161a8ca014c1c2405580aa2942047c30f13d101560b08055023a293428685250d7e023c0f5909510f2204443d90830c561c948a385e10a46292c8228d7906ee107c20a89f7017609120cdc1d90029058602a8a4f023b535427e85ed11d1023e02a81eb149a12fc177897318e62ffc3fe8c070d7e143c395887d0ec221dc85888791022114c26a84d317ee0ef425d903104ae4114297819d01ea0e3c0b1842d10061e9202ac08f00aa04720afc579036a46a208ec4bf060a2b6202ac08f023a01541828ad080ab085402a815f0e9e536a0afc30515a9015652685a10d7e07ac84a88791022085413d850d208a0ddc182823b149a1afc286909510f2204412b84bb10ee42c4404887b21062b4c3ec816102be21041dd8d792062086c214819b13d244a4553835b03fe003c21180bd102a076402a87828477168427e83e311ae17944f493a10b462b5a08eca4d0d7e07ac84a8877216221e4408887b1036023c10a870b0fe22b4422787fd15aa143412b811d047613f446b8b1b13d22b0c2b286a92a2d08ee3f88ad5149a2b4c42085d328f22a9a10dc8791022143435f8257089e202443b870b0aca1aa442d826517ad08561818bd2811f07ac5268b170c66253c35f821516921ff425f8bc1178a2f2422784bb0a1a542c125887b10f221dc43e908310362044858876104ae422c10d84fd0a6235e45e1819d03360e3c4ba84d3011e03d42f085d302c6090ca3c87a1177d086e08e8bc10e16235c5e38ac916361594354815128fa2e5210ac30f1591082e0ae87d883d70c8c4fb41a9811a1572085c23b1f1103de35f8ceb0a1e114c24440dd8db248b2060c32313ad00a60608029011a133426285330a9213dc06e83cf01ee042c0d48f3306220cec5098a1f0c8e283a0d4c3111426287c2878a1082170f3c0d440f784e21c5436786b305c61cfc07b84f505a246a40c0820f136a1c149de40dd818200a404685490a66131426684ff09ee07ac06e801914360c2c52240dd841655f40858a5d2752219c80a8a5d01ba31da105c3330c222a841058fd8821708540858c8a83d746cc99b91a924b6365417182690d661b3c17284f506660b440f5912484170adc53a40f78e2a0b8c13886cf0d661cfc10d8cdd09ea1c142be40dda91e1afc4fe9095064e28f2060c4f70052023426282c90032082c06e84ff01822a1452d8a6b210e05748d0944e818303dc06040dd89fe28d431580dd04e90b26014808d09ee131403781a994ce2a040d48aa0856f143c540427597362e7c3c88b9c841701bc014808d098a13dc27f820b28be030435280dd25ce45a2105caa111ee2a040d4d48f14e90376514948f144d030652e8a4b0216297a014c751005216dc06080dd251a17b4105827103521c0c90482f884171d4401485b701821cfc55a41a9805216dc3a880c101ba19c494684ad0a66132c2668d6b273d03763a885470892111c4ac8702818300a438385b70ea200f42998547251a19c4a94939e805300a40d48533099a132c26285470ea213dc15b82cd041618e41ae82c901ba17ac0608ee32a4d082e13886cf04ea218c10594ac84eb09c436785e304ea0c0416785ed0bea13d4376866887131b3c35984f516350b369c38333059a0d7631c8e54859b1b3c06e81f72a52256434482cc85cb1b3c35984f524b50ade36785e30ce21bb437c84f5056e09c417a82d119d22be215bc6cf0bc619c437684f50df2172c9c383330c4509de8b08a18843709c436786b305c619dc27a82d0805306a429984cd099613142a38751043618e472a80dd1d3a03045e68029267e549a10dc1a90a8e1d4433886f90a664e1c19a82b68353086c01e875105ca))) (q (q (ReplayFast.packedGroup 6 0x5540a28199083e108421280ed01b6299c4be807e80bb000c0048fa7002201747cf8fad14c214ac7d781251d5603d40c58de700be0f4421283d914ce3e4c33885c128ed017e3508a4b0ee6140c3cf8a69060e32aa02ec0091f4e05540ae8011007610347d7924114c234848158a6b0a16297a001c0091f4e0514738803501e6025c83b87890f1e1e7c0018faf0eaa14ac7118f9f009a037c1d7840b1f2e4bd46f3808507fa05941e88509009648a403f814f1d55000e0cc8e7101e6025c3c490ff0f2a1e7c3c7803500123e9c02e8f9f00be025400180850112379c71180d9009a07b43b688d1067e07cc0ad820300fe0ecc7d8409580123e9c0a2801102c6059426880bd1c4610447cb83ad012a060c75588c7111a0b1c8fa81aa812b0b7418c8f7d1f12080c37c8fb080bf00247d38477092e48a475540099f5a050473881011db604f400480d50332356402f92b1259a063413d82851f263d2404a83f506e63e7c358838509623aaa02fc101028206642968f9f00be02540c6405f82023b6c0a08e710012035425c94f100bd04061d4813d028206640cb8009028239c40a38f9f0202081c1f28152828f002429688d12806051c75542078012137c0a08e7109720044080815304f60e84755922929e20fa4991837282a7050473894d107423aaa080c47702023aac204847f1f2d05060a08fad028a066400881530316379c9638325040e0a3419f4207a58e0c3c50a41538a5a3e7c0cc818b02a60cfc6f388d1040e0a34755832501ea4bc44f08777097629920a9c18b1bce23440a28199067e054c1038eab01ea0a741778cab0f461e943cc8779023e4bc414f88db06490a760c5805b0a06412ca3f88971f260c9457d8b32836743d43d081b2840f03e49b741b3819a0b2206ac0c70566388a02fc009012e1e2487f805d881a10b2004c00908ee3ebc23e8eab266e11e47cb85290972066402e8de705763b6c080833e80bb3ebc2948145001211dc23c8f9700ba067c3d4878b08fa3aac99b8e7109720ea476d809729e221247d6405d81aa031c7cf80498816388a004cfaf0a5205140048f970722012426080d5019a204c7cf8de70fd202542188f9280133ebc2948fad028a066414e81b31d5600241d38eda801300445378145053a06cc75584a3040e39c425c80f30576379c004805d01aa443c7cf809529e1002625c801114de051414e81b31d56128c10382bb1bce39c4079804920ee017ca78800926a50aee73880f3028a033483a907707a24d4ca784207802235648c881810b2a0b7c2d88edb1d4628fa0d9c1b3040d0a763ce8795100a1e9c17284c084bf53443cb830f2559081e4298e70830704e4903417782ee0e947cb417781120ebc1d58f9f1f264ed41a68756829b388c204920302ee3e7a0a4c47d0a4e360a0a0cedb03023eb2004c3d107de0fd40c58f9f1f2653c473880d523fe0022025c04b03e601d403e8011015a41ec7d88391071a0e3c7d38f931f3e51dc2e1844a827b066419f40958022408c31c809481df3ec4008839d07320e4c7cf8f931f2e408c1a8813c81b703340f98d9c817f02ac75580f501e2108c76d40ab81560fac76d40ab8022036c05f8b19088e39c46ac956d029a3df40a080c31c46480c3c1878d015502fe00880db1c4602fc7c4814b1ee204ac0d28edb01de030c04492030f021e841b740bf9f12111c738814b0022069406180e11bce020c1f58edb01e60bc419b81631efa1e9415d8785017e3d7209fc7d328a900467d6850100223c042a7854b02fa06240c38fa71bce39c40528143013102ae6ac942f124a0a147be829d1e91026676d80f31bce02643c6942f124a09ec7be805b248e081a04cc7770f460b22008c52501563b6c0c181811bce39c400886251c4500460558edb03320044755809923e2470415f867c8157051428084f709fe149409f92c71bce062c7388de713c227944f789df242245048b88e2310de02ac3fc83dc827f057428080111d56013c09f8e710b2a03e40a49191266e0ef483f413f89fe097c0a28525027e4ac212fc0cd018e379c9088e22827f03cc0cf87a70f3e04fc6f392111c460c24166413f821a05740cc9422815704fc3ad4011879e3eb40558f9f0a8e3e9c29a8faf08fa3c0409c8525036639c40788d7d0f2a1e9c0cf805d002106ce0c0818b0c023b6a055c1b31f5a062c6f381b3079e3c0406a81391f5a14940cf87a70f521e5487a82db269e02ac7c983d126a63e5c1ca8faf1142097a1cacfad030214cc76d87591f4d0b6e7d6808504bf060476d41b3879e3c0406a8fad027214946ab8d531ce203c40d98de7033e41dc3d387a921fe1e543c592c125fa23c4227829f0d8e097c356867f100e4d04711804d007a12e4236839507b21dfa0d9ce7101e20f3c78080d51f5a14946ab8d5309123e9c2998faf091a06cc95887a721ee228498c907721fe12042428f9704be1ab41d2867f100e11b43d681f305b63df40ad8e65085912362378fac89130f3c780841f1f5a149425c8561070a11be0c18eda870b03540d987a721ee43fc23f83851f2d0f3e1e783eb1db603d47d685390a963ebc7d3847d08de1e5c87a87a1088e39c424481891bcd122607a80a5010a4bbc0b1830929a1111e0c38fac885b480c711438588220e14711442382f239c21f5c17d1f590f3e2a78fac877b) (ReplayFast.packedGroup 6 0x14470d80371c2e003448940399c56013c70388f10f121fa40298e2d069a0e340278e07003638940288e1b06f24cac01c8e3c806f08dc644400d809e381c01080690ae6003402e4035804201a401a805d006a013c703813900a638b40288e1b00ce01a401b81f5009238ac02594011bf200443c78dc3075a38c2025c0511c3600d40278e071b7e08dc644805e8093014470d81f5006e013c703813900a638b402b838d009236fc05082370ece322487a8df91c724bc40c08e0a809301246fc8035280101260288e1b03ea00dc0278e070272014c716806700ca01a403580110f1e38341d680491c6100d6033806500d201ac01a80a11cc23834024c3ef1c7100d613d804f1c0e012c6fc88f10f1e1f9401a8139003638940298e2d00a2386c01181bf1c7a020c70b922f1c5602242b9804906c902260108069039d020e13d804f1c0e012c6fc88f10f1e1edc01a813900a638b40288e1b00ce01a402b81f5034e24d40e083ad20f636fc2b98e31071a4e64715404b84f6013c7038139003638940298e2d00a2386c011806b051a385c02580831b7e08dc49a85d50f6a0e343bb8e2b245602c2041c18b1c71012e06988d50005006e028804f1c0e09d400d80830112012c6fc40898112025e0c38e3881130d14709401b8036020e13d802100d250046fc828300bb073470b401b80ba020c0278e0700a2386c02e80890fae006a044c0531c5a38c41c78051009e09d44428e07090638ec23f8e351c3607e409d8057075a41ec709853f127e10a42138945054624f2041ce3100a638b4027805105ae381c2418e3b08fe38d470d81f902761b3c00d82d10fae09a444183ad1c2614fc466405fa80237e202ec0531c5a013c703847f1c6a01ac033847709061dbc71d404ba3b6048a01cc47f0071012623480398df238d2008c28511e1003611b828500190026187831113dd000e7d680031e0202ac75580091f4e004423f8f9700923ebc0be8edb009600e43c0404b8822053201cc0031e0206246f3817d1db600e473880bf00123e9c3c587a102220c0c6554011807239c40018f01017e02ac755801110a653443cb8fad02fa43d43c587a103123b6c6f3892519563df418488c3194e388a024c0391ce200247d380031e0202ac755801108fa214c3cb8fad0f1605f476d892502923df45ac8f9e8073000c2238f008013000c78081590022498c7d680031e0206246f3817d1db6061c73880091efa24943c787790f121e7c05f80a5059100260018f011f5a06240be80ab1d5600440c38e71026e05648289263268e030c7cf80992096140c165904728ee4e7c23b84931989000e09e80491f3e00e46f380cd00063b6c0a280111f5a060473880971d56002426f8faf0a56067c0b884fd0f5228fc546878b061623c2004c13d1f5a025c75580091f4e000c76d81811ce2056c0248f9f0072379c06681450022012c295819f057a25f42638a8b003234ea025c13d1f5a025c75580091f4e000c76d81811ce2056c01c8de7019a05140088faf00be012c02e8019033e131c15e405f827a00247d386f91f62025c75580031db6060473880391bce033401981450022148c23b849310a63e5c3cd80ad0406234202ec13d1f5a025c75580091f4e000c76d81811ce201247cf80391bce05140258425003211dc02f404b809204f47d680091f4e3ebc37c86711f62025c75580031db606047388d571aa6299c5408451234a20840258477092653447cb8599050e09f454c858910b9012e02486711f6204f404b8eab008e00247d3815b0072379c06681450022133c92083ab074a0e043728f93153252bc021837d1e920ad4933404983320cfc02480971d55012602580031db63eb40c08e710072379c0a2805d1f5e017c2418f97243a012202fc0f1024253443cb830f234d017602580391bce1034150404b80123e9c0018edb1f5a060473883af0072379c0668033028a06641e8805d1c46013406f840d08163ebc7cb805f1d5603c424192c10f36012c03f815b067d017e0cc805e80bb066402e8eab00bf025c19f405d8072379c04180091f4e000c76d8fad030239c40668145002203c402e847704be048202ec3af033204b419f401382aa4c5c2079149002500e67d6846f000704f404b8eab01ea011c0048fa702b6022402f814500221be47d880ef000604b423b81210f3611d47a482131cca1f1a001c089027a00247d386f91f62000c7d683ab1f26062c738846b08ca01740048fa707563e4c01c83a51f2e0ebc7cf80971d5603d402382d700be05146ab8d5302ee369c9da833b090e1e0c40a87ed04ce4cac3e7409780123e9c6ac80c6811300247d380111ab2379c06a8155012a3aac0448f7d01b2025c26740d980123e9c1c583af07663e7c6918fb0811335640048fa701aa025475580f51bce051406c807d07160ebc1d980891f3e3ec408f9361040207ec14f8f4924ce3d7206cc0091f4e004404b812c81ab05740cc818c818f053c37286f1047610ac24884aa812f03d40a2847701120482001c00300bf03340638de700bb4bd471140039f5a000c0c58d5900123e9c00180951d5603d46f3808900ba017a04ac155266e464407c907f20de12442b8405d80123e9c0018155002201749608f9f08ee06f2044c1b30f2d01766f3889f11360044530805d1c46015c0048fa70006)) (q (ReplayFast.packedGroup 6 0x7e00e80f1086600cc0358067003e0184056811b11be0074078855900ad0186010802300a322ec44f948f114900ce00e80f10a8214ec29a8126804300740359426803b0084078803300ce0084062801f023601ac032801d032a326c05c40219176008418888928043018407280211a3a008a010c02101ca03c4032806901fe014432a825a80a317cc2f880230e4a03c40298051009a03842ec86350ca20cbc7e38f6b1fb6042c2c5890481c3008c392875301c2000a07fc0e5004603fc4b08313119d03fe07f8307121503fe11283071a3a014c028896112162524132872910f621e484187d101da464c09040ed8c66090c1a182ac8043039400e80210459039603580230e4a09ac03093ea818b031407840e1918a049447340c58d6e4e141f1865b19f102b66a183e280d703c403580ad0a7614d42a081270a2e228a056c06b0a0e0574011872500a202b445280e11162432c43b8765216222ec26b86af077203fa056c171112a0c14445406b80462364011872500d622940b880c5066602b2062c0f109ee13ec27289af19f102b6029804f1fa63ac47e28483205a228a035c15d004601ac01b87d9113d01ae029804f00d64e74451406b804603c4421862b087a22ca019c503097e33e2011c11f0066008c3a487470e2203c4032804d00d201ac22580ad07a218fc39a888f04b20b4c459889504960c6c6ed921d1c39008e01980c50e8e0394029801f00460134056891f0e621484231839681cb1d0c0048892818b4f34019c033023e0314072810113960c4c47340e5887a03c2062c5010a360a42030c6cf01c9015e6a187208067047c09480f100ce014c00f8023009a433448f8033086a1414aa684630c3646c438886af00c2015c0f482b9070500ce029804d123e433431f81290da21c440788065003e008c035844b17de02b41f0850307d20fb4283954d08c609fc0198711003e00843648a190d621cf417981c50b0e0ae4144827880675534078806500d6112c1e8805300a201a42e68137006626a407688b7137900ceaa68033134e263c09689a48067228c026800d01e2107c029804f177600cc06293670eee04444cd8983067a40f2088c05300a2013c64b89eb116e044408a85a7274504deaa6805300a226b44e18999131612ec45b412d8b460442094c129219a228a094c4772a9a049e029804f0ef503e6365859c81e303c407c812702030194034825b0201049e032806904b6239c0018125848e2422090c90b1386076c4a4411180a601440278ff3116e11fc4f54101918a000a072c051009e039207cc0f1009a014c31c88d5196103c60788313111503c607880f911761d0c08089cf135204844ce8c9b12e6261c5c183231211040607880370e8604040884123909a5332088c6af023e4594088412189fa13e208fc06700ca01a403588bc822324e4283806500a2007402680690c56096c05c88c51c3e3d546ef921d299a213480a950b2196546c1208905216e240a080c4250d5e03fe8b2889881f303c449c874d0e8e262c4ea80531236270c4d680f91332431c029891b138618bc35e89772a0214744d040f98c5e014c02694cf076a0f248a389a081e324e407893cd0a7a1d3c3a888b31176181c28390cb10f6206c31780f9118a192a07cc3110e4a014c02685a10b46237407c945b00a6019419a85fd20ce085207cc02100d2248c35893d681e324e43a4874f01f203c44e185130a2e266c4c9948f130503c6029805101e103e60298051138e03c631e919281df1efc52140ed932a12ec4c340e585c6077a070d0b70a4501863648743235d015e3648743238d00ee262863d236e42dc1078061298a053c1d886ed01c200ec2c1805681c3104c2fd842a80c346dc1d990b7041e1b5c31e9441076204a4070807f0de6029437c84910d3a1a54343847700c210dc01d80e526860b2c8328505052a13c42ab40e18922345a030c68700c2105206dd1b7216e083c0ff81271a8e10fa06cc25327b6000a06acaed164d03362938fa8818f091c57140bf8d6609bc12740b1804e09bc43281c6815b013402989392a9e33e2055c425195d02961c3915881431afc5b740998a16208c43d866b09a5025e359918f18320b8438a838905c646cc38a85af01fe46a436782e10d6609c48c78c710bda08ac27a836d05a20d4c63e89b48113093401c40838322065402fc0e10349015e122849d230100de01b8b0c80971acc364871103d24e1c19682e304d21cfc8d585c905da0a5c16881d9099d00de530803703d6015a01bca61114e2a3c02f8a8b009631cc3578a7b22ca29445758a6f0d9a020c01b882510fa4f24515827115fe27fc18b94992a361efc28383b08107229c547805f1516012c6398a7b14c21abc8b28a5115d629bc60a8a15061e279a02fc4bf00ad0176283932480af5224546404b8c821c943a989ff0093092c01cc253000500de0ae81711ee629ea01ac6f90ac5003601a8e13001a062471c401b960a000a006c0351c26025c6df801b1c4a014c71680511c36013c7038067004237e401b8e17001a00e448981d1209638f42c588db283624a418889c28073008c03583711bf2013c703827b11e21e3c41480511c3600dc70b8137006a384c0298e2d00d2015c2b9857f1c7a07ec2c58393194616b400186412a2100366df800d04f600e2006c04f1c0e) (ReplayFast.packedGroup 6 0x3de2b180590ac1030e2d183c6817f12ec35f850b208a03dc40785db29b1006e129801a80b3146c02c408da66e47040c64059817e016428085370a66073427b8539011a46ac529813080b302fc17381cd0a7214cc046850109fe14d429b85070a4a145c01481dd18861afc2d985b90b6e1c1c5268c1b132e016462083750ce252145d980c306b1077628b85390052140453b81dd0a0e114c84d882510fa54d429c80290a0228120eec5390052140427f8a58809f137402741d5aaaa158c01b41d384a617dc001409d8e2602720b7c71302dd02c601780b081ab0f1406a41c78db60ada0dcc71503b906ae20d94a480f30be403c41338d2a04ca012c60f00490146028885482c700ec9404073a36e42dc1078387007612bc162863d083a41f436b8f2300e64c4a0a4c70d1355051614b851482671a1c09941438296127a098cc69002a315a081c12b0262117408184a68137026c1b14061828a1b342bb84b709e2116c05880608057165c82689b50056071c9f3411b875e15546bd40d3840a034c3e0410f875e48ca068c2e3094102a62d0885e813b116494184b10965021e135815280f313140a440158016005424d8cbb06224fe200ac00b00f2326c00a4079801613fc50f808704a64f6c0dd85731e86074c94881d500563ddc03c811b050239ba043c087159e002c6888b090e2e557406c40878016021c1818c9b1725021e177957c802b1d4c06c400b943e021c0d5808717aa114400a8a1f0772183c1af809d13e206ec2029515001620f428384b90ff60f6c5fa841f03d5027604e8afd015203442688aef1aee2f42068c5a1236e2c0c2d184bf160d027630781bb004a0c245f54087810e0272054cae71612254457e4087943e13440f6860f002a287c08783111612021c0ae80a9004a2bf428093cd198502a61af860f07720a144a0880b0ff20f6c25f87fd19b1021e47988ef06be183c1dc86ab0ae63dcc4988d5d104620840dc839f0ff220241ef83db028603443b390f50152021c25f86432ae1043e1878a1e802b005404eca1f01230c3c56d401582c6287c35585650e1a0ee40f9845119420d7c3b888c91a5e024425e80d1106a20f4212839b106220347b9894102860214087809d03ea11e423d834f0cfe0984131801513621ff44e941f583e6287c0b18451119212f435583b9012210941cd8d2f107a20340a184c10a22204a04ec35f0c0a0c54977809d0eee11ec62541f3943e13440f6c0b3062230b20b1ca1f02c607b4616867b15cd07b60b184d1016506ae0f68ada82c7058c60781ab143d07b61848bca835712fc60893c303762b6a0b1c451143e1aac2b2870d07721dc44648d2f097a024441a883d0736149c418880d1ee625040a18085021e06ac40c87a5098211ec62e816283d74f348a241ab81a2200c217414388a20d7c4a0814308d9069e5c2842516c1062616f86db089a50fc03340b3897e299c0598743035502ce0d38a5f0312309c31589e9049a1abc58f8089043e1d3c530850b016607b20c4c6af14be29ac3fe8a6103da026631583b9031202620efc3170b9d069e0ef864103d61d0c0d341eb94be07ac573824d164618b410f81f317f24e14573830f16cd07ce30285650e1a0ee442294cc83d7297c0ef81eb10f618ac40d86af0bce53340f6d165149507ae285952313f1077e3fe8a6083b329f4285803682df11640b7800c839b14e40e641d1888205020e6c5330079072e28383b11a75071e15a8870838b32d443a41c194c2316c4988c08837f18242129475109e42c4125862d077202cc84d84d70446089c22a8457002906f636d85708367015460741ab8c82069a0d4c14b24c5069e2f38038832b17d43999066832337bc01c4189877210942af404b8b8e072c91840418082012a0c1c32d03d105de3a1834082cb18a42af40db870e145c06f80db095d037e28b803b870e00ea04dc5f50bda037c04d41598a6e15342a88549029102fe29c802881131904044400d801a02fa058c00d0161025e006809682a7003410540e7801a039a0a6c00d0435052600681a8828f0034330408d801a023201ec00d007900a60068028828b00346434141801a2192097c00d025d04f6006823e813f003404f413b801a1c9a036c00d00d904e60068c80826f00341e6412d801a31ea094c00d0ab5049e0068c74824b00341b44121801a1ae208fc00d10d104560068c3682230034610410b801a3062064c00d019104060068c1481ff003460940f1801a2fea072c00d0b7503860068b54818b00345a940ad801a2d0203fc00d0ffd01ae0068b3c80d3003459a4067801a2c02032c00d15fd01860068ac680af00345384053801a2562028c00d133d013e006885880630034018404d801a01fa000c747000100ce18993c313d1008e0118fcf0a5a3f2a011c5291f910006006826b0d6609ec388883f004611dc28c927110561b4c00084a71602141c14b940721b21bec332823f030200dc027803329a20132027c3271cb1013674a852d1d7d00ce73e94d11d85008e135863723761acc30e865f077e07c438886c90e8e1c1c40b911d0af5008689184250fe9007e18989da803b1434a858c6e801b007c451801d0a2e0134078801d0042003400f852500d6014c02784af0aaa151c7738f311d223b12010c5530a8207fa00fc021003a008c00f850100a1)))) (q (q (q (ReplayFast.packedGroup 6 0x290c18680dd866a0442065d4710fe102f63fe86af017a02ec19180dd019621fa06ec62b24f62e9484a40cb8fe2168419187631072075c61240bd81121c943fe86af07ae0c8c2b2824d0c1618ac0e18ba710f621e443f90210ff2018c40487dd01de0c3c18281b5148602ec5bf826b1fbe0a5416b86f7069606648b2811d03d6015462380e914c102ee126862b299a0382045c1ab01421fc42d5862b2922087c1eb83230e160a7c05e80dd10f602ec0319083252620e4a8c80cb011603bc0db81e081df1abc1ea80e1a2ca015206ec323212a0c1407740bb8c56524420f87f10b421ff4357870f043e0f5c191887b21060c3ca8c80bb060a290c138810b08320bfc059815d028a516c5bf87d916ed02f605087f10b4246dc36780a10fe2168419180bd01ba425435f8c2520ca46a455c40dd8646182c43d863d049102f636780a10fe21684357870f0646182c2b68271017a21ec8418249107217942fa81d70e460bfc07c84e3020e472a05ec0a10fe2168439287fd0646546c2838c2528ca0794832931f03ce46a41878b69023e05d41e480e081431c943fe81ab07ae0c8c3058851109a1f9c80a87c5060a0c3c84a951b107219d435f850703ae028407783b101ba16842bc81b523522da408e8b4a81430c8c42687c51072075c80a90950d7e19d4315927b03560c3c18288510fce022430580a10646213480a90950d7618ac93d81ab061e0c141eb87250386290c5a2833500fd028661290b70b421bd45a18b970af209ac618402b83560f5c191860b0c560c14050802b28ea213480a87c524f6083441c8bb90d7e075c85b8baa805706ac18280a101121c94320875307ae0c8c126860b083e02f41e386c10d7e2ee40158baa817b0c1405080890e4a19043a9852503da06ac12983d70646093431580bd10f6086205ec5a9043e18ac385908325265464065808b017a1e0c3c387ed0fe6512c1e883b707a60dec7ca829b1f1d028632080890e4a1d4c0d583d70142036c54d40a183560f5c191824d0c16028407d85a1104e0c3c1e388510cea1afc3f3815f16dd03ee06e80fa8143075c832815123520c3c05040fb94861c541878b8d0d662c6ca2d814f01f506ae0a983131529054e18281ab02a64e140ea8bc682a70f440d581530ffa1c3c126862b03aa2f945e794cd1732213c5ed90b1083606f45f0844d298d07560a981ab05c21ff4320811d04a607648d982e3163615b404b8179020a29020d5c30f142d054e3158a2d27920c8443d8877103642c4a4881530d5e07520a9c1530ffa18ac2128be514c2047462285bf1ee630d40ae810082a71abc3fe872522ca01545e38c03149606ac366826b02a62ff20ead3c910f6206c18787fd049a18ac5be94cd22ca2d6a091c62926f2048a0e5c743011106ee30f81bb26a631f20e3c62f0d7a2fa405941bb8b6a1674996908e835b52644fa419380aa2f2a0adc253029b12a400141218d8a000a08cca39060a278207dd1810d9e13d207bc2530c06000a075c11d0165038e06a800281bf1b6c24a40cf85ae0d1419c40c786720cec7814093818e2c82046c117031901660e58a7e806b06ec012402b8a2e036c1c380df293610548a1814c802701840158671019e018401580130cde187413589d105fe19cc07b81710a0a0752009c06100562744833801323562592009c06113a2419c13582ff0c6e19c42e590d70e2a1be448e8295002603aa015c059005609ac101867300c21c5401a82ff248e17b42fa85ff04560944108860d01c606b414a86f90bae03dc0ad8192806b0164015806104d604640c0817f011a024c07d85c116360cd483392a1035a0a5437c803503c503ee049806104221cfc03a409380b200ac0b880fb00c21acc38a8637224a07a49cd809305ee118c1ab827f06aa2372015d0cd0d9a01fc359826b0e2a048424c891b066a00ac17181c6809f09ac40f86b30e2a0bec17f9247023e17fc0278737049d056e02780ae82ab06048c4413184d6080c8f3405982aa18dc1358131224a000482b81f70ce6065c02c8f08826309ac82b806102620bfa0aac26b20ae01844b890670bea04c630681ac824346ac19a411b80b254ba087d19920ad02c60bc892b04263c7203ec3471e8d01d619a906680c30184036c2eb02322472030c06d05d201842e5945b0e061d1c13581fb00fa01d405893eb123a05e40f140eb9636073c19a92a080db110421d804c80c309ac1d780611e3a415c0ad821308820132030c0610d9e1b2419a80ea80c3055435980610cce01b2030c71504d6025435982b1049e03ac0aa83af021e463c0b68179030205c408d837f0932116c9c38061066a11140908b1a82370ebc9ee84cf0bb215d409886fc821f09ac0aa83af0d6608ac17b8057040e046c08784430e36064a075c155075e09ac3599067254208ac0a380eb099e11242a983290272527a075c6e50dc21b7414a80eb293d081e0aa8101099d080e10b871881d703ac93b42018d921d1c47641ff897207ee3a881410e0507e61ff854f080507d613b837483e73ea41a18fbe83db05643a941eb830204ba0f1c18102da051c09741dd89c61412011c0231e2254fc78a41cd83c62a8a0abc089156d002e0058c0a82831d440a08157034604e421e835c82831d4421e80f68263132c3a885e301ae1be43388449139a1b940a086f109e1) (ReplayFast.packedGroup 6 0x2661908ba8811f1144a63882510fa142c359861f013246c4865874d17ce2a62032c0cd003a1144032850b298e209443e808f006a0f0451690cb013203ea047c0cd00ca142c00e8b83014202440478099038e03ea048c451298e2084404882321aa1fe428587250d521ebc1af8025285a08bc3f7892d130a249a047c32114590196032800b061e023c25f8c9116d9023e25f8b90810f17a459d406580ca072c18780b280cb019430f87430595019600e861707721c341878b4701862e3c2f48b1080ab1ff436684bf18be04040ae8f7310461fe40108c5b0382190c1af822e8043187c064401d803a0c1451b401d897e002c526830f019a00740108a5b0c1637bc36686af08a2142c043805504e22cfc19086c1096a0f1c43d85a1210646dc5ae8c5916150156033806502ba077a010c4bf0d9a2d7c0438c0e803b1d0c0e9400b897e033400e80550016448c411881b011e17bc1e880210ffa0c3c5838cd928ea2aca005c0cd003a0084047809104f6015464d800a81231ad48b2809100aa448c410882307720f4430f827b08a61424386847701421c3c06580cf09761ab480780fb23160d6c5de86cf035d033e02a83b92246208c61580cb84f610942af86270c5224dc1878b02811f008413d80cd003a015406586af0e864304047830f1496030c571912307722b8421281651045023e066801d00aa008406580eb011e0c3c1818acc811f033400e80550042032c0679123011e208c40d860f03961094a3a89d6819f1abc3a190c11495032e25d85090d5e1d0c86080cb011e44f418785df0071032e36487430d5a12ec13d84530a121c3423b80a10e1e187c2c080c3035e0c3c1ad81f5201e547412e8ad70d86201a010c4bf004102ce00a8b8a8043033400e80b301f2032c0678055097614240108b5f227a412c5c340218042055a067c7fd0e861d3408981a71721032e0658743019a007402a80b30d5e03e40658cdb019e0644010c4bb0a120082067d04b0976142452b913d1525032e066801d00aa142423b80a10ffa033c92084bf019603846bd83ab076644a408586f7236217942f585232a95042e05087fd0526061c29181f281c303e423b87fd019e02cc25f80cd003a015425d850902161ff482384bf047a032c050852314821bdc37c904b23ae0fcc0ae8c60819f11dc066801d00aa142407c84bb019e0382085c10b0227015425d84530a1211dc297882f105a206c858909b10822b6c0d985db2921042e66c83051a562f2a070c0a10ffa148c794834702d63e8a067c477019a007402a850901f212ec06780a10ffa061c0be91b323420cc429192e71f9d033e05087fd0a463ffa059c50305864e1400e80b319e62e2a059c0cd270a007402a8cf3002901560508055270a02cc6798b7a8167028468891370e860c0c5f1405581660154050874d0e86315457b8c0118a2109452f912d22a2202c2ed881b292102ce25f80a101ed015664c8477014202cc25d80a120961d0c60084bf18aa109457b86170ffa2cbca3a88570ec234ec297401d819a033c35a80e122ca00740508a5f08ee01545cc84bf150103ee25f80c31531007623b84bf1932030c02a801d2052448a070c0cd08ee4e1402a80a1097e038452f94bf0f21038625f8477270a015435f850d089e2e6407d909b104a21f407040fb897e028454040cf819a033c23b8d1100aa028407d8b99016503ee23b8d1100aa12fc35f80a101c221e443b88092162448c0858c4e81c3526450140cf819e033435f80fb035a11dc050887910ee202485880e1270a12fc02a80ef2246042a070c87721621abc2868477014203845a640fb8d5e033c06686bf0a1a11dc18e872b10ee42c407d80e188a6426c07040fb8d7e143418e872b10f220243578477014203ec30d874d218246c402a810b16e903ee07d86bf0a1a0c743958879101211dc0508c4f16f24e1402a810ba25a297a07dc4770142297c5cc8055060a4e1455d40cf819a033c07cc0a1016503be4f4815317d903a60798f370225033e23b80cf19360152067c44f09761afc2868b99019e1ab41dc814904fa11c2067c0a1097e2bd42fc8c4e819b1ff401b40cb8ffa032a063c0cf018d032e823924281871b2c0dd40bd9f3603347d040bb89c204da054c7430d921f8a052c2530241028627e80a5015204740508a0b015240b43fe8037023a4e140c983e30c3628e45228a49173228ea054c11d205a0c1405280a907c61ff401b861b270a27b44f889df166e2e6408c40a9860a2764050c303014102963a182568143047418789dc80831acc0204059849a1c5c315811d014200ac35a916500b2029443d881b299a288a052c7252172542c3968bad014a23f202cd165023a1ff439280a92172546c3968058815309c4126862b10f621dc40d90b1299a02ec527850b03110286126862b0152054c35a80a122ca280485c887b103653344fb40a9849a182c35780a114021af406140a1823a028443d881b0fe251c405d40a1aa36142c4fe408ba16e02a48db402b8356087c1eb85650c1618ac320802b0ffa1abc05087f10b42022c05e80cb01d20c148db8bb114860c3c9e48b7f10f609ac470819d188d03a60d580a1011602f43f885a1236e032c3fe86af03560f5c8b28c0481971c940d580a1011602f436687f10c561abc1eb824d299a0c3c18291650196)) (q (ReplayFast.packedGroup 6 0x84002809f0dbe04b417180d280431bdc002800d05c600f4017400d8042003436f8005026e13ac09380b280431b7c002800d026e139c05d85f305d60b8c37a90d916b204b41a4809f065a53da006c021001a00be09680b2804f0fe407f8cac801b1b7c002802f0e26009c00684e3248e02ca010c00505c600840c3817d00d20cb402f4069837201a408f405f800a46240594021800a0b8c36f80a3072e169438986f7000a033c05180fd09e61b7c147839701e20bac0d2807716b2230c86c805f05c61bac215802104aa0f0c01f83750023004408c40218e261b7c002828f05d20b8c37b86f5013e1cd4010907d0169028e00280cf01e20bac5ac88c321b2017c17186df0dea118422f84e90062028c5c0894b013e034e196949c819f1514078400b80160732066c00b03d9032e00581dc8187002c78740098016002205cc00b156102be00580ae8167002c47140ad80164f52055c00b21f102a60058b04814b002c45c40a1801622d204fc00b0ea502660058a768123002c502408f801628ca045c00b150502060058a6880fb002c523405b80162a6a029c00b18ad01460058a1c808f002c282404580162962021c00b13dd00960058a9480233f347e184691ced0016005805b025a002c00281ed02e2147c08f40058016004432e8653000a1d443a386eb0dee009402d827105ea49cc17d845f013d00969098713055e0ae406f812f09c2138c26e827f015a0cca008c00b000a014c37a894b276e016a002c0530ea21bac37b86f5004a11cc045817106920bbc4bc86310e26014408f92470962414431c894b0c8213441f3896f0172062c90893a50e020204374818f17660044022804700fa010c6fe800516c901f67228e971d1a0a1442340438dd2010c74d8e991d0e024472040479bf63a044a98e82808b1ba4023804500fa3b240218ecc80fb011c04780431da601f4725408f868e3b5a03ec04708d2010c0698ed0808b011c8fe80f502ce1e8c3d2876b08ea081472f8f3d1e8211a40744011a3fa2ecc0c786e9008a023c03e8047002101f67268ecf1dc23b748f28ee4802303d40b387a30f421e34881876b0f5201f472d80111ddd01f60cf807d03fa3e947ce84bb0985023e04c8e92808b1ba4047804501333a1475e8e491d6a3b04048c0f323d501160228e2f1c122c3c7194045a43e0d1c76c4005808e01140028df71c0647ac6ff408f9c223b3c90f8e92811700940b880250c621d44828811f00d21c4c04540538016014c38987510e8e2d6402d8335018a05c409d856b011703f40c6405381161104029408b8ea21d1c005843b0ea5021e139943a80b3002c54f405580160fda01ac3351fae0c8c9ec401f8016007c56240258016016a010c0211bb608c46e94021846e08d479d401d858a04aa00dc00b1545005600587530035002e00e8c91001600544f1401d802a278400a80a113ca007400a87fd006e00844ef80c1170500869c28d1116e100764f8801581f2326c00a801d01420c1451e401d802a12fc00e80a10e8603da00ec015003a002c0508021149a1b3418780dd16ad00860058015003a02843fe8021185e1b3418780dd16e500860058015003a12fc01080a115020284315824d299a213480a93c9027e0162010c4bf014230cc62a80a10ffa313460084250c2e2ebc09f8b2f28ea21343e28c590116314a00ec0150016028400e8a85097e1ff405086cf0e2e00946178c49165600ac010830f16e5009625f80a1053e2a04050952500b100763578034802b009400a86af003a00d619580a8803b005401280350ffa007400580871876015417e4087897e1b3c357827100162a841dc842514f2281c26c806680cb0b8c8d98097030205e49ff40358ffa00dc00a84bf004a00742288b830a16531c18b882510fa432c03280350f7e430c54c4065a6ee05548d94035803a12fc0618065006a06ac5494065812206ac5c34015803a03340438065011e00540668025003a114436780a517e212fc0dd8bf30132087c4fa40a5804a019404780cd003a12fc11080a501860c0c05940a5802a114404c830f1721026630b83b90e1a09340918b8f103a319426980cb1045023e1828025003a03340438065014a023c04c40a5810e259c4b1881d13ea06fc04cc95717e5023e12680aa810f22fc5c14065804a002c387874300ca12fc18780a5037a0b8c8d887c30c3e2c6a032c4bf0e86094c0714025803a03340328617011e009404c895707721c340678bbd010e31aa067c24d153a02ae212861707721c3431481230c9a0874110821f109e42c47b9815d231e27d204cc02500ca1acc066801d0772114400587430d920c048d885e50c3e449428384d31672208c40d8c91187a30fc31480aa804b019435980a10e1e1b2c04c826b072e00943a1863b02ee457c8eb8181272a05b40b48dc902120a642cf402580ca0264135801d019a023c35980e1019e04540ae8f731042202454b8025128206d40868fde81c3002c53c4099803a0334032808f00160264070830517b9038600e80cd00ca02644c2808f0d66033cabd80e1060a2fca070c3b9084a51c461140cf8c3e10e204cc743065a436a047c00b011e033c22894c7104a21f42858b830132255c6374099930a1b2c04c40cf88a2531c412887d0a161ebc25a8a2c81330c5c04c8111236e168418e88c901dd) (ReplayFast.packedGroup 6 0x94c004873500a2368441b93ab04d60e5c97a808b0102164c099844d1bca469485f8ea909a602147ac80f50776066a006c001000a01640038425008a02e43ed85070a56007c9d583170116094c1a5850900120b5c04c8051123a008400e810103e206047ab40078002001c00b8005003e008c045800d004f00240284023811e141c0008059012218b42848099003a016c02194912132316200ec52502c60e1c85b803b00e61174257801d01860efc8bb81c48043075c85b8054803f1b2402e401780fa004e1828042800f001c03e882f1046000402c80810a5e12ec04c94a1011611448d284d302ba17841da934b0a42403403980b90202004a003c2ef0165000600f8017000201f4003830300a1007e0c180018042007c0288001008a1acc04086c90402022c094874716720092010c507270d007e1878042802f32940458129270e035c04080250a0e011446480212279004e048805100b60b64047400d82e2013c09640078e8e33d4020400386220c4c00b800d000e027c0018abd00922a92001c8c1002e0034003809f000601b438a86cf05c646cc8d491ab0e7e02541d98087099e04040b6814680070c4c006801f002e001c04f806901b203dc12986c100062cc4a82803c800f005c03488c100be004c003861d00c201b438a85af05c646cc48a8023248e040407280af014e0fea011c7150b5e05b40c0817f027a009c0d8945a800f0c4c460800d00be008c009801700d2007c030826b00ea08a411581472a760fc419a822b0452051c13586b30e2a462483881690a4600c45ef8fd905d215bc36f86f5000e0d4c4bf4023818227c2009c05f001a005c46083130026008c00f831f06422aca009c06d04d61c5436785af2366025c0658179002600d401482510cba198c03b945b099e02540648b1a8047230402f826b001a005c034831300ea0874114822b003e54ec0a3870707e2008c26d887b10f2420c3e8803315a62a9c56b8a4d03b600b4813403390ee1d7443c87d110f6420c034831310e62bcc55690e103b600b633c80ec8047008c57e8b0315b62acc1198aef1626347a006c8c10d92003431b93870e8e07a402f86b30026095407385ed231d003601c801700d2011c46080170072017c03486c9072e014c1298715005a491c8c4918f020203942f680331202472c00680af0136107439a814c801b2474174800c8067017c460802d231e17b492380e5020200e400b86b3000a01b403486c9072e014c1358715009655141b5911d009a02dc01983e9014e245404688c3082d00ce21b8070805b230401c805f000a1b24029816d02d2060448e8fdf036a42fc01680ff0c42072437a80e50e760b5439e402d862600cc2d09415005a27b2029c253032a053201cc3110626276418988c1000a007c129805302d200e43648397089a1acc0368103002e01a425480031d4e019405393dd021207c47ab82a9054a0a9c1558f851eee1c2439a86f713d202f4351806b16d50196460825300061b24034831308ee01fc39a89e504a60574188831313c227b44eb94d11276181c737884f02f251d420f89c880a700e435988c1000a01b408186c9072e005c03483132312020c080811704a6472c0298347007a0354899860280a7000c7ca8ea70e6a3ea424189e2807300dc00bc8c1002e1c9436480390e92046c856805300f601ba029c14103f6232c09c81a100a500a61718aa900c9005e460806900be028c00b8159012600a41718253013900d61748203013900a612983350581005e460806900be028c18980930052014c79882e305d20d1c01a800302621f2400b40a38ea2024c009409d9ca20d14a04409384d6068c0d08093234201d40b68169125602c42f68229006201340e785c506ce0d82049c7150b5e0b8c8d9891502f206148c78097020217b42ff80a703f101ee29e853f002501a602f88c1025a05c408f84dd009e478202fc3110411014e1e58f30802f38e400b8df2800b45f48e7806909524034002832b04a600e43648711006e014c03d933102d2094c02f93cb23de408c0cb407ba0fe034499b406988ce020202fc2712ada052c0bd8179035206940a1810524e601dc35886e700f6195c1ba813480a705f406386eb096100f62f38092800b0cac9a586d522fa1c44138856f0dea001419586c9239e09c40b6816902c23c1c16740398e92056a017d0ab0249008e57b831300a500862d081fe802302a401c400d8d3a118c9c79056800f1a748339189254201fc2f681070302029c0874005801a1c4c008802309be137407e84fb031a001428f856b01990016011851f001a1c4c008802309ba03f437b86eb0dbe001401e86e909f6137c0c692110ade0e5c01086f5019a00bc0038b0c807b1c4c25840078e260a3c136839705d20b8c13d818f065e4b9c83e803d1e3e3bd477680071de100f6a1b852d068e3e02017c6530cba07ba011c005001a0b8c37b802f023e00f402f874706624b9c011843b03a1017e0088005005e047c36f82e301a6033201ec021006d00be0b880b28023008400680050dbe1bdc017874700224efc0b7812e80231bdc37586df001a00840178747007a04b4008403d8e260ac41458459025d0046002802f0e8e0b8c19786f70dd61b7c002800d004200bc3a386f505c64b9c1758713010604bc274809d051e4f842528010805f))) (q (q (ReplayFast.packedGroup 4 0x7a01ec023005e011400b80390102023c01dc0070642000401b8b83294a022a01cc081003a009400b808f00a200d422894a1011500d600386c10e16255443b80328047007400380910056010a00ec01d0086001c04786c10642425443d90830046016c62c8090804700740218007011e1b04190824d0c160f1c2d08c25000e023c360804303ae0544048401d8086008c003808f0d82024485f801d02a100ce00383210d825234048401d803a015200ac641002900c632080cc801b035c006402f85f20032016c881001900a6345800c804700fc00640219236003200fc3a300190076383800c803718e400640198c3a0032008c4350019003e31081c9005d0036001805880130c8c04840078002006a002c01b008a0264048808b00161afca4a4001800200143a48010800b00dc00480010152001c40d8059012218b4a6680450c42420c03180430c16087c39785a1246206d411c80b3000a4874056937a8013000405480071036420c02c80910c5a009430281730c96016c2d0941503ae003c03e91b7008620e41878317015a16140284007800e00dc3a480010021001e059800100b20014003934b0132006400080590172094c0568f8309760202003c00d000200140478059000e1094022804301721b24177841f1046024405080a50022) (ReplayFast.packedGroup 3 0x145c01886210d6201e4182840100fa05ec1388066800b001c04580990002020400680370a4602fc1bb8005002a00a2006c00f001a02ca007c08100020012006c00b086613fc01382e3123a21c448a9337001e2c6a005c007011e1b040008321002e0074012856500460204354801f0132003402280110116002ca4b40118022550400b4011811e005c00e80250aca008c04086a9003e02640068045089e00d401d8050801b113c38a80070d821c2c00c803310f621e486a881110ba003401b84bb0a1a422c2458377054e008402d858d0b42006c00883bf005a101c20b401f8046005c38a80390d6609ac01e86cd00ae)) (q (ReplayFast.packedGroup 2 0x20040eb800d00fa0ccc184921500a10036006815d000a0404013400d800e0014004802f01220c8c01b808b0fb20202004c08b001201141dc800701220c8c0074009800e0024006800f8086182c00380050002002c0488015043e407c06d805a801b0014000800b0d9e001c1da804301220054044802b0866) (ReplayFast.packedGroup 1 0xc009807d001600040138171018a025a000c007000a002401780ab0002002c0218091064618cca91887b2106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27842 : (runProg 6 (evenMask 217) (s27842,get4 s27842 0) p27842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h86 h87 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27842 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R (R Z7845 u46 46) u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4932 u15 15) u79 79) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,Z5686,Z1974,Z1974⟩,⟨(R u117 Z2752 117),Z6910,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z175,(R Z3902 u86 86),Z175,Z175⟩,⟨(R u30 Z1300 30),(R (R Z5032 u15 15) u79 79),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2202,Z5986,Z2202,Z2202⟩,⟨(R u121 Z2930 121),Z7174,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4214 u87 87) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1499,(R Z5182 u86 86),Z1499,Z1499⟩,⟨(R u78 Z2390 78),Z6302,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3102 124),(R Z7433 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4567 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u103 Z1797 103),Z5399,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2607,Z6618,Z2607,Z2607⟩,⟨Z3384,Z7654,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),(R (R Z4952 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2041,(R Z5768 u106 106),Z2041,Z2041⟩,⟨(R u117 Z2785 117),(R Z6978 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4086 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1346,(R (R Z5053 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2228,Z6050,Z2228,Z2228⟩,⟨Z2946,Z7227,Z2946,Z2946⟩⟩,⟨⟨(R Z515 u15 15),Z4291,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1560 32),(R (R Z5273 u87 87) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u103 Z2444 103),Z6372,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3208 u94 94),(R Z7475 u46 46),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u78 Z797 78),Z4644,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1848 68),(R Z5472 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R Z6672 u64 64),Z2666,Z2666⟩,⟨Z3443,(R Z7678 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3797,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R (R Z4973 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u103 Z2066 103),Z5805,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2859,Z7039,Z2859,Z2859⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4120 u15 15) u79 79),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1379,(R Z5087 u86 86),Z1379,Z1379⟩,⟨(R Z2267 u60 60),Z6134,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3012 57),Z7285,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4350,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1614 32),(R Z5317 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2488,(R Z6446 u64 64),Z2488,Z2488⟩,⟨Z3263,Z7507,Z3263,Z3263⟩⟩,⟨⟨Z888,Z4703,Z888,Z888⟩,⟨(R u117 Z1903 117),(R Z5522 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2703 124),Z6733,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3505,(R (R Z7729 u46 46) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5852,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2902,Z7087,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z371 68),(R Z4173 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1423,(R (R Z5152 u86 86) u106 106),Z1423,Z1423⟩,⟨Z2326,Z6210,Z2326,Z2326⟩,⟨(R u124 Z3086 124),Z7386,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z619,Z4416,Z619,Z619⟩,⟨Z1734,Z5362,Z1734,Z1734⟩,⟨Z2505,(R Z6518 u46 46),Z2505,Z2505⟩,⟨Z3337,Z7586,Z3337,Z3337⟩⟩,⟨⟨Z941,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z941,Z941⟩,⟨Z1952,Z5560,Z1952,Z1952⟩,⟨(R u53 Z2735 53),Z6824,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,Z7803,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R Z7852 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R (R Z4937 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2008 103),Z5692,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2756 53),Z6930,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4050 u15 15) u79 79) u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1316,(R (R Z5037 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2210,Z6002,Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z7190,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4240 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1505 30),(R Z5192 u86 86),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2402,Z6322,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7441,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4582 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1815,Z5406,Z1815,Z1815⟩,⟨Z2621,Z6630,Z2621,Z2621⟩,⟨Z3412,(R Z7659 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z4958 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2050,(R Z5782 u106 106),Z2050,Z2050⟩,⟨(R u53 Z2807 53),(R Z7008 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4098 u15 15) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1358,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1358,Z1358⟩,⟨Z2234,Z6074,Z2234,Z2234⟩,⟨(R u57 Z2954 57),Z7235,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z535,Z4296,Z535,Z535⟩,⟨Z1571,(R Z5283 u87 87),Z1571,Z1571⟩,⟨Z2461,(R Z6386 u46 46),Z2461,Z2461⟩,⟨(R Z3233 u64 64),Z7480,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z828 1),Z4660,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u68 Z1857 68),Z5477,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2678,(R Z6686 u64 64),Z2678,Z2678⟩,⟨Z3470,(R Z7682 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1186,(R (R Z4978 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2076,Z5819,Z2076,Z2076⟩,⟨(R Z2880 u64 64),Z7051,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4130 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1387,(R Z5103 u86 86),Z1387,Z1387⟩,⟨(R u124 Z2278 124),Z6150,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7293,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4364,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1623 32),Z5328,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2492,Z6466,Z2492,Z2492⟩,⟨(R u124 Z3296 124),(R Z7511 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z899,Z4714,Z899,Z899⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5528,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u124 Z2709 124),(R Z6763 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3540,Z7782,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3874,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1265 121),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z5862,Z2151,Z2151⟩,⟨Z2906,Z7109,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z378 68),(R Z4182 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u124 Z1435 124),(R Z5157 u86 86),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2334,Z6226,Z2334,Z2334⟩,⟨(R u124 Z3090 124),(R Z7397 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4473 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1744,Z5382,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6570,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,Z7602,Z3352,Z3352⟩⟩,⟨⟨(R Z964 u87 87),(R (R (R Z4915 u15 15) u79 79) u86 86),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1961,Z5570,Z1961,Z1961⟩,⟨(R u117 Z2739 117),Z6830,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3642,(R (R Z7814 u46 46) u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R (R Z4943 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2021 103),Z5707,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2760 53),Z6944,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4058 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1330,(R (R Z5042 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2219,Z6018,Z2219,Z2219⟩,⟨(R u121 Z2938 121),Z7197,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4256,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5207 u87 87),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6338,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7456,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4600,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u4 Z1827 4),Z5414,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,Z6646,Z2646,Z2646⟩,⟨Z3418,Z7664,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1087 30),(R (R Z4962 u15 15) u79 79),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2056,Z5792,Z2056,Z2056⟩,⟨(R u53 Z2819 53),(R Z7026 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4104 u15 15) u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1369,(R (R Z5071 u86 86) u87 87),Z1369,Z1369⟩,⟨Z2238,Z6090,Z2238,Z2238⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7261 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z544 u79 79),Z4306,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5294 u87 87),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6406,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3243,(R (R Z7485 u46 46) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z849 65),Z4671,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1863 68),Z5488,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2692 u60 60),(R (R Z6698 u46 46) u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3488,(R Z7687 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z4995 u15 15) u79 79),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u57 Z2089 57),Z5827,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2893,Z7070,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z347 4),(R Z4141 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1391,(R (R Z5128 u86 86) u106 106),Z1391,Z1391⟩,⟨Z2295,(R Z6168 u64 64),Z2295,Z2295⟩,⟨(R u121 Z3036 121),Z7308,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4374,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1689 65),Z5334,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2496,Z6486,Z2496,Z2496⟩,⟨(R u124 Z3307 124),(R Z7556 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z914,Z4730,Z914,Z914⟩,⟨Z1924,(R Z5547 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z6794,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3575,(R Z7790 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3878,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1274 121),(R (R Z5023 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2159 u46 46),Z5954,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2910,(R Z7117 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z389 1),(R Z4186 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1450 30),(R Z5165 u86 86),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2345,Z6258,Z2345,Z2345⟩,⟨(R u124 Z3094 124),Z7414,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4494,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1762 u106 106),Z5389,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3359,(R Z7626 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z4920 u15 15) u79 79) u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1966,Z5576,Z1966,Z1966⟩,⟨(R u117 Z2743 117),(R Z6878 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3649,(R (R Z7829 u46 46) u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R (R Z4947 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2027 103),(R Z5757 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2780 117),(R Z6967 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4076 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1338,(R (R Z5047 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2223,Z6030,Z2223,Z2223⟩,⟨(R u121 Z2942 121),Z7209,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4275 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1554 32),(R Z5234 u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2433,Z6350,Z2433,Z2433⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7460 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z758,Z4616,Z758,Z758⟩,⟨(R u4 Z1834 4),Z5430,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,(R Z6658 u46 46),Z2660,Z2660⟩,⟨Z3425,Z7673,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1099,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1099,Z1099⟩,⟨(R u103 Z2061 103),Z5800,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7033 u46 46) u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4115 u15 15) u79 79),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1374,(R (R Z5078 u86 86) u106 106),Z1374,Z1374⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R Z7274 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4312,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5308 u87 87),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2484,Z6426,Z2484,Z2484⟩,⟨Z3257,Z7501,Z3257,Z3257⟩⟩,⟨⟨Z879,Z4686,Z879,Z879⟩,⟨(R u53 Z1879 53),Z5501,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2698,Z6716,Z2698,Z2698⟩,⟨Z3495,(R Z7704 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5000 u15 15) u79 79),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u121 Z2121 121),Z5839,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2898,Z7079,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z361 68),(R Z4154 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1395 32),(R Z5134 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2320 u46 46),Z6186,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z3040 121),Z7341,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4402,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1706,Z5356,Z1706,Z1706⟩,⟨Z2500,(R Z6492 u64 64),Z2500,Z2500⟩,⟨Z3321,Z7575,Z3321,Z3321⟩⟩,⟨⟨Z928,(R (R (R Z4905 u15 15) u79 79) u86 86),Z928,Z928⟩,⟨Z1937,Z5552,Z1937,Z1937⟩,⟨(R u53 Z2727 53),Z6818,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3613,(R Z7795 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3883,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1282,(R (R Z5028 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2194,Z5970,Z2194,Z2194⟩,⟨(R u57 Z2918 57),(R Z7151 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4194 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u94 94),(R Z5174 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2382,(R Z6278 u46 46),Z2382,Z2382⟩,⟨(R u124 Z3098 124),Z7428,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4512,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1787 u39 39),Z5393,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2582,Z6602,Z2582,Z2582⟩,⟨Z3376,Z7640,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1970,(R Z5671 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2748 117),(R Z6900 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3675,(R Z7837 u46 46),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R Z7848 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4933 u15 15) u79 79) u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,Z5687,Z1975,Z1975⟩,⟨Z2753,Z6911,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z176 1),Z3910,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1302,(R (R Z5034 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2207,Z5994,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7180,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4220 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5186 u86 86),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u78 Z2394 78),Z6306,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u124 Z3103 124),Z7435,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4572 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1799,Z5401,Z1799,Z1799⟩,⟨Z2608,Z6622,Z2608,Z2608⟩,⟨Z3385,Z7655,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1036 53),(R (R Z4954 u15 15) u79 79),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2042,(R Z5770 u106 106),Z2042,Z2042⟩,⟨(R u117 Z2787 117),(R Z6981 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z225,(R (R Z4088 u15 15) u79 79),Z225,Z225⟩,⟨Z1347,(R (R Z5056 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨(R u57 Z2951 57),Z7229,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z517,Z4292,Z517,Z517⟩,⟨(R u32 Z1562 32),(R (R Z5276 u87 87) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2450 u79 79),Z6374,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3209 u94 94),Z7477,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z799 78),Z4651,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1851 68),Z5473,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,(R Z6674 u46 46),Z2667,Z2667⟩,⟨Z3445,Z7679,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z1151,(R (R Z4974 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2070,Z5809,Z2070,Z2070⟩,⟨Z2865,Z7042,Z2865,Z2865⟩⟩,⟨⟨Z334,(R (R Z4122 u86 86) u87 87),Z334,Z334⟩,⟨Z1381,(R Z5090 u86 86),Z1381,Z1381⟩,⟨(R Z2268 u60 60),Z6138,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3013 57),(R Z7286 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4354,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5318,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2489,(R Z6448 u64 64),Z2489,Z2489⟩,⟨(R u124 Z3291 124),(R Z7508 u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z889,Z4704,Z889,Z889⟩,⟨(R u117 Z1905 117),Z5524,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2705,Z6734,Z2705,Z2705⟩,⟨Z3531,(R Z7772 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3866,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u57 Z1244 57),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2131 u106 106),Z5855,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2903,Z7089,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z372 68),(R Z4174 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u124 Z1424 124),(R (R Z5153 u86 86) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2328,Z6214,Z2328,Z2328⟩,⟨(R u124 Z3087 124),(R Z7387 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4417,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1735,(R Z5374 u106 106),Z1735,Z1735⟩,⟨Z2506,Z6526,Z2506,Z2506⟩,⟨Z3339,(R Z7587 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z942,(R (R (R Z4912 u15 15) u79 79) u86 86),Z942,Z942⟩,⟨Z1954,Z5565,Z1954,Z1954⟩,⟨(R u53 Z2736 53),(R Z6825 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,Z7806,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R (R Z4938 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2010 103),Z5697,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2757 53),(R Z6931 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z188 1),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1317,(R (R Z5038 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨(R u121 Z2935 121),Z7191,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z436,(R Z4248 u87 87),Z436,Z436⟩,⟨(R u30 Z1507 30),(R Z5196 u87 87),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2404,Z6326,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7442,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4584 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1818,Z5407,Z1818,Z1818⟩,⟨Z2623,Z6634,Z2623,Z2623⟩,⟨Z3413,Z7661,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R Z4959 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2052 u39 39),(R Z5785 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2808 53),(R Z7015 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4100 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1361,(R (R Z5064 u86 86) u87 87),Z1361,Z1361⟩,⟨Z2235,Z6078,Z2235,Z2235⟩,⟨(R u57 Z2955 57),(R Z7237 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4298,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1592,(R Z5285 u87 87),Z1592,Z1592⟩,⟨Z2463,Z6394,Z2463,Z2463⟩,⟨(R Z3234 u64 64),Z7481,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),Z5479,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2679,(R Z6688 u64 64),Z2679,Z2679⟩,⟨Z3471,(R Z7683 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1191 32),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2082,Z5821,Z2082,Z2082⟩,⟨(R Z2881 u64 64),Z7054,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4133 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1388,(R Z5109 u86 86),Z1388,Z1388⟩,⟨(R u124 Z2285 124),(R Z6154 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7295,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4366,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5331,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2493,Z6470,Z2493,Z2493⟩,⟨Z3298,Z7516,Z3298,Z3298⟩⟩,⟨⟨Z905,Z4716,Z905,Z905⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5531,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u124 Z2710 124),Z6779,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3543,Z7784,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2156,Z5865,Z2156,Z2156⟩,⟨Z2907,Z7110,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z379 68),(R Z4183 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 Z1436 124),(R Z5158 u86 86),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2339,(R Z6232 u64 64),Z2339,Z2339⟩,⟨(R u124 Z3091 124),Z7400,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z632 78),Z4480,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1750,Z5383,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6578,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3353,(R Z7604 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z966 u87 87),(R (R (R Z4916 u15 15) u79 79) u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1963,Z5571,Z1963,Z1963⟩,⟨(R u117 Z2740 117),(R Z6868 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3644,(R Z7817 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),(R (R Z4944 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2024 103),(R Z5754 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2761 53),(R Z6945 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4060 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1335 u94 94),(R (R Z5043 u15 15) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2220,Z6022,Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z7200,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4258,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5214 u87 87),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u103 Z2429 103),Z6342,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7457 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4604,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u4 Z1828 4),Z5417,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,(R Z6650 u64 64),Z2649,Z2649⟩,⟨Z3420,(R Z7666 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R (R Z4964 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u103 Z2058 103),Z5795,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2821 53),Z7029,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4108 u15 15) u79 79),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1370,(R (R Z5072 u86 86) u87 87),Z1370,Z1370⟩,⟨Z2239,Z6094,Z2239,Z2239⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7262,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z545 u79 79),Z4307,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5296 u87 87),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2481,Z6414,Z2481,Z2481⟩,⟨Z3246,(R Z7487 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z851 65),Z4672,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),Z5489,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2693,(R (R Z6700 u46 46) u64 64),Z2693,Z2693⟩,⟨Z3489,Z7699,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R Z4996 u15 15) u79 79),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R u57 Z2095 57),Z5831,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2894,Z7071,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z351 4),(R Z4142 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1392,(R Z5130 u86 86),Z1392,Z1392⟩,⟨(R Z2316 u46 46),Z6174,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3037 121),Z7315,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4382 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1694 65),Z5338,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2497,(R Z6489 u64 64),Z2497,Z2497⟩,⟨(R Z3314 u96 96),Z7567,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R Z915 u86 86),Z4731,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1925,(R Z5549 u106 106),Z1925,Z1925⟩,⟨(R u53 Z2724 53),Z6797,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3577,(R Z7791 u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3880,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1276 121),(R (R Z5024 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u46 46),Z5958,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2911,Z7119,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z392 1),(R Z4187 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,(R Z5167 u86 86),Z1484,Z1484⟩,⟨Z2346,Z6262,Z2346,Z2346⟩,⟨(R u124 Z3095 124),Z7423,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z644,Z4500,Z644,Z644⟩,⟨(R Z1763 u106 106),Z5390,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,(R Z6597 u64 64),Z2560,Z2560⟩,⟨Z3372,Z7634,Z3372,Z3372⟩⟩,⟨⟨Z970,(R (R (R Z4922 u15 15) u79 79) u87 87),Z970,Z970⟩,⟨Z1967,Z5583,Z1967,Z1967⟩,⟨(R u117 Z2744 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3651,(R Z7832 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R Z4948 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2028 103),(R Z5759 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2781 117),(R Z6970 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1339 u94 94),(R (R Z5049 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2224,Z6034,Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z7210,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4278,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1555 32),(R Z5254 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u103 Z2435 103),Z6354,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3205,Z7462,Z3205,Z3205⟩⟩,⟨⟨(R u32 Z777 32),Z4632,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1836 4),(R Z5444 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z6662,Z2661,Z2661⟩,⟨Z3427,(R Z7674 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R (R Z4970 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u103 Z2062 103),Z5801,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2843 117),(R Z7035 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,(R (R Z4116 u15 15) u79 79),Z281,Z281⟩,⟨Z1375,(R Z5080 u86 86),Z1375,Z1375⟩,⟨Z2243,Z6114,Z2243,Z2243⟩,⟨Z2999,(R Z7277 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z554 4),Z4314,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5309 u87 87),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2485,Z6430,Z2485,Z2485⟩,⟨Z3258,Z7503,Z3258,Z3258⟩⟩,⟨⟨Z882,Z4692,Z882,Z882⟩,⟨(R u53 Z1888 53),Z5502,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2699,Z6719,Z2699,Z2699⟩,⟨Z3498,(R Z7719 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5001 u15 15) u79 79),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u121 Z2123 121),Z5842,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2899,Z7080,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z365 68),(R Z4157 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1396,(R Z5137 u86 86),Z1396,Z1396⟩,⟨Z2321,Z6190,Z2321,Z2321⟩,⟨(R u121 Z3041 121),(R Z7342 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4404,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,Z5357,Z1712,Z1712⟩,⟨Z2501,Z6498,Z2501,Z2501⟩,⟨Z3323,Z7576,Z3323,Z3323⟩⟩,⟨⟨Z935,(R (R (R Z4906 u15 15) u79 79) u86 86),Z935,Z935⟩,⟨(R Z1945 u46 46),Z5553,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),Z6820,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3617,(R Z7796 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3884,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1288,(R (R Z5029 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2195,Z5974,Z2195,Z2195⟩,⟨(R u57 Z2921 57),(R Z7162 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4196 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u94 94),(R Z5176 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2383 78),(R Z6290 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u124 Z3099 124),(R Z7430 u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4556 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1788 u39 39),Z5396,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2585,Z6606,Z2585,Z2585⟩,⟨Z3378,Z7641,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4928 u15 15) u79 79) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,Z5675,Z1971,Z1971⟩,⟨(R u117 Z2749 117),Z6901,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3677,(R (R Z7839 u46 46) u64 64),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R (R Z7850 u46 46) u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4935 u15 15) u79 79) u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,Z5688,Z1976,Z1976⟩,⟨(R u53 Z2754 53),Z6912,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3914,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u30 Z1305 30),(R (R Z5035 u15 15) u79 79),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2208,Z5998,Z2208,Z2208⟩,⟨(R u121 Z2932 121),Z7186,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4236 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5188 u86 86),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R Z2395 u106 106),Z6314,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u124 Z3104 124),Z7438,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4573 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u103 Z1803 103),Z5402,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2610,(R Z6626 u64 64),Z2610,Z2610⟩,⟨Z3386,(R Z7656 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2044,(R Z5773 u106 106),Z2044,Z2044⟩,⟨(R Z2805 u86 86),(R Z6991 u64 64),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z228,(R (R Z4092 u15 15) u79 79),Z228,Z228⟩,⟨Z1349,(R (R Z5057 u86 86) u87 87),Z1349,Z1349⟩,⟨Z2232,Z6058,Z2232,Z2232⟩,⟨(R u57 Z2952 57),Z7232,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4294,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1566,(R Z5277 u87 87),Z1566,Z1566⟩,⟨Z2454,Z6378,Z2454,Z2454⟩,⟨Z3211,(R Z7478 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4652,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1853 68),Z5474,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2672,Z6678,Z2672,Z2672⟩,⟨Z3446,Z7680,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1153,(R (R Z4975 u15 15) u79 79),Z1153,Z1153⟩,⟨Z2072,Z5817,Z2072,Z2072⟩,⟨Z2872,Z7045,Z2872,Z2872⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4124 u86 86) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1384,(R Z5100 u86 86),Z1384,Z1384⟩,⟨(R u124 Z2274 124),Z6140,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3014 57),(R (R Z7289 u46 46) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4356,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5322,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2490,Z6450,Z2490,Z2490⟩,⟨Z3292,Z7509,Z3292,Z3292⟩⟩,⟨⟨Z890,Z4706,Z890,Z890⟩,⟨(R u117 Z1907 117),Z5525,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 Z2706 124),Z6736,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3536,(R Z7778 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3868,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z5856,Z2145,Z2145⟩,⟨Z2904,(R Z7091 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z373 68),(R Z4175 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u124 Z1429 124),(R (R Z5155 u86 86) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2330,(R Z6218 u46 46),Z2330,Z2330⟩,⟨(R u124 Z3088 124),Z7390,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4418,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1736,(R Z5376 u106 106),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,Z7599,Z3341,Z3341⟩⟩,⟨⟨Z952,(R (R (R Z4913 u15 15) u79 79) u86 86),Z952,Z952⟩,⟨Z1957,Z5566,Z1957,Z1957⟩,⟨(R u117 Z2737 117),Z6826,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,Z7810,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R (R Z4940 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2012 103),Z5701,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2758 53),Z6934,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z192 1),(R (R (R Z4054 u15 15) u79 79) u87 87),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1328,(R (R Z5040 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2216,Z6010,Z2216,Z2216⟩,⟨(R u121 Z2936 121),Z7194,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,(R Z4252 u87 87),Z440,Z440⟩,⟨(R u30 Z1509 30),(R (R Z5198 u87 87) u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2407,Z6330,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7443 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4588 u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1822 4),Z5410,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,(R Z6638 u46 46),Z2635,Z2635⟩,⟨Z3415,Z7662,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z4960 u15 15) u79 79),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2053 u39 39),(R Z5788 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2810 53),(R Z7021 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z251,(R (R Z4102 u15 15) u79 79),Z251,Z251⟩,⟨Z1363,(R (R Z5065 u86 86) u87 87),Z1363,Z1363⟩,⟨Z2236,Z6082,Z2236,Z2236⟩,⟨(R u57 Z2956 57),Z7242,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4299,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5288 u87 87),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2472,(R Z6398 u64 64),Z2472,Z2472⟩,⟨(R Z3235 u64 64),(R Z7483 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4668,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),Z5483,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2689,(R Z6690 u46 46),Z2689,Z2689⟩,⟨Z3472,(R (R Z7684 u46 46) u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1197 32),(R (R Z4993 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,⟨(R Z2883 u64 64),Z7066,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4134 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1389,(R Z5111 u86 86),Z1389,Z1389⟩,⟨(R u124 Z2287 124),Z6162,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7299,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4368,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),Z5332,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2494,Z6474,Z2494,Z2494⟩,⟨(R u124 Z3301 124),Z7520,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z911 u86 86),Z4718,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1914 117),(R Z5544 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2715,Z6781,Z2715,Z2715⟩,⟨Z3550,(R Z7787 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3876,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1270 121),(R (R Z5021 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),Z5868,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2908,Z7112,Z2908,Z2908⟩⟩,⟨⟨Z384,(R Z4184 u86 86),Z384,Z384⟩,⟨(R Z1441 u96 96),(R Z5161 u86 86),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2342,Z6234,Z2342,Z2342⟩,⟨(R u124 Z3092 124),Z7402,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4488,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1760 u106 106),Z5386,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6582,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3355,(R Z7611 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z967,(R (R (R Z4917 u15 15) u79 79) u86 86),Z967,Z967⟩,⟨Z1964,Z5573,Z1964,Z1964⟩,⟨(R u117 Z2741 117),(R Z6873 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3645,Z7825,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R (R Z4945 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2025 103),(R Z5755 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2762 53),Z6947,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4068 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1336 u94 94),(R (R Z5045 u15 15) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2221,(R Z6026 u64 64),Z2221,Z2221⟩,⟨(R u121 Z2940 121),(R Z7201 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z464,Z4266,Z464,Z464⟩,⟨(R u30 Z1518 30),(R Z5220 u87 87),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2430,(R Z6346 u64 64),Z2430,Z2430⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7458,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4608,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1831 4),Z5419,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R Z6652 u64 64),Z2658,Z2658⟩,⟨Z3422,(R Z7669 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u30 Z1090 30),(R (R Z4965 u15 15) u79 79),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u103 Z2059 103),Z5796,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2833 117),(R Z7030 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4113 u15 15) u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1372,(R Z5074 u86 86),Z1372,Z1372⟩,⟨Z2240,(R Z6098 u64 64),Z2240,Z2240⟩,⟨(R u121 Z2977 121),Z7270,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,Z4310,Z546,Z546⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5302 u87 87),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2482,Z6418,Z2482,Z2482⟩,⟨Z3247,(R Z7488 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z864,Z4676,Z864,Z864⟩,⟨Z1871,Z5490,Z1871,Z1871⟩,⟨(R u124 Z2694 124),(R Z6710 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3491,Z7702,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z4997 u15 15) u79 79),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u57 Z2100 57),Z5834,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2895,Z7076,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4149 u86 86) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1393,(R Z5131 u86 86),Z1393,Z1393⟩,⟨(R Z2318 u46 46),Z6178,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3038 121),Z7332,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4386,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),Z5339,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,(R Z6490 u64 64),Z2498,Z2498⟩,⟨Z3318,Z7572,Z3318,Z3318⟩⟩,⟨⟨(R Z916 u86 86),Z4732,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1928,(R Z5550 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2725 53),Z6803,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3581,(R Z7792 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3881,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1279 121),(R (R Z5025 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u46 46),Z5962,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2914 57),Z7122,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4188 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,(R Z5168 u86 86),Z1485,Z1485⟩,⟨Z2347,Z6270,Z2347,Z2347⟩,⟨(R u124 Z3096 124),Z7425,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z645,Z4506,Z645,Z645⟩,⟨(R Z1764 u106 106),Z5391,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,(R Z6598 u64 64),Z2576,Z2576⟩,⟨Z3373,Z7637,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,Z5586,Z1968,Z1968⟩,⟨(R u117 Z2745 117),(R Z6883 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3671,(R Z7833 u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z4950 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u103 Z2029 103),(R Z5763 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2782 117),Z6973,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1340 u94 94),(R (R Z5050 u15 15) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2225,Z6042,Z2225,Z2225⟩,⟨(R u121 Z2944 121),Z7221,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,Z4286,Z493,Z493⟩,⟨(R u32 Z1557 32),(R (R Z5269 u87 87) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u103 Z2438 103),Z6358,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3206 u94 94),Z7466,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u32 Z778 32),Z4636,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1837 4),(R Z5464 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z6666,Z2663,Z2663⟩,⟨Z3430,Z7676,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3782,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R (R Z4971 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u103 Z2064 103),Z5802,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7036 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4118 u15 15) u79 79),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1377,(R Z5084 u86 86),Z1377,Z1377⟩,⟨Z2264,Z6122,Z2264,Z2264⟩,⟨(R u57 Z3010 57),Z7281,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4324,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1611 32),(R Z5312 u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2486,(R Z6434 u46 46),Z2486,Z2486⟩,⟨Z3259,Z7504,Z3259,Z3259⟩⟩,⟨⟨Z885,Z4696,Z885,Z885⟩,⟨(R u53 Z1891 53),Z5505,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2700 124),Z6725,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3500,(R Z7722 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1235,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5846,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2900,(R Z7081 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z366 68),(R Z4162 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1399 32),(R (R Z5148 u86 86) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2322,Z6202,Z2322,Z2322⟩,⟨(R u124 Z3084 124),Z7375,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z599,Z4406,Z599,Z599⟩,⟨Z1717,Z5358,Z1717,Z1717⟩,⟨Z2502,Z6502,Z2502,Z2502⟩,⟨Z3331,(R Z7577 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z938,(R (R (R Z4907 u15 15) u79 79) u86 86),Z938,Z938⟩,⟨(R Z1948 u46 46),Z5558,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2729 53),Z6821,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3619,(R Z7799 u46 46),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3885,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u30 Z1294 30),(R (R Z5030 u15 15) u79 79),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2196,Z5978,Z2196,Z2196⟩,⟨(R u57 Z2926 57),(R Z7166 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4198 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u94 94),(R Z5177 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u78 Z2384 78),Z6294,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3100 124),Z7431,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4564 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1789,Z5397,Z1789,Z1789⟩,⟨Z2599,Z6610,Z2599,Z2599⟩,⟨Z3380,(R Z7642 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4929 u15 15) u79 79) u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1972,Z5681,Z1972,Z1972⟩,⟨(R u117 Z2750 117),Z6902,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3689,(R Z7841 u64 64),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R (R Z7851 u46 46) u64 64),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4936 u15 15) u79 79) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2007 103),Z5689,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2755 53),(R Z6916 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z3935 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u30 Z1307 30),(R (R Z5036 u15 15) u79 79),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2209,Z6000,Z2209,Z2209⟩,⟨(R u121 Z2933 121),Z7188,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4238 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5189 u86 86),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2401,Z6318,Z2401,Z2401⟩,⟨Z3105,(R Z7440 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z691 78),(R Z4576 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u103 Z1808 103),Z5404,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2611,(R Z6628 u64 64),Z2611,Z2611⟩,⟨Z3390,Z7658,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1039 53),(R (R Z4957 u15 15) u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2045,(R Z5778 u106 106),Z2045,Z2045⟩,⟨Z2806,(R Z7005 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z244,(R (R Z4096 u15 15) u79 79),Z244,Z244⟩,⟨Z1355,(R (R Z5061 u86 86) u87 87),Z1355,Z1355⟩,⟨Z2233,Z6070,Z2233,Z2233⟩,⟨(R u57 Z2953 57),(R Z7234 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z529,Z4295,Z529,Z529⟩,⟨Z1568,(R Z5281 u87 87),Z1568,Z1568⟩,⟨Z2459,Z6382,Z2459,Z2459⟩,⟨(R Z3232 u64 64),(R Z7479 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4656,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z5476,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2673,Z6682,Z2673,Z2673⟩,⟨Z3469,(R Z7681 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1184 32),(R (R Z4977 u15 15) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2073,Z5818,Z2073,Z2073⟩,⟨Z2878,Z7048,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z339 4),(R Z4126 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1386,(R Z5101 u86 86),Z1386,Z1386⟩,⟨(R u124 Z2276 124),Z6146,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3015 57),(R Z7292 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4362,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5326,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2491,Z6462,Z2491,Z2491⟩,⟨(R u124 Z3295 124),Z7510,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z892,Z4708,Z892,Z892⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5526,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u124 Z2707 124),(R Z6747 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3538,(R Z7781 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3873,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1250 57),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2150,Z5859,Z2150,Z2150⟩,⟨Z2905,Z7107,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z377 68),(R Z4176 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u124 Z1430 124),(R (R Z5156 u86 86) u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2332,Z6222,Z2332,Z2332⟩,⟨(R u124 Z3089 124),(R (R Z7394 u46 46) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z624 u14 14),Z4419,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1741,(R Z5381 u106 106),Z1741,Z1741⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6532 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R Z7601 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z958,(R (R (R Z4914 u15 15) u79 79) u86 86),Z958,Z958⟩,⟨Z1959,Z5568,Z1959,Z1959⟩,⟨(R u117 Z2738 117),(R Z6828 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3641,(R Z7811 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2013 103),Z5704,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2759 53),Z6940,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R (R Z4056 u15 15) u79 79) u87 87),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1329,(R (R Z5041 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2217,(R Z6014 u46 46),Z2217,Z2217⟩,⟨(R u121 Z2937 121),Z7195,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z450,Z4254,Z450,Z450⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5204 u87 87),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2413,(R Z6334 u46 46),Z2413,Z2413⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7455,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4596,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1825 4),Z5411,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z6642,Z2639,Z2639⟩,⟨Z3417,(R Z7663 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z4961 u15 15) u79 79),Z1082,Z1082⟩,⟨(R Z2055 u39 39),Z5789,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2817 53),Z7025,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4103 u15 15) u79 79),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1368,(R (R Z5066 u86 86) u87 87),Z1368,Z1368⟩,⟨Z2237,(R Z6086 u46 46),Z2237,Z2237⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7259,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z543,Z4305,Z543,Z543⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5291 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6400 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3237,(R Z7484 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z845 65),Z4669,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),Z5487,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2691 u60 60),(R Z6694 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3475,(R Z7686 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1205,(R (R Z4994 u15 15) u79 79),Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z5824,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2891,Z7068,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z346 4),(R Z4136 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1390,(R Z5114 u86 86),Z1390,Z1390⟩,⟨(R Z2290 u106 106),(R Z6166 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7305,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4373,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1680,Z5333,Z1680,Z1680⟩,⟨Z2495,(R Z6478 u46 46),Z2495,Z2495⟩,⟨(R u124 Z3302 124),(R Z7535 u46 46),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z913 u86 86),Z4720,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1917 117),(R Z5545 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2721 53),Z6787,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3574,Z7788,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3877,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1271 121),(R (R Z5022 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2158 u46 46),Z5871,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2909,(R Z7114 u46 46),Z2909,Z2909⟩⟩,⟨⟨Z387,(R Z4185 u86 86),Z387,Z387⟩,⟨Z1447,(R Z5164 u86 86),Z1447,Z1447⟩,⟨Z2344,Z6246,Z2344,Z2344⟩,⟨(R u124 Z3093 124),Z7409,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4489,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1761,Z5388,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6590,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3357,(R Z7622 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z968 u87 87),(R (R (R Z4919 u15 15) u79 79) u86 86),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1965,Z5575,Z1965,Z1965⟩,⟨(R u117 Z2742 117),(R Z6877 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3647,(R Z7826 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R Z4946 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2026 103),(R Z5756 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2763 53),(R Z6958 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4074 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1337 u94 94),(R (R Z5046 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2222,(R Z6028 u64 64),Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z7207,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4274 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1553,(R Z5223 u87 87),Z1553,Z1553⟩,⟨(R u103 Z2432 103),(R Z6348 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3158,Z7459,Z3158,Z3158⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4613,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1833 4),Z5422,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,Z6654,Z2659,Z2659⟩,⟨Z3424,(R Z7672 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u30 Z1093 30),(R (R Z4967 u15 15) u79 79),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u103 Z2060 103),Z5798,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2834 117),(R Z7031 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4114 u15 15) u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1373,(R Z5076 u86 86),Z1373,Z1373⟩,⟨Z2241,(R Z6100 u64 64),Z2241,Z2241⟩,⟨(R u121 Z2979 121),(R Z7271 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4311,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5305 u87 87),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2483,Z6422,Z2483,Z2483⟩,⟨Z3256,(R Z7500 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z871,Z4677,Z871,Z871⟩,⟨(R u53 Z1877 53),Z5498,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u124 Z2697 124),(R Z6712 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3493,Z7703,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3831,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R Z4998 u15 15) u79 79),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R u57 Z2102 57),Z5837,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2897,Z7077,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4150 u86 86) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1394,(R Z5133 u86 86),Z1394,Z1394⟩,⟨(R Z2319 u46 46),Z6182,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z3039 121),Z7335,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4398,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1703 65),Z5355,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2499,(R Z6491 u64 64),Z2499,Z2499⟩,⟨Z3319,(R Z7574 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z917,(R (R (R (R Z4904 u15 15) u79 79) u86 86) u87 87),Z917,Z917⟩,⟨Z1931,Z5551,Z1931,Z1931⟩,⟨(R u53 Z2726 53),(R Z6805 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3585,(R (R Z7793 u46 46) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3882,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1280 121),(R (R Z5027 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u57 Z2917 57),(R Z7141 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4190 u87 87),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1487,(R Z5171 u86 86),Z1487,Z1487⟩,⟨(R u78 Z2378 78),Z6274,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3097 124),Z7426,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z651 u79 79),Z4508,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1765,Z5392,Z1765,Z1765⟩,⟨Z2581,(R Z6600 u64 64),Z2581,Z2581⟩,⟨Z3375,(R Z7639 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4925 u15 15) u79 79) u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1969,(R Z5668 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2747 117),Z6884,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3672,Z7835,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),(R (R Z4951 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2030,(R Z5767 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2784 117),Z6976,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1341,(R (R Z5052 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2226,Z6046,Z2226,Z2226⟩,⟨(R u121 Z2945 121),(R Z7226 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4290,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1558 32),(R (R Z5271 u87 87) u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u103 Z2441 103),Z6370,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3207 u94 94),Z7474,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4642,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1838 4),(R Z5465 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R Z6670 u64 64),Z2665,Z2665⟩,⟨Z3441,(R Z7677 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3789,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R (R Z4972 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u103 Z2065 103),Z5803,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7038,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4119 u15 15) u79 79),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1378,(R Z5086 u86 86),Z1378,Z1378⟩,⟨(R Z2266 u60 60),Z6126,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3011 57),(R Z7282 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4344,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1612 32),Z5315,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2487,Z6442,Z2487,Z2487⟩,⟨Z3260,Z7506,Z3260,Z3260⟩⟩,⟨⟨Z887,Z4702,Z887,Z887⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5508,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u124 Z2701 124),(R Z6730 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3501,(R Z7727 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5849,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2901,Z7083,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z367 68),(R Z4166 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1418 u60 60),(R (R Z5150 u86 86) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2325,Z6206,Z2325,Z2325⟩,⟨(R u124 Z3085 124),(R Z7376 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z618,Z4414,Z618,Z618⟩,⟨Z1729,Z5359,Z1729,Z1729⟩,⟨Z2503,Z6510,Z2503,Z2503⟩,⟨Z3335,Z7582,Z3335,Z3335⟩⟩,⟨⟨Z940,(R (R (R Z4909 u15 15) u79 79) u86 86),Z940,Z940⟩,⟨(R Z1949 u46 46),Z5559,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2731 53),Z6823,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3629,(R Z7802 u64 64),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3886,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u30 Z1299 30),(R (R Z5031 u15 15) u79 79),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2198,Z5982,Z2198,Z2198⟩,⟨(R u57 Z2929 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4206 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1498 u94 94),(R Z5181 u86 86),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u78 Z2389 78),Z6298,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u124 Z3101 124),Z7432,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4566 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z1796 103),Z5398,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2602,(R Z6614 u46 46),Z2602,Z2602⟩,⟨Z3382,Z7652,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4930 u15 15) u79 79) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,Z5683,Z1973,Z1973⟩,⟨(R u117 Z2751 117),Z6909,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3690,(R Z7843 u46 46),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27842 ok27842)
