import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s38093 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 1153024868766679062) (lf 90117)) (node (lf 88255274414894044026257412) (lf 981886979388424197) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 9298194940028278063156) (lf 17114325179) (lf 17114325179)) (node (lf 811043) (lf 1022407285298987028) (lf 811043) (lf 811043))) (node (node (lf 1646737) (lf 3293511) (lf 1153025969217847332) (lf 1646737)) (node (lf 33538393350181) (lf 123154228576340) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 8855364999165921312826) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 1022418281623388198) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 3539315) (lf 7969930291925018607676) (lf 12013707411)) (node (lf 12550840499) (lf 1135032459349426276) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434513) (lf 1135032458745249868) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007267) (lf 140752723673156) (lf 2007267) (lf 2007267))) (node (node (lf 14698111115) (lf 819754097288069172) (lf 14698111115) (lf 14698111115)) (node (lf 9076626847213796245654) (lf 1135001672419541036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691760790363645214744) (lf 8412724223781565628506) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2072701) (lf 7305793436785970806798) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335431) (lf 3326245) (lf 7674584212968361459744) (lf 1335431)) (node (lf 56628540153895) (lf 1144016568994218042) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441185969646010416) (lf 1026920777310109750) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074083391570215076) (lf 1022413882503069718) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 1153030367398641702) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 139646433132549) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335817) (lf 8412697184591615311930) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 1022424879364341808) (lf 1957999) (lf 1957999))) (node (node (lf 12147957909) (lf 3473791) (lf 140750642544708) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 1135039055815114757) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898670224) (lf 9298140911126400680014) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7852564565) (lf 5903597691702104670220) (lf 7852564565) (lf 7852564565))) (node (node (lf 103364428988556) (lf 1026919680013271092) (lf 103364428988556) (lf 103364428988556)) (node (lf 833265998702641304) (lf 9298185928430976794668) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510305365) (lf 8855473106447699329120) (lf 6510305365) (lf 6510305365)) (node (lf 9445881521099734106302) (lf 7969687075554907602964) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1351813) (lf 3375413) (lf 7010609512704666730528) (lf 1351813)) (node (lf 3825541159) (lf 126452763508812) (lf 3825541159) (lf 3825541159)) (node (lf 46734412161093) (lf 8412679167994082541622) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243913) (lf 1022424877887946778) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13892722831) (lf 3490145) (lf 855780693203468336) (lf 13892722831)) (node (lf 12819243151) (lf 1026940568519524357) (lf 12819243151) (lf 12819243151)) (node (lf 44535388921925) (lf 113255335444556) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958095) (lf 1022431476971077688) (lf 1958095) (lf 1958095))) (node (node (lf 2214797333) (lf 837764097616855084) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 819749695282135084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385285) (lf 1135024762163740756) (lf 5973385285) (lf 5973385285)) (node (lf 2089207) (lf 1153024868095590412) (lf 2089207) (lf 2089207))) (node (node (lf 1269903) (lf 100060658843653) (lf 1269903) (lf 1269903)) (node (lf 9224218816401005428890) (lf 9297996781644673400884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114603727) (lf 1022401787203895308) (lf 17114603727) (lf 17114603727)) (node (lf 3547567) (lf 7674674278363839266836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3350935) (lf 1153035864554209312) (lf 335889)) (node (lf 3959791659) (lf 1026933971449659397) (lf 3959791659) (lf 3959791659)) (node (lf 56630687948871) (lf 9371981917422762115126) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958125) (lf 140752723378208) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 3342697) (lf 1153024871048380472) (lf 10805715087)) (node (lf 11879686313) (lf 1026943869403299936) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 1026938369496236108) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731837104) (lf 140750105632828) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1269787) (lf 1008900883591462956) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 1008900880974053420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577667287) (lf 1080990361923141716) (lf 16577667287) (lf 16577667287)) (node (lf 17248755897) (lf 6936696425724523053070) (lf 17248755897) (lf 17248755897))) (node (node (lf 2617548835) (lf 1080963975053443126) (lf 2617548835) (lf 2617548835)) (node (lf 12685107373) (lf 1026919677798547508) (lf 12685107373) (lf 12685107373)) (node (lf 6510223393) (lf 1022405085873045518) (lf 6510223393) (lf 6510223393)) (node (lf 3244303) (lf 7674539171474529533974) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3211553) (lf 7674737329858134196246) (lf 155659)) (node (lf 99517413499043) (lf 1026922976333217797) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325175) (lf 837769591349788726) (lf 17114325175) (lf 17114325175)) (node (lf 1859747) (lf 846758100450377748) (lf 1859747) (lf 1859747))) (node (node (lf 7379454317793767374980) (lf 3457357) (lf 1153030367264423972) (lf 7379454317793767374980)) (node (lf 90671650296583557193433100) (lf 125351037140999) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028807) (lf 981886979388637242) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 1022421580158320678) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 3219847) (lf 1153029269497610302) (lf 14161207443)) (node (lf 12282388643) (lf 1144039658134208519) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192721) (lf 1144040757645852748) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 124807858159686) (lf 2023651) (lf 2023651))) (node (node (lf 12684894363) (lf 98961147199493) (lf 12684894363) (lf 12684894363)) (node (lf 3825655861) (lf 9298122878036193493036) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 8486529214475047567450) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975724) (lf 1153030365788028942) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597579) (lf 3260711) (lf 6936768493214165762080) (lf 1597579)) (node (lf 10847144912192706764806) (lf 5637767175) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1441184869865881632) (lf 1144014369366573110) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 108203214782563847118798918) (lf 1022424877619511318) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 7674674293757002055728) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 1008923973335646294) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167996995) (lf 9371927876426256826426) (lf 5167996995) (lf 5167996995)) (node (lf 8523735143) (lf 936845487771353136) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256632912558071889926) (lf 98965106622469) (lf 972891875701358672) (lf 10256632912558071889926)) (node (lf 103916265447603) (lf 1144046255808168048) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839167571) (lf 9298167932724164952142) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 6051198665889813790732) (lf 2007269) (lf 2007269))) (node (node (lf 12819112091) (lf 1035926879268028468) (lf 12819112091) (lf 12819112091)) (node (lf 33539064487979) (lf 9372026947921477763116) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389353557) (lf 9372026976508780085344) (lf 8389353557) (lf 8389353557)) (node (lf 17249067233) (lf 7674566191972782178324) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 188423) (lf 3408183) (lf 1153024869437767712) (lf 188423)) (node (lf 7046766629) (lf 131950455947340) (lf 7046766629) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 8412697182392592056374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 1022407286104293408) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187857) (lf 3424613) (lf 882802290967740464) (lf 1187857)) (node (lf 1071961176731369638) (lf 1035947769988956250) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535388872717) (lf 1135020364117164108) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 1022421581634715708) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 94567060308012) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 9371765739143089799212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704818709) (lf 1035947767908483156) (lf 5704818709) (lf 5704818709)) (node (lf 17114783975) (lf 882782499758440460) (lf 17114783975) (lf 17114783975))) (node (node (lf 1564823) (lf 927841587856785462) (lf 1564823) (lf 1564823)) (node (lf 4094124077) (lf 963869282075770932) (lf 4094124077) (lf 4094124077)) (node (lf 17114554583) (lf 1022413881831981068) (lf 17114554583) (lf 17114554583)) (node (lf 3227913) (lf 1153024868632461332) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3522881) (lf 6936768495413189017636) (lf 598057)) (node (lf 1417387) (lf 1080977169192976462) (lf 1417387) (lf 1417387)) (node (lf 98531217821735768226848774) (lf 102260219150394) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941675) (lf 1022418281489170468) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 3457387) (lf 1153025970560024632) (lf 14026940557)) (node (lf 16174686353) (lf 1135030260326170720) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967695) (lf 1144031961552699468) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011597390000) (lf 1022424880303865918) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1270064574753816586) (lf 1035922481221517356) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015777091751) (lf 1135001672419475500) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134423) (lf 1144046255204073556) (lf 14430134423) (lf 14430134423)) (node (lf 135256306548920) (lf 1153009475066789902) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 11476967587) (lf 1144014369836744758) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 9298122882434240004148) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248821465) (lf 1022418280012775438) (lf 17248821465) (lf 17248821465)) (node (lf 3195157) (lf 7674566193072293806102) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3326241) (lf 7969714100451206758426) (lf 548883)) (node (lf 125906229469349) (lf 1035930177937129530) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228358177) (lf 8264979114614571089974) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280644) (lf 1022431474555158548) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5033271307) (lf 3440975) (lf 792724800862027814) (lf 5033271307)) (node (lf 90673421238059478307602444) (lf 126452897726548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973352521) (lf 1080966172667183162) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 1022435873809694758) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 3441021) (lf 140750239891518) (lf 1220629)) (node (lf 6863008549520194945170) (lf 1135033558256893957) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353743) (lf 981897974504915022) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 124808529248336) (lf 1859795) (lf 1859795))) (node (node (lf 10805747853) (lf 927840488345157684) (lf 10805747853) (lf 10805747853)) (node (lf 3825639449) (lf 8855419034664868462636) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905540248) (lf 9298194960918998990938) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703804) (lf 1153040261392826382) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 7969786161343779700768) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 119855827861580) (lf 12282290339) (lf 12282290339)) (node (lf 13624713411) (lf 981884780365381686) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 124804636934166) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11610988683) (lf 3277145) (lf 7010609521500759752752) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 1135024762163740677) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107553867) (lf 9298167921729048674362) (lf 6107553867) (lf 6107553867)) (node (lf 17114734831) (lf 140752723509296) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282159251) (lf 126452897726469) (lf 12282159251) (lf 12282159251)) (node (lf 99517816152213) (lf 1144052852877934716) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 9298194954321929224270) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 7674566187574735667212) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319063) (lf 1135006070465789957) (lf 1319063) (lf 1319063)) (node (lf 94905178124558541550665770) (lf 8486322028001467220020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402701) (lf 9372081021903331885156) (lf 8389402701) (lf 8389402701)) (node (lf 1157564759124345056) (lf 6789140490831622602772) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1237127) (lf 3309881) (lf 7674728328156437577760) (lf 1237127)) (node (lf 11342766245) (lf 138547525812300) (lf 11342766245) (lf 11342766245)) (node (lf 1026930679425286276) (lf 8855446061760190873654) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892971) (lf 846764697520144416) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3359079) (lf 1153030368069730352) (lf 5435957263)) (node (lf 1071961176328683662) (lf 1080983766396960858) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1695823) (lf 123151745450060) (lf 1695823) (lf 1695823)) (node (lf 141303419363537) (lf 1130512370738184252) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416393367) (lf 94566926155820) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930775) (lf 8264979109117012951084) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788998) (lf 1026943867054456916) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781943) (lf 1153002877996924942) (lf 16577781943) (lf 16577781943))) (node (node (lf 6509830169) (lf 963870384741597238) (lf 6509830169) (lf 6509830169)) (node (lf 68723570860077) (lf 1080962874132234292) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114521807) (lf 1022425976460066828) (lf 17114521807) (lf 17114521807)) (node (lf 3178765) (lf 1153025968144105492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384583) (lf 3227973) (lf 792723701350400036) (lf 1384583)) (node (lf 1400995) (lf 1135020364855738446) (lf 1400995) (lf 1400995)) (node (lf 118211393151171) (lf 1026922976333365306) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 1022424878559035428) (lf 1958059) (lf 1958059))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 7969930289725995352120) (lf 7674638256168252850316)) (node (lf 1466419) (lf 1144037459715145824) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 1135026961187029068) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 124807321288766) (lf 974947) (lf 974947))) (node (node (lf 1532059) (lf 1135001672419213317) (lf 1532059) (lf 1532059)) (node (lf 135802102669463) (lf 8855364991469339918380) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 9298140915524447191126) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 6936768483318561112078) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 102263641702458) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 8855419039062914973748) (lf 1564735) (lf 1564735)) (node (lf 17248821409) (lf 1022425976594284558) (lf 17248821409) (lf 17248821409)) (node (lf 3326229) (lf 6789194535126662774806) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1153025968546758682) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1135009369000722437) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094107697) (lf 100061195894838) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076771388835266596) (lf 1022401787874983958) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3211601) (lf 7010609516003201613862) (lf 10403029131)) (node (lf 103915460059277) (lf 138546787287045) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 8265105217603160948794) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 1022418282294476848) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182981044251920580612) (lf 3359103) (lf 7969930296323065118788) (lf 10182981044251920580612)) (node (lf 31339638464533) (lf 1144040757645852677) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353681) (lf 1144027563506171982) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 140754334384208) (lf 2007157) (lf 2007157))) (node (node (lf 846764701211852940) (lf 963869285364187188) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12416639145) (lf 8486511174787770613804) (lf 12416639145) (lf 12416639145)) (node (lf 14698569883) (lf 9372081016405773746266) (lf 14698569883) (lf 14698569883)) (node (lf 1720444884832141374) (lf 7674521155976508391444) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 303109) (lf 3506477) (lf 7010591498306157215776) (lf 303109)) (node (lf 8486322021408760414342) (lf 125351037075461) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161633475) (lf 1080963973643927606) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 1022418280818081818) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1215980696489771014) (lf 3473755) (lf 7969840213335401267248) (lf 1215980696489771014)) (node (lf 12819243179) (lf 1144031962022789206) (lf 12819243179) (lf 12819243179)) (node (lf 13893197963) (lf 9371972912422530613306) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 1022420481854636088) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910037) (lf 810742499986800684) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 8043591158634331406380) (lf 134702591025317) (lf 134702591025317)) (node (lf 981902380672499858) (lf 9372081009808703979598) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800631) (lf 7231916387398939181068) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111055) (lf 1144013269854748679) (lf 10403111055) (lf 10403111055)) (node (lf 105016045559987) (lf 837768492375031860) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114603739) (lf 138001326563388) (lf 17114603739) (lf 17114603739)) (node (lf 3260675) (lf 7010555462912068419604) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204807) (lf 3440955) (lf 7969885240535582031904) (lf 204807)) (node (lf 12416524453) (lf 139647037456460) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 8855464076158700388406) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 1022425977802244128) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 3211625) (lf 1153040263674527792) (lf 3288604689)) (node (lf 7583703085) (lf 1135026961925505114) (lf 7583703085) (lf 7583703085)) (node (lf 12322920481182758518798) (lf 138546787287116) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 141303419347121) (lf 1022435875286089788) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14563877013) (lf 981879282806915077) (lf 14563877013) (lf 14563877013)) (node (lf 34638307581975) (lf 927836086473424940) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384979) (lf 1144037459110920276) (lf 14564384979) (lf 14564384979)) (node (lf 16577667257) (lf 7305586271203111387150) (lf 16577667257) (lf 16577667257))) (node (node (lf 1319057) (lf 1026920779524898870) (lf 1319057) (lf 1319057)) (node (lf 68723570810925) (lf 8855364995867386429492) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144037465285902542) (lf 140752723214348) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3293453) (lf 1153035863748902932) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384581) (lf 3162439) (lf 828752498369429540) (lf 1384581)) (node (lf 12550758539) (lf 119852807913477) (lf 12550758539) (lf 12550758539)) (node (lf 8486430125394151096454) (lf 1144016568389828666) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 124805576458276) (lf 1663147) (lf 1663147))) (node (node (lf 5570207763) (lf 3359091) (lf 1153025970828460092) (lf 5570207763)) (node (lf 3959873587) (lf 1080989262411497477) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 1080987063388209228) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 1022425980218163268) (lf 679987) (lf 679987))) (node (node (lf 14698373275) (lf 1144008871808172037) (lf 14698373275) (lf 14698373275)) (node (lf 135801968320663) (lf 1008900880974118956) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 8486529212276024311894) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072827) (lf 1153022669206519822) (lf 2072827) (lf 2072827))) (node (node (lf 55528894341157) (lf 102260219002887) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705591) (lf 9298167918430513791028) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214162190496) (lf 140752723230734) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3277079) (lf 6936804516513626652694) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 7674701301061115166742) (lf 155653)) (node (lf 88255274414894044227608580) (lf 981886982274367546) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 9371981916323250487348) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 1022408384810631188) (lf 1876195) (lf 1876195))) (node (node (lf 1384601) (lf 3342663) (lf 7674728330355460833316) (lf 1384601)) (node (lf 26941055082509) (lf 123154362794068) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 9298086856935755857978) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 846767996055027750) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3252619) (lf 1153035866433257532) (lf 14161191059)) (node (lf 12148170915) (lf 1135032459483644004) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 1144039658134208588) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 140754334285892) (lf 2007251) (lf 2007251))) (node (node (lf 14698373275) (lf 837768490630152197) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651826838) (lf 1144008871808499756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438467608) (lf 8855446081551400173658) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675347516) (lf 7674728318260832927758) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597575) (lf 3162407) (lf 1153011675298037792) (lf 1597575)) (node (lf 10846928731713944436742) (lf 113258757996620) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1441185969646010400) (lf 1035927976699068470) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1892455) (lf 1022418280549646358) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3490133) (lf 1153035864956862502) (lf 1155085)) (node (lf 130304007577741) (lf 139646903238740) (lf 130304007577741) (lf 130304007577741)) (node (lf 972891882211819716) (lf 8486484160886587736122) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7584211047) (lf 1022425978875985968) (lf 7584211047) (lf 7584211047))) (node (node (lf 810731505810817156) (lf 3506559) (lf 936857581124190278) (lf 810731505810817156)) (node (lf 93091568007182266614972436) (lf 1135039056419192944) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609906933904) (lf 8412724217184495861838) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7852564533) (lf 7674485122781442850828) (lf 7852564533) (lf 7852564533))) (node (node (lf 103364831641740) (lf 1026919677798285319) (lf 103364831641740) (lf 103364831641740)) (node (lf 1531963) (lf 9371972904725949218860) (lf 1531963) (lf 1531963)) (node (lf 6510305357) (lf 9298194964217533874272) (lf 6510305357) (lf 6510305357)) (node (lf 17249067261) (lf 6493974571253223391252) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1613957) (lf 3424565) (lf 7305757417884556427296) (lf 1613957)) (node (lf 7046766631) (lf 126452897726540) (lf 7046766631) (lf 7046766631)) (node (lf 55531042054213) (lf 8486466144289054965814) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 1022431474957811738) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171595) (lf 3514795) (lf 1153025970023153712) (lf 1171595)) (node (lf 16040583345) (lf 1026940570734198874) (lf 16040583345) (lf 16040583345)) (node (lf 44535388921869) (lf 981897974504865868) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 124806918635576) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 837764097751072812) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 819749695819005996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852466261) (lf 1144031961552699476) (lf 7852466261) (lf 7852466261)) (node (lf 2023655) (lf 7674701295563557027852) (lf 2023655) (lf 2023655))) (node (node (lf 1564827) (lf 100064484229174) (lf 1564827) (lf 1564827)) (node (lf 9224227823600260169882) (lf 9371783757939645825076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843407) (lf 1022405085738827788) (lf 1843407) (lf 1843407)) (node (lf 3383707) (lf 828743702276407316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3375425) (lf 972865487422292000) (lf 598033)) (node (lf 3959775267) (lf 1026933973664432206) (lf 3959775267) (lf 3959775267)) (node (lf 98530627489893313900199942) (lf 9372026953419035902006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941731) (lf 140754333990944) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 3359083) (lf 7231979461982978293816) (lf 11879456911)) (node (lf 11879686289) (lf 1035951068658057312) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 1035945568885194828) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919390896) (lf 140752723607612) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 50031738707987) (lf 1026915279751708677) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730988573316399126) (lf 1026915279751970860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384919) (lf 1135033558256894036) (lf 14564384919) (lf 14564384919)) (node (lf 140753999134936) (lf 7674566188674247294990) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 2886000675) (lf 1135007169977434117) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021037) (lf 1080962874132299828) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332287299617) (lf 1022407284896333838) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 6493974572352735019030) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3244321) (lf 1153030366324899862) (lf 286731)) (node (lf 125905692565667) (lf 1026922978548154426) (lf 125905692565667) (lf 125905692565667)) (node (lf 2089151) (lf 837769591886659638) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 1022420479438716948) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3490125) (lf 1153035864822644772) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 125353386082388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416069) (lf 1008908577555513402) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 1022424878693253158) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 3375485) (lf 1153030369009254462) (lf 12013756563)) (node (lf 12282388627) (lf 1144039658738401380) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 1135039055815114828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 140752723689542) (lf 2023635) (lf 2023635))) (node (node (lf 10403094669) (lf 98964972601396) (lf 10403094669) (lf 10403094669)) (node (lf 31339772813353) (lf 9371909854331165917228) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 8855464095949909688410) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 7969930266636251168782) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335443) (lf 3309863) (lf 7010555469509138186272) (lf 1335443)) (node (lf 10847144912192639614982) (lf 9060384844) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1597507) (lf 8412643139197063512118) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1022425977131155478) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797121270128132100) (lf 3178841) (lf 7969822198936891752496) (lf 9887797121270128132100)) (node (lf 6936768500368374268044) (lf 1026938371845161046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 8412724206189379584058) (lf 6107537483) (lf 6107537483)) (node (lf 7449927759) (lf 1022435874480783408) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777027746147745798) (lf 100064618266629) (lf 1153040265822011472) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 1144052852273938437) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107603027) (lf 9371954909019137376334) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 7674512144379207122956) (lf 2007221) (lf 2007221))) (node (node (lf 1319067) (lf 1035926879402246196) (lf 1319067) (lf 1319067)) (node (lf 33539064422427) (lf 9372080991117006307372) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389353549) (lf 9372081019704308629600) (lf 8389353549) (lf 8389353549)) (node (lf 17249050865) (lf 7969714097152671875092) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 319495) (lf 3424567) (lf 7674701306558673305632) (lf 319495)) (node (lf 3825606697) (lf 138546787221509) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115941660810297348) (lf 9298140897932261146678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960348811304) (lf 1022408385615937568) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1140973581) (lf 3457381) (lf 1153029268558086192) (lf 1140973581)) (node (lf 1071953479747289230) (lf 1035947770123173978) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436448781) (lf 1144027563506122828) (lf 5436448781) (lf 5436448781)) (node (lf 13577312605488510795824) (lf 882808887701962812) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 927836090164428844) (lf 5973155865) (lf 5973155865)) (node (lf 1499191) (lf 837764093791649836) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 1080983764853276756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783959) (lf 1153029266142167052) (lf 17114783959) (lf 17114783959))) (node (node (lf 1564815) (lf 100061195714565) (lf 1564815) (lf 1564815)) (node (lf 8389107771) (lf 981883680853688372) (lf 8389107771) (lf 8389107771)) (node (lf 1794263) (lf 1022418279878557708) (lf 1794263) (lf 1794263)) (node (lf 3260681) (lf 7231979442191768993812) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3547567) (lf 7010555471708161441828) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 1080977169327194190) (lf 11611234467) (lf 11611234467)) (node (lf 127007083520195) (lf 963872580610654266) (lf 127007083520195) (lf 127007083520195)) (node (lf 1958115) (lf 846766896543399972) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 3285391) (lf 7674728341350577111096) (lf 11879587985)) (node (lf 132503030833321) (lf 1135030259721961479) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893198023) (lf 1008926169741606988) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 1022425979815510078) (lf 974965) (lf 974965))) (node (node (lf 10404369013426299748362) (lf 1035922481355735084) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015777091735) (lf 1144008871808434220) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1144052852273938516) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753998905528) (lf 6493992582353198022670) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 12013838499) (lf 1144014369970962486) (lf 12013838499) (lf 12013838499)) (node (lf 16980091061) (lf 9371909858729212428340) (lf 16980091061) (lf 16980091061)) (node (lf 15101272225) (lf 846754801915494414) (lf 15101272225) (lf 15101272225)) (node (lf 3227925) (lf 7969714098252183502870) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359011) (lf 1153018271965249562) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1080966172666970117) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228325425) (lf 8412553067204515938358) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280612) (lf 1022435872601735188) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812062219) (lf 3457359) (lf 1153018272770555942) (lf 1812062219)) (node (lf 97318390292645) (lf 131948912214021) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 1135009369000935482) (lf 7047094345) (lf 7047094345)) (node (lf 16175177957) (lf 124805710676006) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801122323) (lf 3473789) (lf 7674737355146901635140) (lf 46732801122323)) (node (lf 1482805) (lf 1135033558861054054) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 1008919572671791182) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859763) (lf 140751447810128) (lf 1859763) (lf 1859763))) (node (node (lf 12684894357) (lf 98961684070405) (lf 12684894357) (lf 12684894357)) (node (lf 11511025036863824265240) (lf 9298140892434703007788) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 9371981937213971415130) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 140747018665998) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3391789) (lf 792721502327144480) (lf 1089541)) (node (lf 15503515811) (lf 123151745384453) (lf 15503515811) (lf 15503515811)) (node (lf 14161584323) (lf 1008906378532257846) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 140752723296278) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11611021453) (lf 3293529) (lf 7231970450385677025328) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 1135024762768031830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214667) (lf 9371954898024021098554) (lf 5302214667) (lf 5302214667)) (node (lf 16175194319) (lf 140749300523056) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429905047) (lf 131950455947269) (lf 14429905047) (lf 14429905047)) (node (lf 103916265447589) (lf 6862999537914772619308) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 9371981930616901648462) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1153009474932572172) (lf 2023543) (lf 2023543))) (node (node (lf 12819112079) (lf 1135006071070359604) (lf 12819112079) (lf 12819112079)) (node (lf 94905178124558541550665754) (lf 9297978767246163886132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389304397) (lf 9372026979807314968678) (lf 8389304397) (lf 8389304397)) (node (lf 3162371) (lf 7231862348601457147924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3326265) (lf 7969876233336327274528) (lf 1368199)) (node (lf 11879653543) (lf 139646433067013) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 9298167919530025418806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909411) (lf 1022420480244023328) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 3424615) (lf 7969930285327948841008) (lf 2214731789)) (node (lf 1450033) (lf 1135026961187028997) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 125351037141068) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363505) (lf 936852083230507068) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563877015) (lf 94567060373548) (lf 14563877015) (lf 14563877015)) (node (lf 65425170178103) (lf 8412553061706957799468) (lf 65425170178103) (lf 65425170178103)) (node (lf 12618104419557713788950) (lf 1035951066443415636) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577650871) (lf 5682272792713718054926) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509830161) (lf 981884783251111990) (lf 6509830161) (lf 6509830161)) (node (lf 4094074925) (lf 1135006070465986612) (lf 4094074925) (lf 4094074925)) (node (lf 1761487) (lf 1022431474018287628) (lf 1761487) (lf 1761487)) (node (lf 3195149) (lf 7674728321559367811092) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646727) (lf 3260741) (lf 1153018272636338212) (lf 1646727)) (node (lf 1532075) (lf 1144027563976278094) (lf 1532075) (lf 1532075)) (node (lf 127007486173379) (lf 1035930175722324026) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 1022425978070679588) (lf 1859787) (lf 1859787))) (node (node (lf 1204243) (lf 3457393) (lf 936849884542795832) (lf 1204243)) (node (lf 3691421747) (lf 1035953265466703877) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1144034160575987788) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 140750239850558) (lf 974931) (lf 974931))) (node (node (lf 1794203) (lf 1135001673023848492) (lf 1794203) (lf 1794203)) (node (lf 105015642841255) (lf 9298086849239174463532) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 8855446079352376918102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 7674638246268285353998) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 927843786880041018) (lf 1351717) (lf 1351717)) (node (lf 4228341815) (lf 9298140896832749518900) (lf 4228341815) (lf 4228341815)) (node (lf 141302345441489) (lf 1022431474152505358) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162391) (lf 7305703369191469744150) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 7674728324857902694426) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1135009369605242938) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094107681) (lf 963870381587398710) (lf 4094107681) (lf 4094107681)) (node (lf 1099008066820260036) (lf 1022405086409916438) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 11476770955) (lf 3244369) (lf 1153024869840420902) (lf 11476770955)) (node (lf 103915728511141) (lf 138547391594580) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 8412679170193105797178) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 846773493613166640) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 936856481612562500) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 1144040758115811430) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080987069898670280) (lf 9298122896727891165262) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8389566565) (lf 124809066119256) (lf 8389566565) (lf 8389566565))) (node (node (lf 87971266199692) (lf 981883683873701940) (lf 87971266199692) (lf 87971266199692)) (node (lf 12416639129) (lf 8855446056262632734764) (lf 12416639129) (lf 12416639129)) (node (lf 14698504347) (lf 8855464099248444571744) (lf 14698504347) (lf 14698504347)) (node (lf 1720444884832075838) (lf 7969669061156398088212) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 565253) (lf 3522861) (lf 7674674284960909033504) (lf 565253)) (node (lf 1384489) (lf 125353251864652) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 1135007169977679926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 846761398985261082) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593089371192508422) (lf 3490139) (lf 846773493948710960) (lf 9961593089371192508422)) (node (lf 11879669903) (lf 1144031962157006934) (lf 11879669903) (lf 11879669903)) (node (lf 14698504387) (lf 9298239979323086733370) (lf 14698504387) (lf 14698504387)) (node (lf 1958119) (lf 1022421581366280248) (lf 1958119) (lf 1958119))) (node (node (lf 2214797335) (lf 819749699107340332) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025301) (lf 8264952087519248678956) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933445) (lf 981902372551442516) (lf 5704933445) (lf 5704933445)) (node (lf 7986798679) (lf 7674638245168773726220) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819062935) (lf 1144013270459334708) (lf 12819062935) (lf 12819062935)) (node (lf 9224227824150620029098) (lf 8043618184630142189620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843419) (lf 1022395190134030348) (lf 1843419) (lf 1843419)) (node (lf 3293443) (lf 7674638249566820237332) (lf 3293443) (lf 3293443)))) (node (node (node (lf 204805) (lf 3473723) (lf 1153030366995988512) (lf 204805)) (node (lf 12416589993) (lf 113258758045774) (lf 12416589993) (lf 12416589993)) (node (lf 56630151028807) (lf 9298185933928534933558) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007659) (lf 1022431475360464928) (lf 1007659) (lf 1007659))) (node (node (lf 5436088337) (lf 3228009) (lf 140749300367408) (lf 5436088337)) (node (lf 7583703081) (lf 1144034161046044762) (lf 7583703081) (lf 7583703081)) (node (lf 12322920480632667160590) (lf 139646433132620) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057660081) (lf 103361073143868) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458905) (lf 981879285692973100) (lf 12416458905) (lf 12416458905)) (node (lf 65425170161703) (lf 94563637755948) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 1080989262411497556) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248985305) (lf 1153003977508569102) (lf 17248985305) (lf 17248985305))) (node (node (lf 1843361) (lf 1035927976698888197) (lf 1843361) (lf 1843361)) (node (lf 103916399665325) (lf 9298086853637220974644) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 140754333827084) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 972858890352525332) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646725) (lf 3211591) (lf 7969840206738331500580) (lf 1646725)) (node (lf 1417261) (lf 119855693643860) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 927843783457488954) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 140752723410980) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 3391859) (lf 7969876248729490063420) (lf 1812127763)) (node (lf 3959840803) (lf 1080989263820882020) (lf 3959840803) (lf 3959840803)) (node (lf 53331750412361) (lf 1135030259721961548) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 1022431477776384068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627475) (lf 1144008872278605868) (lf 12550627475) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 1026915279752036396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 9371972927815693402198) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089211) (lf 1153024868229808142) (lf 2089211) (lf 2089211))) (node (node (lf 88253503491431971867082756) (lf 102263641767994) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325111) (lf 9371954894725486215220) (lf 12819325111) (lf 12819325111)) (node (lf 827491) (lf 140754333843470) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 7674674279463350894614) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155655) (lf 3277083) (lf 1153025968278323222) (lf 155655)) (node (lf 99517145063587) (lf 981886982408585274) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564855) (lf 9372026952319524274228) (lf 1564855) (lf 1564855)) (node (lf 1892579) (lf 1022413882368851988) (lf 1892579) (lf 1892579))) (node (node (lf 1646745) (lf 3375437) (lf 7969876235535350530084) (lf 1646745)) (node (lf 33538393350157) (lf 125351037140997) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416071) (lf 9371873833230728282170) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 1022420480646676518) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 3449251) (lf 1153040264479834172) (lf 10403111059)) (node (lf 12148170899) (lf 1144039658134208517) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 1080990361923141708) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 1022431477910601798) (lf 2007219) (lf 2007219))) (node (node (lf 10805797013) (lf 837768495663366196) (lf 10805797013) (lf 10805797013)) (node (lf 9076653868811560468630) (lf 8043744281021662281772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 9298167939321234718810) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304224719037) (lf 882783599270068238) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204363) (lf 3211559) (lf 7969741125347505913888) (lf 1204363)) (node (lf 10847144904496058220550) (lf 5637767173) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441185969645944864) (lf 1080963973643862070) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 65427989127207) (lf 846759199962005526) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9887652990688889487364) (lf 3424599) (lf 6936804530807277813808) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 139646433132551) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 8855419042361449857082) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 936845486160740400) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237015) (lf 3539327) (lf 1153035867104346182) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 1135039056553410672) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1080987069898621072) (lf 8486511193479468286030) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7852433461) (lf 1152999579327774732) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805797015) (lf 1026919680147488820) (lf 10805797015) (lf 10805797015)) (node (lf 34638710399019) (lf 9298194935630231552044) (lf 34638710399019) (lf 34638710399019)) (node (lf 8389402715) (lf 9371981940512506298464) (lf 8389402715) (lf 8389402715)) (node (lf 141304359002353) (lf 6789122476433113088020) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1105927) (lf 3473717) (lf 7674692299359418548256) (lf 1105927)) (node (lf 3288670245) (lf 131948912148485) (lf 3288670245) (lf 3288670245)) (node (lf 55531042086981) (lf 9298122883533751631926) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227497) (lf 1022435873004388378) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13892706443) (lf 3375461) (lf 7305793455477668479024) (lf 13892706443)) (node (lf 12819161231) (lf 1026940570868416602) (lf 12819161231) (lf 12819161231)) (node (lf 5436448837) (lf 1008919572671742028) (lf 5436448837) (lf 5436448837)) (node (lf 62129454063665) (lf 140752723574840) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 94563100622853) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 8264961094718503436332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385237) (lf 1008926169741606996) (lf 5973385237) (lf 5973385237)) (node (lf 2023639) (lf 1153025967607234572) (lf 2023639) (lf 2023639))) (node (node (lf 12819030159) (lf 100064618446902) (lf 12819030159) (lf 12819030159)) (node (lf 1548349) (lf 927840484519936052) (lf 1548349) (lf 1548349)) (node (lf 2089185) (lf 1022407284762116108) (lf 2089185) (lf 2089185)) (node (lf 3178761) (lf 7231970434992514236436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335897) (lf 3408193) (lf 1153040262600785952) (lf 335897)) (node (lf 3959775243) (lf 1026933973798649934) (lf 3959775243) (lf 3959775243)) (node (lf 98531217785703672605851654) (lf 9372080996614564446262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056429) (lf 1022408385884373028) (lf 2056429) (lf 2056429))) (node (node (lf 14026940559) (lf 3391851) (lf 7674701319752812838968) (lf 14026940559)) (node (lf 16174686381) (lf 1080987064931844192) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 1080981565829988428) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107209818288) (lf 140750105829436) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50031738707979) (lf 1026915281966759980) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015777091763) (lf 1035922479140929580) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441649815) (lf 1144040757645852756) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753999134904) (lf 7969714093854136991758) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 87650737709102135901454371) (lf 1135007170581987382) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16980091067) (lf 1135006070466052148) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401054597152) (lf 1022408384407977998) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326223) (lf 6789122477532624715798) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548875) (lf 3277089) (lf 1153035863883120662) (lf 548875)) (node (lf 99517413531813) (lf 1026922978682372154) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228358201) (lf 7896044233139708969014) (lf 4228358201) (lf 4228358201)) (node (lf 64328477483045) (lf 1022421578950361108) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1006739467) (lf 3359055) (lf 6789194543922755797030) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 126450682986501) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286981) (lf 1026922976333430842) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 1022425978204897318) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 3391869) (lf 1153035866567475262) (lf 14161240211)) (node (lf 12550824099) (lf 1080990361923141637) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 1144046255204073548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 140754334302278) (lf 2023603) (lf 2023603))) (node (node (lf 12684845205) (lf 98961147199495) (lf 12684845205) (lf 12684845205)) (node (lf 3825655849) (lf 8265123224305089069100) (lf 3825655849) (lf 3825655849)) (node (lf 15101272265) (lf 9298185953719744233562) (lf 15101272265) (lf 15101272265)) (node (lf 1153060609606975676) (lf 1153035863346249742) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1597587) (lf 3326247) (lf 7231916398394055458848) (lf 1597587)) (node (lf 12282306727) (lf 119852807847941) (lf 12282306727) (lf 12282306727)) (node (lf 4765294659) (lf 9298086854736732602422) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 1022431474689376278) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797121270329483268) (lf 3211609) (lf 828759095439196208) (lf 9887797121270329483268)) (node (lf 8707709976289488486564) (lf 1035945571099918422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 8486511182484352008250) (lf 5167996939) (lf 5167996939)) (node (lf 8523735119) (lf 124806381764656) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517546404981246148614) (lf 9060319237) (lf 140751447851088) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 1144052852743716988) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 8855464089352839921742) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 7674521151578461880332) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805764239) (lf 1080962875541815348) (lf 10805764239) (lf 10805764239)) (node (lf 34638576050203) (lf 819754093328646196) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510256205) (lf 9371981942711529554020) (lf 6510256205) (lf 6510256205)) (node (lf 17249050849) (lf 720657311219318804) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 581639) (lf 3178809) (lf 1153025968949411872) (lf 581639)) (node (lf 7046832169) (lf 138547391594572) (lf 7046832169) (lf 7046832169)) (node (lf 97926681115943860034904068) (lf 9371927874227233570870) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13282160193960214593576) (lf 1022413883174158368) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2214731791) (lf 3506533) (lf 7674737344151785357360) (lf 2214731791)) (node (lf 1071961176731369614) (lf 1080983764853276677) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5167947789) (lf 117653516222540) (lf 5167947789) (lf 5167947789)) (node (lf 13577312605488242360368) (lf 1022424880169648188) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268893333) (lf 927836090298646572) (lf 10268893333) (lf 10268893333)) (node (lf 31339772796951) (lf 837764094328520748) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 1135026961187029076) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 1153030365653811212) (lf 17114783927) (lf 17114783927))) (node (node (lf 855771900466610318) (lf 100064484294710) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 33539064504365) (lf 1008905279020564532) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794255) (lf 846753702403866636) (lf 1794255) (lf 1794255)) (node (lf 3293449) (lf 7674701299961603538964) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187975) (lf 3178821) (lf 7231916400593078714404) (lf 1187975)) (node (lf 12550774955) (lf 1135020364117164037) (lf 12550774955) (lf 12550774955)) (node (lf 127007486189767) (lf 981886979388571706) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056431) (lf 1022420480512458788) (lf 2056431) (lf 2056431))) (node (node (lf 14027071633) (lf 3375473) (lf 882806689014251576) (lf 14027071633)) (node (lf 132503030833297) (lf 1135030260460388448) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714439) (lf 1026940568519524428) (lf 16040714439) (lf 16040714439)) (node (lf 958547) (lf 1022431477373730878) (lf 958547) (lf 958547))) (node (node (lf 1269907) (lf 1080958477495304236) (lf 1269907) (lf 1269907)) (node (lf 135802505339063) (lf 927836086876094508) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430036119) (lf 8265123247394833252438) (lf 14430036119) (lf 14430036119)) (node (lf 140753864687800) (lf 1153011674090078222) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 12013854883) (lf 102259682131973) (lf 12013854883) (lf 12013854883)) (node (lf 16980091053) (lf 8265123228703135580212) (lf 16980091053) (lf 16980091053)) (node (lf 17248821457) (lf 1022420479036063758) (lf 17248821457) (lf 17248821457)) (node (lf 3277077) (lf 720658410730946582) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3424547) (lf 7674674281662374150170) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1080966174076698682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228325409) (lf 9297996782744185028662) (lf 4228325409) (lf 4228325409)) (node (lf 107598382910851810972958756) (lf 124804502716436) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 2885804043) (lf 3490127) (lf 6936804525309719674918) (lf 2885804043)) (node (lf 97318390292621) (lf 131950321729620) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047159881) (lf 1144016568389894202) (lf 7047159881) (lf 7047159881)) (node (lf 16980517101) (lf 140752723427366) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801155093) (lf 3506557) (lf 891820485338775620) (lf 46732801155093)) (node (lf 33538930286629) (lf 1135033558256893959) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595473) (lf 1080977167783460942) (lf 132505178595473) (lf 132505178595473)) (node (lf 1728691) (lf 140752723771472) (lf 1728691) (lf 1728691))) (node (node (lf 12684894349) (lf 98964972666932) (lf 12684894349) (lf 12684894349)) (node (lf 101717107974297) (lf 9371927868729675431980) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765696388194831515674) (lf 9298239996915272777818) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141422) (lf 5903633724897170210836) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 106501) (lf 3440941) (lf 1153018272367902752) (lf 106501)) (node (lf 127005875298467) (lf 123151745384455) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 1026920777310175286) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 1022405086678351898) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 774698310208405636) (lf 3342681) (lf 7305757426680649449520) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 1135024762163740679) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 8855464078357723643962) (lf 13893198019) (lf 13893198019)) (node (lf 1974511) (lf 140754334122032) (lf 1974511) (lf 1974511))) (node (node (lf 7896026202252887867526) (lf 138547525812229) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 810742496027377708) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569923) (lf 9298239990318203011150) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 1153011673955860492) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319055) (lf 1135006071204577332) (lf 1319055) (lf 1319055)) (node (lf 94905178124558541550600218) (lf 9371765743541136310324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101288663) (lf 9372081023002843512934) (lf 15101288663) (lf 15101288663)) (node (lf 3195139) (lf 7969732111551181389844) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3359035) (lf 882793494874718240) (lf 1630343)) (node (lf 12416524455) (lf 139646903238732) (lf 12416524455) (lf 12416524455)) (node (lf 125357547602052) (lf 9371954895824997842998) (lf 125357547602052) (lf 125357547602052)) (node (lf 909387) (lf 1022421579755667488) (lf 909387) (lf 909387))) (node (node (lf 3288473613) (lf 3457383) (lf 936845486496284720) (lf 3288473613)) (node (lf 3288703017) (lf 1135026961791287386) (lf 3288703017) (lf 3288703017)) (node (lf 12322920481182758551622) (lf 126450682986572) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507191877809) (lf 1022431477239513148) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780629) (lf 963864887183458348) (lf 10805780629) (lf 10805780629)) (node (lf 31339772698647) (lf 9297996777246626889772) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 1080987063388209236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249001689) (lf 5903633721598635327502) (lf 17249001689) (lf 17249001689))) (node (node (lf 1297089471455625232) (lf 1008906381149601846) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8389107765) (lf 1144013269854945332) (lf 8389107765) (lf 8389107765)) (node (lf 2089175) (lf 1022435872064864268) (lf 2089175) (lf 2089175)) (node (lf 3244301) (lf 882786897804951572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187973) (lf 3293509) (lf 7231952429390097743908) (lf 1187973)) (node (lf 1400971) (lf 1144027564110495822) (lf 1400971) (lf 1400971)) (node (lf 127008023109831) (lf 1080966172667117626) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 1022431475628900388) (lf 1859755) (lf 1859755))) (node (node (lf 1543675923) (lf 3482023) (lf 1153035866164822072) (lf 1543675923)) (node (lf 3959857203) (lf 1035953267547095140) (lf 3959857203) (lf 3959857203)) (node (lf 44535523156041) (lf 1026943867054456908) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 140752723623998) (lf 974899) (lf 974899))) (node (node (lf 12550627475) (lf 1135001672419213319) (lf 12550627475) (lf 12550627475)) (node (lf 100617327796375) (lf 963864884029325356) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 9298167937122211463254) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 1153018271159943182) (lf 1007707) (lf 1007707))) (node (node (lf 29140078370853) (lf 102260219002885) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 9371927873127721943092) (lf 8523341883) (lf 8523341883)) (node (lf 123709622460577) (lf 1022435872199081998) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211543) (lf 7674638250666331865110) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1153035864151556122) (lf 1138823)) (node (lf 8412526040113757855876) (lf 1135009369739460666) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4094042145) (lf 981884780365316150) (lf 4094042145) (lf 4094042145)) (node (lf 1099008066820260004) (lf 1022407285433204758) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 13624254603) (lf 3260753) (lf 1153025969352065062) (lf 13624254603)) (node (lf 97318390243469) (lf 138546787287047) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 9298122885732774887482) (lf 14027399365) (lf 14027399365)) (node (lf 16980484269) (lf 1022420481317765168) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182981059645284720644) (lf 3408255) (lf 1153035866970128452) (lf 10182981059645284720644)) (node (lf 93089501971846011145191444) (lf 1144040757645852679) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1008921229322158224) (lf 8265123242996786741326) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389566549) (lf 17181728872) (lf 8389566549) (lf 8389566549))) (node (node (lf 103364831690900) (lf 1008905281503756340) (lf 103364831690900) (lf 103364831690900)) (node (lf 12416622761) (lf 9298167914032467279916) (lf 12416622761) (lf 12416622761)) (node (lf 120410684874907) (lf 9298185957018279116896) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529086) (lf 1153003977911222292) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1155205) (lf 3244337) (lf 828750299346173984) (lf 1155205)) (node (lf 2751782949) (lf 125353386082380) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 1144014369366638646) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 1022420479841370138) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1216014781417381894) (lf 3539291) (lf 1153024870511509552) (lf 1216014781417381894)) (node (lf 12819243175) (lf 1008926172224684122) (lf 12819243175) (lf 12819243175)) (node (lf 14698504331) (lf 9372026955618059157562) (lf 14698504331) (lf 14698504331)) (node (lf 17114718415) (lf 1022424879901212728) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410071) (lf 819749699241558060) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 9297969755648862617644) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933397) (lf 1008923970718318676) (lf 5704933397) (lf 5704933397)) (node (lf 7986798647) (lf 1153018271025725452) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269911) (lf 837769595174993974) (lf 1269911) (lf 1269911)) (node (lf 9224227824150620029082) (lf 8264979113515059462196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101255887) (lf 1022398488668962828) (lf 15101255887) (lf 15101255887)) (node (lf 3416479) (lf 1153018271562596372) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335877) (lf 3506491) (lf 7969930276531855818784) (lf 335877)) (node (lf 828759099802173604) (lf 981897977390645326) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 56630687899719) (lf 9371972910223507357750) (lf 56630687899719) (lf 56630687899719)) (node (lf 614443) (lf 1022435873407041568) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 3260777) (lf 7010609525898806263864) (lf 5436219409)) (node (lf 7583703057) (lf 1144034161180262490) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 981902372551442508) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419117745) (lf 124807187071036) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14563942553) (lf 981879285827190828) (lf 14563942553) (lf 14563942553)) (node (lf 65424633159703) (lf 963864884029259820) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 1135032458745249876) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985273) (lf 1153006176531857422) (lf 17248985273) (lf 17248985273))) (node (node (lf 15100813457) (lf 1035927978779656246) (lf 15100813457) (lf 15100813457)) (node (lf 12685107381) (lf 981883680853753908) (lf 12685107381) (lf 12685107381)) (node (lf 6510288977) (lf 1022398488803180558) (lf 6510288977) (lf 6510288977)) (node (lf 3162383) (lf 6051225692985136201750) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253521) (lf 3227975) (lf 1153024869706203172) (lf 1253521)) (node (lf 26941055131661) (lf 119852807913479) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466157489772093574) (lf 8043708259921224646714) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941613) (lf 140754334023716) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3424627) (lf 1153029269363392572) (lf 10134659219)) (node (lf 3959840787) (lf 1080989263955099748) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434569) (lf 1144037459110920268) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023669) (lf 1022435875822960708) (lf 2023669) (lf 2023669))) (node (node (lf 14698111123) (lf 1144008872412823596) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925158) (lf 1035922479140995116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 9298194958719975735382) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 7674701296663068655630) (lf 2056411) (lf 2056411))) (node (node (lf 88255274378863047984037892) (lf 963872583764852794) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325111) (lf 9298185932829023305780) (lf 12819325111) (lf 12819325111)) (node (lf 843875) (lf 1022399588717477908) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 828744801788035094) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 548871) (lf 3178785) (lf 7674728322658879438870) (lf 548871)) (node (lf 125905424130211) (lf 1008908580172857402) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325175) (lf 9372080995515052818484) (lf 17114325175) (lf 17114325175)) (node (lf 1859779) (lf 1022418280415428628) (lf 1859779) (lf 1859779))) (node (node (lf 1646761) (lf 3440973) (lf 1153029267752779812) (lf 1646761)) (node (lf 33538124849165) (lf 125353251864660) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286983) (lf 963872580610719802) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 1130506871703568422) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3187075) (lf 140750105673788) (lf 12013723795)) (node (lf 12550856883) (lf 1144039658604183652) (lf 12550856883) (lf 12550856883)) (node (lf 62127843418129) (lf 1135033558256894028) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056439) (lf 1022435875957178438) (lf 2056439) (lf 2056439))) (node (node (lf 10805797005) (lf 837768495797583924) (lf 10805797005) (lf 10805797005)) (node (lf 1515577) (lf 8265105209906579554348) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 9371954915616207143002) (lf 15101272279) (lf 15101272279)) (node (lf 141304224653501) (lf 1153029266276384782) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335435) (lf 3227943) (lf 6789194540624220913696) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 8926167116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441185969377509408) (lf 1135007169977614390) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273252903) (lf 1022420479572934678) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797105876965343236) (lf 3473751) (lf 7010591507102250238000) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 139647037456468) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 9298140900131284402234) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 1022431476434206768) (lf 7584211023) (lf 7584211023))) (node (node (lf 47832447000599) (lf 94567060045829) (lf 1153040265150922822) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 1144046255673950320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 8855446074954330406990) (lf 1728595) (lf 1728595)) (node (lf 2072821) (lf 5903624713299868942348) (lf 2072821) (lf 2072821))) (node (node (lf 10805797007) (lf 1035926877187244037) (lf 10805797007) (lf 10805797007)) (node (lf 34638710399003) (lf 9371981911925203976236) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107603021) (lf 9298240000213807661152) (lf 6107603021) (lf 6107603021)) (node (lf 17249067249) (lf 7231844334202947633172) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 122887) (lf 3522869) (lf 7969840204539308245024) (lf 122887)) (node (lf 3825541157) (lf 131950321729612) (lf 3825541157) (lf 3825541157)) (node (lf 97926090784102505085681668) (lf 8265123229802647207990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807456308923179341512744) (lf 124804905369626) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1695887) (lf 3391845) (lf 7674728336952530599984) (lf 1695887)) (node (lf 855780697633505422) (lf 1035947767908483077) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 59928820162629) (lf 1026933971449659468) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510992464) (lf 855787289937690684) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 94566926090284) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 9297978762848117375020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 1026940568519524436) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023607) (lf 7674728317161321299980) (lf 2023607) (lf 2023607))) (node (node (lf 1237135) (lf 927841587722567734) (lf 1237135) (lf 1237135)) (node (lf 4094124085) (lf 98961684267060) (lf 4094124085) (lf 4094124085)) (node (lf 14698602703) (lf 1022408384273760268) (lf 14698602703) (lf 14698602703)) (node (lf 3211529) (lf 7969840197942238478356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598041) (lf 3473729) (lf 6789194542823244169252) (lf 598041)) (node (lf 10994520700901422022666) (lf 1035941173053407310) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 98531217821732469624815622) (lf 927843783054819386) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 1022413883442593828) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3441003) (lf 855785091249979448) (lf 11879456909)) (node (lf 16174686377) (lf 1135030259721961477) (lf 16174686377) (lf 16174686377)) (node (lf 14027448463) (lf 1135024762163740748) (lf 14027448463) (lf 14027448463)) (node (lf 1153054011731607728) (lf 140754334220348) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1270046982567772170) (lf 1035922479140667397) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 101717107957927) (lf 1080958476085723180) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1135039055815114836) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153056760913395896) (lf 720654012684435470) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 11208532131) (lf 1135007170716205110) (lf 11208532131) (lf 11208532131)) (node (lf 12685058221) (lf 1144013269855010868) (lf 12685058221) (lf 12685058221)) (node (lf 15101272273) (lf 1022413881966198798) (lf 15101272273) (lf 15101272273)) (node (lf 3178773) (lf 6936696430122569564182) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3293473) (lf 6936696432321592819738) (lf 286739)) (node (lf 125905692598437) (lf 1035930177802911802) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228358193) (lf 8043618185729653817398) (lf 4228358193) (lf 4228358193)) (node (lf 57731139018789) (lf 1022424877485293588) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812045835) (lf 3408207) (lf 7674638259462424887334) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 126452763508820) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 1035930175722389562) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 1022431475763118118) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 1153040264614051902) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1080990363332509798) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 1144052852273938508) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056419) (lf 1022435876628267088) (lf 2056419) (lf 2056419))) (node (node (lf 12684845197) (lf 98965106819124) (lf 12684845197) (lf 12684845197)) (node (lf 3825655833) (lf 8412697176895033917484) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 9371972930014716657754) (lf 15101272217) (lf 15101272217)) (node (lf 1153060609606910140) (lf 972855591817641998) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1597603) (lf 3244331) (lf 7674638256163890004000) (lf 1597603)) (node (lf 15503532199) (lf 119852807847943) (lf 15503532199) (lf 15503532199)) (node (lf 13356277955) (lf 9371873831031705026614) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 1022435872735952918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731940491) (lf 3227993) (lf 1153022671488221232) (lf 9731940491)) (node (lf 8707655931444491223180) (lf 1080981567239487574) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214723) (lf 8855446063959214129210) (lf 5302214723) (lf 5302214723)) (node (lf 16175194343) (lf 140749300326448) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256777044238889312262) (lf 9060384773) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103915996995733) (lf 1144052852273938439) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698602707) (lf 9371972923417646891086) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 6493974566855176880140) (lf 16980549813) (lf 16980549813))) (node (node (lf 12819112087) (lf 1080962875676033076) (lf 12819112087) (lf 12819112087)) (node (lf 32439015923739) (lf 8412535051706494795828) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389402709) (lf 9372026978707803340900) (lf 8389402709) (lf 8389402709)) (node (lf 17248952545) (lf 6493992585651732906004) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1171591) (lf 3277113) (lf 7305793446681575456800) (lf 1171591)) (node (lf 7046897705) (lf 138546787221511) (lf 7046897705) (lf 7046897705)) (node (lf 109964384813188) (lf 8412724203990356328502) (lf 109964384813188) (lf 109964384813188)) (node (lf 909421) (lf 1022418281220735008) (lf 909421) (lf 909421))) (node (node (lf 3288473615) (lf 3539301) (lf 891809490222497840) (lf 3288473615)) (node (lf 1071961176731336846) (lf 1080983766262743130) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827885064449117683724) (lf 119852807913548) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312604388730732592) (lf 891816086956720188) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780631) (lf 94563637493765) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930791) (lf 8043618180232095678508) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 1144034160575987796) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1153035863212032012) (lf 16577781975) (lf 16577781975))) (node (node (lf 1318945) (lf 100064618512438) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 1026919677798481972) (lf 68723570860085) (lf 68723570860085)) (node (lf 2089179) (lf 1022424876948422668) (lf 2089179) (lf 2089179)) (node (lf 3326217) (lf 855765300040679444) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253511) (lf 3195205) (lf 7969786163542802956324) (lf 1253511)) (node (lf 11611234443) (lf 1135020364721520718) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 1008908577555447866) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 1022421580024102948) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 3408241) (lf 7674737348549831868472) (lf 14027202705)) (node (lf 1080961228892078224) (lf 1144037459580928096) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 13893165199) (lf 1080983764853276748) (lf 13893165199) (lf 13893165199)) (node (lf 958515) (lf 1022435875420307518) (lf 958515) (lf 958515))) (node (node (lf 1269899) (lf 1080958477629521964) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 8265069181109560524844) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 8855419057754612645974) (lf 16577650839) (lf 16577650839)) (node (lf 2056315) (lf 1153012773601722382) (lf 2056315) (lf 2056315))) (node (node (lf 12013887651) (lf 102263507484730) (lf 12013887651) (lf 12013887651)) (node (lf 1135011022429913260) (lf 8412697181293080428596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101206689) (lf 1022424877082640398) (lf 15101206689) (lf 15101206689)) (node (lf 3293461) (lf 6936723451720333836310) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1153024869035114522) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1080966174210916410) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228259873) (lf 9371783759039157452854) (lf 4228259873) (lf 4228259873)) (node (lf 107598678058756990325784612) (lf 140752723279892) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9597722763) (lf 3178833) (lf 828753597881057318) (lf 9597722763)) (node (lf 95119232770189) (lf 131950455947348) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 8043744288718243676218) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 140754334040102) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182836929063844724740) (lf 3539325) (lf 1153030369411907652) (lf 10182836929063844724740)) (node (lf 33538930286613) (lf 1135033558995271782) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353737) (lf 1135020364117213262) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224480056518695862450) (lf 140751448006736) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684796045) (lf 98965106884660) (lf 12684796045) (lf 12684796045)) (node (lf 12416639157) (lf 8412724198492798189612) (lf 12416639157) (lf 12416639157)) (node (lf 14698569931) (lf 9372026973210245202010) (lf 14698569931) (lf 14698569931)) (node (lf 14093884496544902529086) (lf 6789077440436839301140) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3457325) (lf 6936804522011184791584) (lf 172037)) (node (lf 15503646887) (lf 123154362794060) (lf 15503646887) (lf 15503646887)) (node (lf 14161600707) (lf 1035927976699134006) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 1022413882771505178) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1171471) (lf 3391835) (lf 7674692308155511570480) (lf 1171471)) (node (lf 11879669927) (lf 1135024762902249558) (lf 11879669927) (lf 11879669927)) (node (lf 14698537163) (lf 9298185936127558189114) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 846777891659677752) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 810742499852582956) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 810742496564248620) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 9372026966613175435342) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 7674593209172499939340) (lf 8523800663) (lf 8523800663))) (node (node (lf 1564833) (lf 1144013270325116980) (lf 1564833) (lf 1564833)) (node (lf 94905178115550791936065562) (lf 837768491838160948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101288655) (lf 9372081028500401651824) (lf 15101288655) (lf 15101288655)) (node (lf 3227907) (lf 6789194534027151147028) (lf 3227907) (lf 3227907)))) (node (node (node (lf 139271) (lf 3391803) (lf 7674737335355692335136) (lf 139271)) (node (lf 11879653541) (lf 139646433067015) (lf 11879653541) (lf 11879653541)) (node (lf 125357748953220) (lf 8486529194683838267446) (lf 125357748953220) (lf 125357748953220)) (node (lf 909355) (lf 1022424878290599968) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 3178857) (lf 1153035865627951152) (lf 5435957261)) (node (lf 3288702993) (lf 1135026961187028999) (lf 3288702993) (lf 3288702993)) (node (lf 12322920481182758551566) (lf 131948912214092) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419347153) (lf 972880880249536572) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12416393365) (lf 963864887317676076) (lf 12416393365) (lf 12416393365)) (node (lf 30239992635415) (lf 9371783753541599313964) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419007622332438) (lf 1135030259721961556) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249001657) (lf 6493929531958414721038) (lf 17249001657) (lf 17249001657))) (node (node (lf 1319065) (lf 1026920777309929477) (lf 1319065) (lf 1319065)) (node (lf 8389107757) (lf 8265069185507607035956) (lf 8389107757) (lf 8389107757)) (node (lf 2089167) (lf 124803965845516) (lf 2089167) (lf 2089167)) (node (lf 3260685) (lf 1153030366190682132) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253509) (lf 3342661) (lf 7674674287159932289060) (lf 1253509)) (node (lf 12550758563) (lf 117656804573268) (lf 12550758563) (lf 12550758563)) (node (lf 7896134315035445444742) (lf 1135009369000869946) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 1022435873675477028) (lf 2056363) (lf 2056363))) (node (node (lf 1812111379) (lf 3539313) (lf 7969849227131725791292) (lf 1812111379)) (node (lf 3557187603) (lf 1035953267681312868) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412365) (lf 1035951066443415628) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 140754334236734) (lf 811059) (lf 811059))) (node (node (lf 12550627467) (lf 1135001673158066220) (lf 12550627467) (lf 12550627467)) (node (lf 105015642742935) (lf 981879282807242796) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 9371954913417183887446) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 7674674275065304383502) (lf 1007675) (lf 1007675))) (node (node (lf 55528894308389) (lf 102263507550266) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341879) (lf 8855446060660679245876) (lf 8523341879) (lf 8523341879)) (node (lf 141302345441441) (lf 124804100063246) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227927) (lf 1153018271696814102) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 6493992592248802672672) (lf 1204359)) (node (lf 1368103) (lf 1144016568860000314) (lf 1368103) (lf 1368103)) (node (lf 3825606689) (lf 1008906378532192310) (lf 3825606689) (lf 3825606689)) (node (lf 1099004218327990436) (lf 1022408384944848918) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403045515) (lf 3342673) (lf 1153029267886997542) (lf 10403045515)) (node (lf 130304007577765) (lf 138547525812308) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270277) (lf 8265123232001670463546) (lf 14564270277) (lf 14564270277)) (node (lf 1135039063399366828) (lf 1022421580829409328) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 12147925139) (lf 3441023) (lf 972885278631592004) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 1144040758250029158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080978823360086160) (lf 8855419053356566134862) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8389566517) (lf 17181925480) (lf 8389566517) (lf 8389566517))) (node (node (lf 103364831690892) (lf 1008905281637974068) (lf 103364831690892) (lf 103364831690892)) (node (lf 12416622745) (lf 9371954890327439704108) (lf 12416622745) (lf 12416622745)) (node (lf 1126020317460381850) (lf 9371972933313251541088) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249067199) (lf 7305604288900155785236) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1220741) (lf 3309873) (lf 1153022670414479392) (lf 1220741)) (node (lf 3288670247) (lf 126450682920965) (lf 3288670247) (lf 3288670247)) (node (lf 55531042021443) (lf 8265105215404137693238) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498697) (lf 1022421579353014298) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187983) (lf 3318163) (lf 7674701315354766327856) (lf 1187983)) (node (lf 11879637135) (lf 1008926172358901850) (lf 11879637135) (lf 11879637135)) (node (lf 981897982089117834) (lf 9372080998813587701818) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2089199) (lf 1022425979412856888) (lf 2089199) (lf 2089199))) (node (node (lf 5972893719) (lf 837764092583575557) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 9371756731943835041836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 1080981565829988436) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 7674674273965792755724) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819062927) (lf 837769595309211702) (lf 12819062927) (lf 12819062927)) (node (lf 9224227824150619963546) (lf 8412553066105004310580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843415) (lf 1022399588180606988) (lf 1843415) (lf 1843415)) (node (lf 3514795) (lf 7010591491709087449108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3522875) (lf 936836690403262496) (lf 204817)) (node (lf 1400875) (lf 1008919575289135182) (lf 1400875) (lf 1400875)) (node (lf 56630151012419) (lf 9298194941127789690934) (lf 56630151012419) (lf 56630151012419)) (node (lf 109412288176133264657432618) (lf 124805308022816) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 3309929) (lf 7969840217733447778360) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 1026943869269082208) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14027448523) (lf 1008923970718318668) (lf 14027448523) (lf 14027448523)) (node (lf 1153054011731837136) (lf 138001326604348) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14564139161) (lf 1008900883457245228) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855654) (lf 981879282807177260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384967) (lf 1144039658134208596) (lf 14564384967) (lf 14564384967)) (node (lf 16443449529) (lf 6493974567954688507918) (lf 16443449529) (lf 16443449529))) (node (node (lf 1335331) (lf 1035927978913873974) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 1008905279020630068) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288929) (lf 1022399588314824718) (lf 6510288929) (lf 6510288929)) (node (lf 3211535) (lf 7231817313704694988822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384593) (lf 3260743) (lf 855774096133701668) (lf 1384593)) (node (lf 33538124898317) (lf 119855827861588) (lf 33538124898317) (lf 33538124898317)) (node (lf 8486466157489704943750) (lf 8265069188806141919290) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 1022413883576811558) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3473779) (lf 1153030368875036732) (lf 10403094675)) (node (lf 12282405043) (lf 1135032458745249797) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192783) (lf 1080989262411497548) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056437) (lf 124807723941956) (lf 2056437) (lf 2056437))) (node (node (lf 12550627467) (lf 819754097153851444) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651925142) (lf 1080958476085788716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103971162662587912732344344) (lf 9371981935014948159574) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056379) (lf 1153025967741452302) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414891845003001860) (lf 963872583899070522) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564859) (lf 9371972909123995729972) (lf 1564859) (lf 1564859)) (node (lf 811075) (lf 1022405086275698708) (lf 811075) (lf 811075)) (node (lf 3162395) (lf 7010609507207108591638) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p38093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48de07282cca4670fcc6324bb385ea0be45d9521986c2247c425c90510953c7e39188fd920a23f437d48af920622ba786c8070fbb241c3ee4f03915e3b7e481880a9da30fd41fb8c149d2f09841e491a29cc736642d38d0e974324243e94a1182ba283607580888edf168454f4707941a2e8438787070cda1bfc37086df0eca48cc12d80ef0ede2844044917700aa18d47318b168edf1dbc508c04100863c7c73e860f1e051dbe07786ff0e0e1d9412d82d3246602248bb866d0e1e1c1c31a80550e361a1c37f8765070e1dec3b7877f1cc6284458f83cb07ea10848ef87829cc73c7c74b86271e1928365d0870f0e0e19b437f92192466283437086df0c361d9430e825b01de010c04491771cc61dfc77383d707aa0f2c4a18213130d398e336870f0e0e18d402a877f162e28747318e8787920f1c4bb82131369398e76f8e870c4e3b42506cba10cda48dc506825b0dc12e86383866d0dfe1b7c5a9c4a10ec5283691992190cee19b43bf8b530dca283465b8b011606022407482b1174128363bf8ee71d6a0f2c20e8a0d1416398c91cc0ed01112d4e91992190efe48e477383d707962d4c5068a0b245148e691992190efe32dc5808b0301120bb45d0cba107923b9a91bc7070dfe1d9291ac0b305612efe1ea83cb177d48ce38386ff0ec6057c3b24ac5958a2b0c044523180d607f4916c8190f8d488617283eea4334864910877d245a16a42d98cec88af010c22b47cb8f96046447587eca45f16148cbc06b232e22c2916c77d1a8e16ac669522b8f92240c44d522985da0222913c04f05a1206e481881aa44b2c1c5858088a4331c3c336877f0dfe4864370861d05360fba911c0e5011148863be8d8d1aba169c680521f8b4e357290ed13d0841486e0af8088a4331c3c383872b0eca0ccc30e521784c20f441da521585ca484e35a82cca42304f40a58552a41f14bc21b8476a41b47bc2cf867b0a6e14d4137826b006145160b883e1228910063bd86bf0801482e3bd87490d6e1e82904c77707f22302131c26104c607ea903c9051149223e35384f90cbe223c26a520591862252901c15f04b648060778088a3ff21ac42f48d591ea23528d1c77707f2468a23ac4750c6547f648c885523f71dcc3cb86f5076147e63b9873707ea1e5a8fbd15f121547d63bb83f3234547ce0778525010e0bba446c91b111946962fe91a4a3e31cd43548794a3df19cc388859ea3db118431451c78efe23941e09137061a0c3c8e347ff920e1ffa89ad19700d523963bf867904ee09e489a488f91ca243c4474851917e21428f5c52d0aa51f0e3e18830a3d31a943ca48e991d2197a486c6b505911ef63de890ca3cf13e436551e58f86242c3c151e384e619ea8eac17123a91e6e3b9879aa3c31ab43cd51df921a243c43251dd8d6645ea460c7390f311efe3df88c0a3b71a948ecc7390f29475e2bb8552a3ab1dfc18383fd0779474e3bf83ff0785474647686ca897312e425a8030a39f469c8e6c7730e6a1aa43cb462d8bfa18b2200c4010f41472e20387a091c71f0c471865e91771efc45d47918efe1e428e4c90f116d471e25e84bb0061148629088b6a38b1a1448c87c311da470e16c86c8a383234c48f51bf8c0e182401851bd8e6e1e52444c8f5111146ee486890f11dd46e689d88ec8f230f943c851b78d4a46d63b98796a3670b6436551b18efe0ffc139919ea35f180c39686990c3946b63bf919ea357031c13983ff059946a63a9813306fd469e8ce891891a724144695141a282197a8d2c4610c59468e17c83b0a34314a42a847958ee61e528cfc1710785467648d890aa3371aec11c519981fa048a8cbc8eb0f9546562178478a327010412881e704310d261b583a0867f0cfc3828348a3231fa4081c9091011040608181010e2d463e18083baa31b0bfc1bf51338ea244ca8c5c5590ac21c5a81ed03d204e093c819503d8496093481e5189a312418c249905ca3131254248905ea30f00fc0ab8088a30b1814317867aa307079c10b82150e620d0a8c0c1e7042d45fe395834288a3180c3038450a2fb094c12882aca0af45f482a848b20bd413e827848509064142827d0570916413a275c4eb086a11da8bec493091e41428bdc77f04da19ea8b9c26922e545e601e82a70169407e1268249203d45de0298255011145d624c84e30a4545ce35d82caa2e31b14830516f85420bba8b6c3a122d71cac1a35169832206541a34819921220628b3c25100a6079c11c4879920e21e28b2c7790d321cb43c5516391fa241442c516180fa16420c0c5290aee15420bec17d030200c28afc91b10a914863de891c8a37146c0408520a2bb031c16651498bf61c8c3459148a2b70e24211515986020d1a8abc3ed0d3a45563bc8790a2a71de434e83ed0e4e1e2a6b0c6030c3534163fb89030fc121a668285ad1ac11f063e08868a2a3127c3b1514b8e3e1a3c1ec8782a28f1dcc8a848578ee6452c3e1890b228e215c3de891d22a31e643cd86eb0c9e1e0a8a3c3b30dde451a8a7c91d229b243c42b514b8ee6215448c83b30dea1e628a4c1f90c31451e1da86510f05451613683bea287197c48e9141921e239289fc42f092e1ca4229513d90c644ee48d8918a2731efc49151378b3e1c541e051358b3e14d429b8030a267181435d82370c7544c6253846109a944be03e808305dd) (ReplayFast.packedGroup 6 0x48e01f81228c3b180c30e461f8c06187a31cc6050c7118de30286368c6b181431a46338c0a18ca10ac04104290876020821c8433010410c421b8082086a227c043089d1156021845488a7010c22943bb8efe0eea1dec77f07790efe3bf83be87831dfc1e0514b8ee2452a310c6030c411e3e3bc878e8f171de43c547898ef21e22940c77125014676020919ca55b1a4c92e52758d2e49d28f7c77d23dd11460218450a27f010c89f4f35850a0a0479a47b38f66004a955c5eb0b214aa603581170fd21f1a21bc47b0c0e10dc38b52a78e2e043c95052a58cea09e413b87170a6714c42998030a547412488185e322094a8633a92a0a22f051401d9116a54319cc94dc0a1237d4a661be81c907014a5682490e1083e42f289cc1a3033a026405a48958d5218aa3cec7730d5a135c3ce913911294a3613480e501d20b2c8b382aea5171c043848762a4c7181411b9262a5131ca4301861d0eca096493c52878e521d8a942c68b03f20a2a940c7750ee63662930c7450d6611d63028474a243129c27b84d69afb1cd439b8d7ca13f0e6c930476da13e448230dc72922a2186a3b5c76b0dfa1db293ec5f9249f163492752798ec61d940af83a0a4c30e64044519f8e8e0e643b2519d80e2008410c518580a2014c1c24a0f84c20fe48d1885f90be21ac94048558ee246723e1c7c310a926a6420831f130b0e1c3b249198a920c923cbc71b0d0e1e0e3b887828e67181493144dd8e82499a15bd27924ea1ad439987710086497438389a924fa467c48c8a0b1342259413083f524e2276439c91a310be21ac49291cd0f2e2bd435686050e8618d48fe8a630dbe18cc15b84dd23092466399919f24ea26a493e87710d0e1c6c3c1890b123624649388985141e47961fb83f51379283e0208043250a42024c2d27524fa1dc43c1890b12362154021925d07e2473c4c286050e864a6a4c2d27d251625a493b8a0e9233246442a8733233e49d44d4927d24f2261449b83ef04c2468c1fa90f912fe1d1c943519f8e6649d44d492790086497438391e524e249848cf527d87ae0f2c4a0519f8ee2010c92e8a1f160e25ec4f483cb0d0e1c6c8cf51e58d6a1dc44d08985126e26dc343871b07961d048e5897f233f479493b49a9a5221ccc93c840124fa09cc94a804324ba2684343871b233e1d0c3a389a9251a25fa8cfc7330e0e49e4200927d04e64a543b8804324ba268438d86870f06242c48d8919250e467c03b80790e0a0c1c1d08764a50f0fc48e689a90c0a4a6a200c741080149e618992750e660f54943927907de3b8a943c73307aa0c4c93a807700f21c1c93c83ef250e0e8494c528787aa49d435a804324ba1d1c8e59289250e2c1c50583f521f14a1e1ea8041250e41f487c81f907ea250294fc31f05164a76422883791ea20da944c3d50e3e49d4021925d07e24a6c94483d50e3e01043439287239e41f40fc8968a50f0104943897aa4f31c1c139927907fe4a74386919ea53b01dc1898079074209cc38387650e0a467a944cb072512259294dc6b50c6a0af48fe5299807e010494bd07d1f920c64870527984e61c1c93c5295807a01041e283d7251e0acc49b5293807e01047058e6d06323ae2948c3dd251f00fc020872b22b14a2e4ec871b251549f601f8041136e1cac93e513da27a108a946c3f7239d4a2e4ec89dd0d0e473a931c74324c54a2634791cf15e94a1e0fc907ca3fb1abc370519d8f0646748fe5285a222183c884489391ea224a8f2d1e510a9493648b87c10841473e3b891cf0f05445e2a3924ca13f427c3139116a5070c4438b52718e5649c2940c925239949fe418828aa4fb0c041ee8346a4f70c7c465c8cb11ea211293cc30707f6467a93bc261079247d293ac03d00820b9413482aea4e723244828834a1c70bcc1c4835e9f973f2c18c90e2a2c7458c37d5271807e010417f8397068949be0fc8e6c8e671ccc0208e7b0e66010c92e8b011e02183c78e526d847a3a4a935c2bb05820f0a922c06b248a02b2288c6b30a221b7a932c6b504e60fec16847338086497458087330e562a6c0209265149a49a62229086a4cb26cc0fc897305ca4992933c6b10f41499601e80410dc219c415752638d5e18d2399c7070e662cb4930c7410d62102c3d0525fa2be218a399c73314de1acc36f8511149a2ba42d68a9a914b1d142c387628e671ad492f8ae90d5a1dcc36f84f3149a129c93084d51122225448288c3114a248c93187630e661d1c3ce83f713c9498e2ba858715662a6c39b91a0a4c3116493187630c66161c93052638e861d14930cb1308c22aca92fc4d10bb61ad436f807500f6147292ec6030e52186a73ec8f51195376e75a8e7d0506376a05ec0470179496e35486288f93240c3e4806a9023227c0ea8861102148ae915806aa45b01ac91681faa4b31c6c34385fb068a0d0c0f983c50c261e0c92bc8c9120a244292ac15101113c0e7818582a4a70e6c044525191561fce48387f2a49f163c0444a0d82b6283247dc90f11f61bea3e5c7cb00d53b7e0ea8edf0fed49369238119249722b43f4c9090fd149262d58cfca48f12342c2524597421f1a920c5a52481490e6a285b319d549062d585a919a148fe07a812a8fa71f4c91f8cfb0b4e355a91fc5a10b4633623e9cd8519e216b46a6410382061f4a91ec519011148ee02780530595)) (q (ReplayFast.packedGroup 6 0x42c38b539381ea04629c8c7eb10794e3e0f58218a71b045c00480a4a7171ca430e5389903e1f629c3c0f702314e163fa93838fd204629c0c009014d4dfe07a81190fce1fcc473537d844e4dee40a8816a6f3207c3f7537786aa07841135373811a4dca9bacba10fbd4c9e08b932702554dce05d936f0fbd4dc607d816902561fdc401536f9742029a9b6c08f014a4dae0b493698ffe1f428fdd13b22be47ea9b3c86510c6453489d91faa6cb1c4c3848380a6c71ddc9af93619192216c49091faa6bf1bc437b935da36a4d6e8a783b0a6b3095c10c535784b2085a9aac2f326a70e2418f53518e8e0df29a7c13b267a03ec3f087f702554d365e083c916794d2e1e983c716a94d2604b80b4a68f14b42948d4ca68b2d441eb8cb0a6871bd41d8534181f604a299fc0cf019a40ba99ec09301754cee06d80d11ebd3ece01b803b00723eca99cc54502314cde40f87c6a66b1f1c41f864ca6671a3c38e8782a663043c018491b892e246a997c1e103f54cb614e821696670f5c1e583d516654cae13683bea6370c1c98d5329822e4c9e3f487f4a64b210c190532385e61cf297cc27325f14c861249134a63f1a2497e531d85ea0f1c1d9531b87f609cc1e153198d3a0f8c3c553098e8e4c2298bc23707094c561c482f306c14c4e1cb930aa62309b41f083ba9903320427b8c74a61f0c1c38b53098e564c2223ac6b90e9e11d2986c1f90e46184a985c2ff22fd23ae3a686bf11d54c261cb8766a60f0bfc1cb8340a60b09a4158530384d20b32980c0d301594bfe0fc831ea5fb111430c52fb84260d1a96cc3dd06024b6297cc3dd231d2f665e884f717b1456e1ea915aa3db1cc48f652f78e9e1c5a97ac7311ac14bce3468cf8a5e3025c01852ef8426187239ec5fd0e7a23f2976c301077909e613c83bea5d71f243f051d78a52475a974c2f907654b9e42386faa5cb01f4292526b87c249aa971c7e90f894b8610992df8d36188296ec179238d4b6e1f69154876b0f2413083b4a5b309cc1e0522ba456143296bc20905594b563a192c6a5a710cc22752d18d1e0f5c3c152cf8e4a23f2966c86b11354b2e22c8632a593469c3c152c78d7618ca962c1eb04294b0e2178476a58307742fc52bfa0c2416e82d84d31ed14af60ab83a0a5771d8c39583a0a573111c95bc86100d54ad634c872d0f114ace47d891ca51b09cc16851378d3244da935c26d0781496e1ee83c0a4b3096c1d052458f8e48fe4158222a42f0b3416782710471483612187c8a04b40943139062941b1a2450651ed84260d028e5c7b50fbd460e096916f8fe61ee289bc72d1ac123361f2878c9147228c46648f389ee23ca898c25704393a1e3938764941b11143084891912226a69038550923710bc23d490f8e4626a2484c0352489241e3b89258920b1df4906488f894e223a481c2e32519240602091828c37180c30d48ff8e7647b247cc3cb1d0d23d63bf913691e71aac89848958bfa2252475c77b239523a63bf926a91cf012491f48e18bfa496a46fc25b1419098e01c826291bb1ddc90b434982a20d22460c7731181236e073916e876b1ddc1da46118bf6184208bc037022d18a62fe8628840300e410041fd807207f20ffc03903fd07ee01c81fa889300ec22444478076111a225c03b089502a601a80a8815700d405540a5806a0292053c035014d02b601a80ac825b0124096412b809204aa097c049025d04a60248128823700dc08d40b9808e02e205dc047017508960258224844f012c11342238096088a115c04b0455047601b811c889b00ec22642038072080a114c04b0451046601b811888cb01342324467809a119a231c04d08c511a602684688f331dcc3cc462b8bfa18aa419c90f1065231e48788c68f9f246c3e747cd92361f32468c91b11a1004e475801290e723ac439482991d620a240ec8eb10391f5e47587d6918723ac46e47e391d61f8a44ec8eb113921fe475887e8f6f240c3db487d9206236a438c90310e1209e48188268fef240c3fb47eb92061faa435c90310f9211e4358846907721ac41d48a9918622a2451c8c31145222e461888a919323d447448bf91ea23ca0f2c90503c9210e4828842914324144504877920a2322430c86110ed22d643088e0913f218445a488390c2227a437c861110520fe45f88de905f22fc41f482b917e20aa40fc8bf103d1ed648487b4904724244374801921220023d9c9070f65205648388228df7240437d481391fe1bea3e7c8f90df5197e473865e84cf20bc13341e5902a07923e6c81303c901ae3e7806a8f8f1f3403547c58f8e01aa3dcc7c500d5004e3dc80128f771eec00947b78f6e004a3dac7b500254ac649291b4916f247448788b70b2947863b991e087631ddc1d843b38eee0eca1dbc777076d16563ba85948c2717ec30946178bf6185a30ac5fb0c2918662fd861889bb1dec26e52678ef6499a383c7790e0d483e02a920ea28b1dfc8a2521584d248528cdc0532335466601f9198a32b01548ca51ab8d8246aa957c6ad2379463e3bf918e89d70154275518184a246028bcc0e922f108e6029823888f7015423d447f80aa11fa23cc05508f111de02a847688fb015423e47a18ef61e8210bc041042d0f0e3bf83c28b3f1df42cf478d8ef21e320f8c60903e110ee303843a8c77181431d413580a204d205ac03d0169) (q (ReplayFast.packedGroup 6 0x8f40f081fea6ff04e49bf519183aa464408c54df892e13bc96154dd8076123489a54db893a113aa6cc0930171535e20b84111d3953563078d50a9a745f415e837f04715346a688e9d083e3ae2a68c41b083a3a62a67c09f237d4d3e066934ea96f19d4a5b54cd872e50faa65c05100a64d92a64c0c30141531e95094c5818646faa61c16d298305bc8df54bf8262043aa49d4931cd23ae418d8e06a97b03346f952db8d3a1c0496d54bb9bde52e60d98ee8a96f0acc9ac82b0a96b1b1472d54b39bfe051472e54b18992035c05654af862e050c08b54ad827252ae07a8128a9531c243898385230a04c495054a78e121c4c0d981ad070952961608deea91b183c7365489a9123bfc2458f10a4db52349368e78a9470c6c99754a182920504709549f808200f4159549d81a6526e04780a4a6b3180c3049358a93303740678df2a92f06d4168549586362f82a49d4931c160c547005493862e0c6473654919daa178c76c548f888a3b32a46c2490486399299bd3370405522e01d80391ce15226249848f1df548b60f0922ca90f034c06d8dd2a71b1fa49c65485806e00ec7075483866e50faa40c04b008e3792a3fc6c5105d51f6a3e8ead047e3a4aa3ec24d048639faa2fc49b28bd51ee07b9116a8f338342a38ee8a4a304ac928857ea8ef032c89a547581a6023c052947382060752a1fc6030c1250faa38d15f108151be2728478a8db183c72b546b827604aa439c8730ff151a602680491c55519e38487110c0a181c2b984e308f15156a3294551cb951962f085df1e1d518e72b85471cb95176a2e8e4aa8c320fc3e3545f8c0a181c2af847aa8bb189c72c545b893a114aa2cc63d1e390bae17586e0a8af0d5470d54558bba396aa1bc03f286d514e3848713080a0dfaa28ce791c2a0c64761444d80d62184226544f893a510aa26c6030c0a357c6b4863d1ac90ece48e914d0765512e0d6837ea8933b0c20f8eaca88f39a43078ebca88b180c3028ae315c218f4572544381d21492a20c0e90a392d4e384870116a550fe12c8218a87b1c8c307831ea8773984762841f1d6150e617286e0a86f03fc04c91bea8671cb48aa52ef8e624bba2b8c0490ae23d6a8cbd1970afd50be33086690599509e8c994290c631a6c6b0462f82a6159409a45718ae21cac0258f6f0c5e0dbc7bc8571009a3e248cc8f51227e1ca47c391930c623e4a544c72b233118be0268f890ada18ba4d1c873116118be2b8804b1ede3e4c4d18f91151202140438135005603f431782389513268c7c88f93151250cc09a4a898ae201347c4802d01fa11ec317cf51009a3e240258f6f0c5e1bf4395913f0e52509c7c38f6d0a8e183c54449a3809a3e240258f6f1f2615c40a9813501fa1cac89f875f0e523d447c38f79232618c67b683190c1e268a2b8c04b1ede01347c48dfb1bf215c40a98565093650bc09a802d020e18c423d542f86f20dbc3b245718ae206c47b44571809a3e246fd8df9286e15aca17804d1f12012ca158f6e8ad715ac2b88716a86f012c7b79437009a3e241ba81ed285608e2a1bc25304aa50d67ba841f1ef150c640487e9022d50be0258f6f286250bca19c1510ed550c61bc836f0ecd50be09a802b0ed650b612a8238a85718c43b15199829a4662a14c1e70429509e8c98634a84b0c3413b83baa8471d0c31946db8eae1d7438b46d58db61b5433d54218c9620fc3f7541f8a5a1652a0ec7392369087612c821ca83700ac10c53198e4e4c62a0cc6af0dbd505e3f18804a82b1d1c1bf54138b2a22ec49192aea8234b243ca46e983f24b9a373c6e90cc21b9a47fc5fd11fd503e8f7867a8b331c542cc88e50785503696891bb2385502e179873f0f9d412e817904b082640eaa04c7bd0f054c3e3a3930ea80f129c26a530f8efe4c3aa02d1ff2561500e31e86a3238550068da865707614ffe16c828aa7fb1d3c31953fb860e0eea8e1c68523854fe632c83af11f54fde4648812a5cf4d5417992e6a2a3454422b53f588ae432a9f9c6a507ea4d8a9f8c461255e248444984d4a4bf497c21053ef8ef61d349f6c2ff0e2d4fae16c8420a7d31a9434185030d8d4f9e13083b0a7cb1c341a053e384261a6c15648c7918e23ba9f0c83b11ed4f7e182811f06854f7631e8610a7b71c2c3b453d98e8e0e5c8c653d78e3e0f3c3c153d5a3721e529e9c1590b214bbe34d92eea7a346e43634da190d236829e7d3cf27a22ddc2d28b80a7a316842d78b92a79f2de45c685a917394f360a8875f0eb218d41b793cb826a041e08481070e2d1f9643787e4a79309c411993c78d760b22408c0db1022142a9e2c30306120e829d5c483085a04649d58446a787189c11253c181b64efe40581d4a77b1fcc09453bb806a035c3dc53b981a600d402480f50f954ede19b8122a76b21bc3fe482f8f8e20bc16f52318486012c01c81e12462089440a88170f72190c0fe5397a72e205a9d9c44710c21f6a95dc4a1010e021495d53b181de14929d7c087010616429d6c129001e088a9d5c8610fe14ea64318422a46300e4320863d24614e9e043807f0a454e9624487c8a7471a0438f83d50f054d4617f9350a7431d4435d82370c694e7e333867905594e7634e83838e5e45521bdc3830e1a0dea9cdc14501ea153c09653998046113a9cbc81504494d2606f9348a72b04643f587e08217) (ReplayFast.packedGroup 6 0x5c4ae555cf82e24c6aae6c8d50c59572e18383fd0785474e13991d2ab93238c47655c78d2e1b92ae2d081050e3d129f2c6fd27c94b5e13592d6ab87570c1fa83f31879570e64a83f71815570635d8634a31f09cc8c755bf8e7244ec8af91b50cae47d2adec6870e36184a11ac23503e156ee10481f0ab7305c4adbc30124d556d61e3867f2b5e1f0c9f355b38d4a0f4c16c94eeab631ea43a087a0ab5f07e413093feab5b0f2c3c1890b22be0fd439c91f50cae4b22ad0c90b0cae5682ad5c2690d2e19ea8eec697096e4772ad4c83b122d4b2696491b4a47b145c91e53e785ea0f349f35597802620140b451438ee6450aabfc6812b2d268e24689a2a70705149c154ff890653fa055c23d0155539e12194e68677055c19d5191828246429e6c60527994a963bf92a4886f015421b488f8d06223aa02c7392809550e24a957ea9e30f24a784edf81f63b7a9cdc4872735550607d9542aa1b0344aa053f981a654329f8c13b03a94ee609d93b8a6bf1ab49f8465b8cb64fe2329c65326bd24061288900ab3b0be4ace541d8d4a50723c7c6950f1d561e09f9586aaf71274abd523980a248e2148c143052155160689544a9f70344a7d54f5891e53d2a74c13f29d113a606884e8a94708f4a515475827651d2175c69705d5569e0a08118a6e7032c9b953c384864f0a0f2c60103c91f3630087ccab23039cac8558d82a65632a7ec5e729f9540e2fa9502a65f08f499754b78cc652da9dbc157276d4d461cb935091ff1aac47f532d84ae4cb299fc0d1267d4cee06e933a912b1cd444a48e78272239a470c73511c1236e12d88da8ae3011c2b855a5893e1142970c73125c14b0e24b92c28e0f19943835195892e46528c0c0412301568e36080c705a150161fc94052345567613083f90761450e2fe9143239955de1829576ab2f4b24a0e5319a63235543418cd0a633565cace8c8b2632568aaced5970cfa2a0c54095a517be0f1c17a95a707da355c3438d512b3a1e9cad4524b828a492a982c2e5260956a635887410e52544430d876525120bb484f55a7ab4e568ead18d56ab4f56945ef82f5078e33443448d5122ca1e94ace55a5ab2e334434492ef1aa1568e3468cd08f1f0fb43d2878eab3b56746ac41d783b2075c04455a1a2be0ec2acfc11f068d56761fa935d0e721cd4acdcc3324c6354aaccd5210c654c663d59318ab2f2de43488cd0a6bb193c328935cab2b1d4431d521b84b6486aac9c453005202d2ac8c257053a0bbaac7c257042956362b38134ab1723ec424835eab131264271847cab0f153c07d812cab0b012409f87c8a5eb085497a8216ab07090c30781e103f90036231800d0175560636084f0a67303dc0a29338aaff093c0a587c8800f1a5c3714003807621c43e48007088d0006000800302d155f63308671055955ee02180e90112008c229557981d202d2abbc303006155d6273957381ca147291cc14f2471268e4d184468e971d2c93355718d7e102c3d0556fa4d645ec0bbc17702eb05d48df556da3761b2aab5c7030e161d9aa93c49908f10b3e99e80fb2a4d0b1e1678671058d55a6393878ca8671a64a195567924a1e6aab2c91d229a4ba2ab1ce7d0c314f7633f93dcaac31a049eb555f8356167a834c1f920d14e1607a9384a72704e49c9555d8fe2227c2c2555b9742543aaacc7c90fc202e2aabc7e129b10436a3086488217043408555558996554e04680cb014d48fe91f87fa852f0a5c33d555183c2088aaa7c03b091644d2aa6c4d12679552e00f801702b21284044554989360222aa3c5e303a9551604994faaa87023c01a80db027601243dc91350f8a1ffc4068ba102d207542d180a6aa83132c9b9553f8eb21d7c080553da8e6029aa9dc8b10b0554e6437806aaa6f44d4a9ac80d03a954ce361851a820f1d6c3aa8106aa6317840ea52ab893605742af92aaaa5f127c22742b5894254ba155c2ab0cd20ad2a97c15d01da542aa96c549089554ae0969529a76a119aa93cd0502514e6e2a3842d273621cc22553838b024e0c45649a3934615faa18d43103a918c610a86310431549600f8017093a48e2a91c08d017154862178497089d547e24f8590aa3b1ffc0b4551b81ae1324053551981ae132c053550f811e029aa55c1412a1d3b7e09d8edf02554e1609c93852955545e1b7951584aa0e82a89c08d019602eaa88c6930dc113763d384dcaa1f03d48c8436d86da0d9438b550d9742208c2668447001a029a9d2c04d2749542e00b801f011154260f58310802b005400e808886730ce41958716a71b2e849c65507899a029aa82c07d00fe0d9419483a0aa071284a80c0ed0a3953fe026842d25710cee091832d06761c5a9c3c141270d027604d809d0cf553f625081530ac61642a14c251285153ee26980baa9f301fc04380b50052113a3e5c0370f9553de01b814509221f2aa7ac42d0c4e1192274c08d099202a2270c4e109d219eaa79c4a10be61492a78c3f504c247eaa77c73907ee0e2490e91b4a73b0fa49ce54ed886611523e9d4ed0fa5490e34985108fa71f4c92185af0b62333aa76d2410fa553ae07b8549275553a62a7812aa71303a404e80b4815702ac9c4932e852303dc18c811685130a243288290a9cf012c24486270f8e53964158226a9c704ec07d8edf0251492e08c924b0afd45860409160a9c3)))) (q (q (ReplayFast.packedGroup 6 0x57e211ac30904694c36345930cae270f940bc83c10e0a5c4c47a527b8d164c340fc927aae3f05043e5571d8b5216cc677571b89421472b8cc3eb0e5d155602680490aa95c5e34c965eae2b1f0c1d857138cce4552b88c5ad1a1d5c3e35384ff0d8d5c360499370a64f04e407a9326a3cf1a0c8f3570b85ca0b2ab84c84b0cb15c1e1728006ae0b072c1655703878e0c7aa4bc1b7292d50e634b86b528715c0635984f0adff13fc36556fd8a061a0c36556fb8d4a1b1ab7ccb690b5a2e02b7bc68316d15bd627f8d0aa80f13dca0356f38b4a16c45af5251827e49421b1c04b00920d8ab78c2ad0562082401896970132167ab77c81911b11cbe397878cac2f04fcb0b56ed8eee098434288c8998f13fc2818cc6978b140c5e256df8d825b7ab75cd0529b15ba624a87c8adcf46d48e686ad1a615b9613486b505ca0b22b71d1ff124a217445d852d236a19542ca56e18d6a0b2a971c6790595046e971811aa72f07849cb81feadbf031c16556dd82da00c2ae0c2612b815b6e35691b4acff0be41fc967eadb309a416555c18d4a50123a7c74f2b815b5e149829f0cf55b5607f95e4ada71abc31b446f8e9e1abc2378632ada3053409a56cfa6ba4b2297bc60525ed4ff635d93fcad9b007cb66557f8d4a55fab66c06f02455b2e12d918688e311c421d56c98d4a1ab469356c780a2013c0e65325a64a2442b62cd612a424b1a97bc52f25ed5b0e13094049adb14ac2948d6ca597129c96584d4ab9b573445356c182a204d2b5fc26927c55af613083d12d4a47dc1d856bb84e6575e1f295d6abe71ddc13084a72be53bce77996788a4314848de56b98d4a46f2b5bd18107015ad69399284ad670bd4192547185ea09840fc83b728e20c92b58c02d005657621c1c3eb07055abe342868316c15ab633c82cca7ef1dcc2fe86a927ed5aae8af88c4ad531cbc1f5878a935326a448f56a78d263582316c6a90c595a961e89332ad4719fc46456a188aa128ab4fc7010c0646041a0569d99f634a427c8da6ad2b5a545e6569b819e5362185c30906155a6606681d490af0fd442b56978cf212ec25e949f00615a565fb84f917ad5a4ea78883091bb47dc46e56918d5a59cab43c6912d0d5a3e2a491088f4b1e9495a568da29a1bdc8a0568ba172107c86f5689808200fc1a356878d5a129c9b15685a2be4f9ab41c6a9228559de1ef91d4ab331abcacc8d60acdf031c1634bbdacee2ef41ea8cb0a68b59bc9a256818a561bee3b986faacff4d74ad6567d8d0a46cab35c777229a59aab11d1ef2c46167ab3dc17926354636202918c8cb3216432c46fb8ca61bec47e91ff0cb3247ca0046538cb2194ab3cd5d5123959de1e583c717f1478e35a91e2aceb441487e85471f9159ce34783d7259102a604680cb015159c60b6810eab571ad4ad548e38bfa12c4471566f879659b61e48b9ca4cf05e4472474d8e9a1024933566b8dee23eab11c5350a6e588c33d5669893a115a655c4451955434e2f090d2accf1e7c0e6562981ea04e4b14566587ca4752b31c4ff26e50e5617f8121072a0d0ab30c49f08ad585eb0b812aacbf010c0208620acbb100c97c565b80da00c2a07c77d02f209cca07565982ae048ab2bc17925b1572e13482e5108f10149e3417f908e245a0bac709060e0ff4ae5817f230a05d2952c7450e560c04952925aacab0f9c8f65653aaee1c5ab28c71d0ee2593e29496068def196437b83b08fb30e4c3ec80a6ac9b1ecc3e856478b66591ab25c7470e560e5c3b456498c1e1122b22c4932a6d58762dd961ca7b71c0c9ed525b8602496ab0ed6452c3a1ea4b23c5a919e559162d9961c90a3060cae547d990a21f62a3cd4791ddd590e18383fb262159065d1863d174d58fe13995f0ac7b1c143868768ac7710842128493049e036c0a39536ac7347dc968563787120c8231dc05300aa18ea414c8290ff158d606c882eac6705e4adb563187c24b729f5c3dd25b9477e96891df27d558be05d962d9e1a0752b15c08f01a654f2b14d3290251589e07b8116a86303dc0a09430a7d70f5c9f556258d4e1b22408c14709262042b03c5fd2c0d1eee41587baa50700b40179282ac4709d41388030ac431ddc17c92770e7e458ab0fc4bd097655dc018820906814c1e3959306ac3b1eb43d48d0f0b4e16ec6cc5317880a4c5ab0dc4052351586605f80f0ac2f004c3fc56158bfa1aac46456138a5e1c5a471c6ab11c50c2e1858030ac231d4431c560d8d4e5832b07c6c1096e19eab06c4f90d8d497e1e4925f27cd582e12a82c6ac134d240cd56078e7623f2addc3032b75581607f8122a7831f249e056038162067aaddc26b2b7558063338679056557fe16c8424abfb010401e82aa87530ea447e55fb90ca1082261c4c30d9557e6341867f1a014bee1e48b928e631cc497d55f787fe4be2afac0e7016957ce34888c8a3cf1a9c8f355f187fe0efa853d3752a2540e686e90a7083a40e2af7c5491f8557b624f8452abd71d0c31a55e98346039c89c55d99ac2576422744318862113a8c7c3ff231d579e39492d52a42187aaf2c159024541a61e99068abc718f46da48c78cfe18f4a0188c7261957862228d0ea78f08dc9e353178ea24c5aaefc0ef05dd577621c8538abb7014c91355d9810e085430e55d782e20efa146c685051957563ba852b11f5574e07182eeaba3) (ReplayFast.packedGroup 6 0x5f3c3358675080a0b32be7c7090e2603ac1778405045a0df2be6cec3297e39e4123834b0e121c4c0a39449082a3bc415e83811d2607841118815109a0e4c189919928a15f2ebdf97c928971c2438981b328955f26a248e5eaf8f065c95057c58d8a3ac2be0c7090e025f02be1c7090e024b6cbe0c7650ed217a43d854bf8e121c4c30194bf23260e0409886090c0652fc10d8041299646fc0588041299646fc3048603297e1c24389919307020df410c935929a65ede0e292a0af4b1d943b485870f61534e04f97a4a97f0104a6587130c06182438094bf06865edc12b932d042e534c07e91bf2f7e05bc95054d38e1219d438986630c0a1824a6957bf8e121c4c16082bf06f95eee07e92a0af6f1c4c38094bf068619d430186630c125edc10b82b103225342bdbc713297e1c24128837d070206bca68d4d11ca6393c20c8e4ca97f523c3018605297e5ebc1f38f1d1d620b64b2057af8c06182414d97ad84ae085abc0c66b0cea1014a2981ad059952fe1f594bea96b397ca5a8e4ca97f1c2438087690cd619d438986030f6217dca5f978123020a6ca2981b906ee0b32a5fc33d0c0618241f3819b042e56449a497a4a91f523c65e94bf180a5eb4bdc86630e025edc1ef9154af5b5ebca5fcb27291e32f4594866b0ce61c4c3318313297e50fcbd6956f2f755ef60fc8ba8af77180c6d78ba903f239eabd6c313297e50fc3018daf291e32f4bd68ba907a607e473683e52f6d5eb6593948f197a2ca433586730e26198cab754bfa91e32f4bdc97b70626180c6d7860925b62ea410d83d303f20f94736548fa97e5ee4a4794bf06965eb4bdb54d3a9a64d92bd6c3132f5a180c6d786730e22182496d8ba9043607e47348e6d0f5a5c546d48e4903260624700859f1b2e16849c281b11c395c5613082f5083e1054b8a9284a91f52fc602948f2f720facbdb57b98e121c043b257b78f625ed6b0e8d68a91f180c6d797ad0e0252fc38487691ad25694a478d0caf5f0e5c60254bfa97e0b4c1c397ad0c0636bc1cb8c052f5e5ece17a872304c207e4942929d063d5ec6301860708a95ebe5d492db1b6e34342d98d68a97f5ebc1c397ad0c0636bc5948b270cd61c4433a87130c12181c1cb94cd180a1c8c17a94bf175209840fc8e67063e21048af93e7076e0fc420b816105920b34724836f0186064c99854bf96522c9c38886750e26198c3048607055e063c0588197297e00c2bd7c3972f5d5eb61e483cb2f595ebe3018daf0cea198ca1f8c05055a0f1c9378ba8af5b2ea496d8db6a99f0414a6757ab8f625ea6b0e944caf4f3aec74f841f1ca95e963358675045a0b2abd1d61d0f615e862508522af3f19a433886e0a4471284911579da3e24704316579b8f2e351abcccbe71aca2e0c6b488c71abd5e5e3af918aa25717842ef912aaf2b0cd41d049fb93e216cc4fd579380e601bc2c85791894e4d7a3a4ca070b6227c235bc6b70e9218ea26fc6b30cce137c36f578f8e720fdc871578d94d629a4018578ba39602eab17c08d2c5d5e2620e841721f1552602a9548af0f24748a6978587ea4f9aac5c2f30e4a0e24ac556e38e6e5b8a8a1c6a904c21a448a156bb87fe5aeabc1c71f2ce55e061be81bb07015dfe8e691c111295df624c847aaef71bbc3c157798e764692b29c72b0efa19cc25e9652aeef14a439b86faaeeb4f9c8a79720a59f14ac96756a38bf65a8abb9ce7d26195dc638d95aca6b709841e883f510ab2154bb886ef26b55dc68da86eb10a95dbe1e8959caedb0fe4a0e54018d021e0a42ec92310ba22f617c8739280122ee34a96a8861b22ec49188bd23fe5d5213bc30d04ee0f0abb5c2831b85469635591a4aed31e1c30e5613813200c237cc77d2c251bce13083c907611bb637c86f30dda0f2cbb3c3f52b434d74b6795a10f0543ee3958041007e0d127e3cfc70a9243eabb2c04b24595d8e37c8594a60b1a5c982576187963252bafc6df0dc203bc28e575da196183c8394c238b66308abadc3cb07ea4b22bacc28f01aa0a2a8e2c6a523895d5e1fb88c0aeab0fd49a151a7a34e1e6a9a1c79b0f32195c9a147d981a607443ec532981ea04e49945753a3fe24948f053618ee61ab42539360ab9b049410f95cd0aad458e3b982f922c6468aba8c6a50f355a9639c967e91bb2374b52574f809a012c316574985f223ea358c7290d621d04ba45461a8c2192aba6c49b08f55d2e3a28768ae931a4ca8892870c361b7c901d2030ec948d634b9234ae8f03ac1774cad89a64032651c71b25a1323e8dc974098e7323c6398cad0b4e328ab9fc7ad256932b6b9f85bb19595d1634a97438f565ce2ba0c2d923cd5cfe64785ad18e55cf6179872511f548b611e922ca75b1fdc41393acae7754fc09157398e4e1e22b9bc0cd27e23c34a6c5735a1b23ef42a390caae670f84af85731882e43a208dc14501ee046ab97c0e705dd499e93397128027004c4028166abe309cc0b895f0ae5b07cc8d7572b83660b2ab94c0f50f9547d61e591f4ac7358e493b53e384d20b941f393e2ae4f12ac464572584f620bab91d1af285218d28fad14d0f7a47d43288782a72f08f49cb569f8e265a7a471c77511c5478e3bf91e2a5fb1c8497e5649891e5922b07c77d2c1d5c8639b96daa5ef1df497b531f8e424c7a316c7350c5905d633a8174941b1c8450655f98d02)) (q (ReplayFast.packedGroup 6 0xbde0fb87090c0a1c0492982f70ed21d942ba87af2f6e29cc27986dd2f7e2c7473f8da528ba393c72684190f2e24543df85e4a8bb010425094cb0e121c4c076815d01120944a5f837c9cff07dc38087090ed22c7402084a1299639fca2e83e7289539fe38487130c06460473f545d89421c243898603232639fe1be83812fa206bca2e4b1d8e121c040fb87650dba180c3048b1d0432086c8c987090e260e041be81cf0082532ca6882a529a6523a58ec1f30e121c043b484a103ee1d9436e871b0d0e1ebc38997d306860f143cb89131cfa186401d848f07ce07dc36187090e26180c3028609042e460411d83812fa239fc58e864b1b4a22d40e981d100d539fe75f841f1d46189c73f4ebf9d02189c75f54d38e121c4c1c094cb0c12181ca69810500615f4e0e7833d29a15f3e02086750cc60ac410680e901115efe0fb87090e020bdc3b28a730dba5e04bdf422d845a0972bdfc1f70e121c0417b876514e61b74bdb87692b4a511ca36841f2453399c3078ea094e75edc0fb87090e020bdc3b287af0ed2532c33586630dc60dfc0a997cf2fa248a4ad28a72a9cf178478252298c06182402082572452085a539c66b0cc607dc37194cb0d8619cc38994e704a60b9417497bf0112560487d89b715de25ec53981f914aa13dc73a54e7a88e52241bf834b0e121c4c1be81af29cd5f4630286070aca11eabe7c70905ee1c040fb87650f5e532c03d9248a9cf093ca45946d028e399402594e71cea39cc06d862728c1539e30781e11df63be406d94e69ccb39943078e8aaf9b16bc2d88cdaaf6f07dc384870105ee1d943d794cb24a6180c5c5cd9f0c062c1c5c5549187de05dc1e15465a2964f5c5ab42f78cc607dc33582f70dc21d841cb94cd24a6519438d8687070e19d4bdb8913122239f44219491007a26dc15783d512f62a8c0fc8e770c32151c19357b78e3619d433192d10f2e0f141ea82ad167d524633181f70cd60bdc37087af24a61b1c335867524751b1e31586c6a8cb198c0fb866b05ee1b8492986030f5e367c2d78d5ea8b3180c5858b070cd619cc3898663079655bc65c42f785a60e1c92981f70cc60e5c92682f7056e1ebc57785af1545493638487130c0626ec585918507aa0fc45a9d24d0f2d0bde1cb94cd03ee494c5a987af0ec21b7417282d3070e516438d82f725a21e5c1ea8b3e85ef245c3e082f717f62cfc1eb946508510bde48b87c10e361a1c1ea842905ee51945cf42f79222210c4898e7d03f239dc73a8619063e0c9c2f182f7222d51663018d9f17fe2e8c1ea871f25a2245c3e08429292205d41f7536582ee0f025a9c66b0cc61b7c5a980ef213d494e0fb87090cd6198c3808b31165a516436f86e1233e1d945a980ef24a50dfe384871306fe0af49b256ddaf7e4a82a36d46d1c91512e1cb87010e26180c30483412896095c1728216a8971c4c380834329a2512c9ef95e38322061495054bf835e0e02a47c1312f6d51660fb87af165a2cc4924c62b0fa5465e17282ae9bf3578c6d84d7b879a39b2699ce790506375a697cdb103f22eaa314c6030c0a18a25c5c5a50c56363a363c6c70b4a4922363cd870b6233ca315c6090c0e5f3a314cbff0c7a300a289c6a30d4e34ca251c6630e021e220fbd4bf073653341cb83991716176c1c3948f0e121c042898d2f0ec61eb4b0e867f0cd619d430186630c0a51346b5979915462a9c5f38aa51aca2a8473c8f1b07aa1c6c9d186a303ee244c4888e7d11aa22fc42186110d8e1b2421e848d09e60b4c16e82af1af618ac314821f08b20b2c25180df011135ee37a873b064205148cb4d2f8ec25f3478e451387321c2433586730e261c3c30186050e022c1c5858dad1abe5874945858d0b0e493c21b8d7b1e1611846978513018213c25f5c2f5079e0c7a5c5d4bf1bf20e5c3d892db291e180c3028b8b1b3e36945fd88c7173d2e2ea5f8df90ec20e5c3d8948f0cd619d43048607171601d4036945917d6038c20282d106de07340b796dca8b301b403a808125b6237c07697d10a062dac6bfc6030c0a342468188c717a92fae96d948f2fa651625c5d48f297e37e43d892db07320bbc1cd8397070e180c30286090c0e59945c592252a1600546bf8beb00625f5431e8b1e9717523c6fc87b125b652fc3b0945917165f4ebea97d32c815f5e70285471d415f567568e5f082e101477857d385b2177c7264b8ba91e37e43d892db297e1d84a2c94a91715516678d94591d5552a63318701032a45526bfc6030c0a48945f581d7137625f44638b1e97d7287c4bd89b707920b64bd94b8ba97e37e43b0839707321ec4a47807b17160dbc1a481a5035a52a25c5d2db0e121c4430186050bba5f4424c85732f3215dc5c58d7f1af6231c5f557d19e223a9ca2cc2d92c8137e6a4786030c0a37e46cf94591b4937e6a5f948f0c063c741cc839725165f345ff97d12c820b641e98eb11dc6236c17780e31bb203bc6fc8f152cc7140cb3157d18c065f3496d8db10b5e5132be6d4cd1cf6183cad28f00af9739ec75882831bb15f0e2818b9ea81b1a8ca0654bf8e121c043b2948f297e5f0cbe094cb0e12180c30486070e021da43d697cb289a5694b2082d92f9a399c750860f160e367c2d08d8f2f9f05f48f757cd8e121c4c20291a906fa458412982eeac83180c3029640af975f0cbe597cd1cbe) (q (ReplayFast.packedGroup 6 0x459c33586752fa65efc207841d28f20b2c0d994629d2b04743d7928b056f1d840af811b023a05d4384866b0cc6181430486070e021b7c370878b2576096c07782392a16005415b80312a922c7c6fcce950c4e3c2a08dcf1d0ec2046a17bc17723a5046e78e811d02360bdc3d7807b00e637e49244e47a91e2eaa08dc66b0cea096c12a8ead02363b7420e840f1cbe5cac778411b84aa3a4c025825b1d5a096473c823b1dfe3c6c246803b0c0648b4a248e150a8e357c5c181f905ae0a0c08d8dd7031e391aa24c2551d26012c12d8ead04b239e411d848d066a46640c981971c62397c6eb813f01b20a0c484c4cd121148b608e8f1b1dfe19d4331825b04b20abc91681971c2948b613d82551d26012c12d8ead0476123401d86c30cd619d40a2882f2dca0b2c06c81b31cbd0bde77f8f1b091a00ec08e86c302ea181430482391d26012c6fc82f704f65134a2483c528b20e84bca83130666385473c81450a8e48b455180c901115166025848d00760e1c0ba86030c0a04dc0ad815702a2397c70a8e310a8e357c6b28c3d1ad608841ac963516a5512630281750c1208e4a2686750cc63b74a4f944902ae38542a38d6b26ca5d82a24d449074151363358675009e5c2aa24c6630cea527c335808905da001cbe782ac85ef37e40ba82f702ae5e541d08edd007e1824301821728920224a478b30a89300fc0369365023e534c057944885ef182430182171cf23c6c77f811d1c2a151c6af8aa715462e0c0fc8be7073e022417482f69bf33c746bfc7ab0239240e384870124f1047630486031206096410b92db287e0c4c19b8d7f1dfe385478e87b10ec2176c78d848d028a151caae811c9aff1824301890304b2085c96d943f066601043028d7f2f5637e477183cb28b218f458f924da6ca31ca6fcc6030c0a37e26bfc9030c12180c12c821725b635fca268daf088a34326bfd7ab1e01240e3318701120635fc92697a922aa1ec2926cd7f0cc61c048aa89030ec249326bfc9031afe1ec43b097a9249b3bfc78d8541154e2a8c6b5862b1a9e16ac66d4d7f9206180c30292db07d65e643b08d7f1dfe150478d4d7f92060fac3d687610c064b6c30297992f6a590416c97b71afe4934beb8eab0a823a82bebc25b2bbd5ede46d81972f7d518ea318dfeaf6b240c30197b50f624b6cbeb8e792f6e5ef2bebd7b51b522ca4593944d0b4218ac6cb57b5af6a240a6d6cf1d1e02183c73d4903920618140ba860904b608e43018f1d1e0239ec74a860f251636b4313945f1e155f56a368e5e920705d4384866b0cea180c33186050c0e3c747808e7b1d62183c5838daf1b5a1b1416c928b1e2a2e8c0af92bb120645dc74a82cb0c4e51bc7854d2f878a2ccc697548f878a19d433183d70796523c510945d2f020acaa47c6750e26198c1e0818b291d5f4e76c8ecd0a8e382abdfd7d71d555ef66d797bd18094d9633a871326c95aae1f98a1e83ef4c34b5593e682eb05d40fb87010f56198c3c457b78cc60e0abd3cba3079232e2926c603249a2c1c5858d9f0c56168c6c7557b8c061824bd652539cea37142648e70a49b465c30784c51ce9465e6e784cb1df50bde33586630dc60bdc7564d339c9a0a0472942f78c06182403f80e9042e34ca0bad253232e05d417b81f70cea1c4cabd839703164934bd397b71cfe3b741e083d507962f0abd3c073007a145c363524d872e0e640ab81f70cd6198c92686e301d2542c091524d872e00f41c382d301ce493484f5781807a19d4389943707825174058811f237d55eebd3919702ea07dc3018399072e0e6cabd97b71cfe5e02bdbc66b0cc61b8abd3d19702ea0bdc0fb866b0cc6385477f9781072e39fc37087610f5e3c6c2a397cd1ab139fe150818f1cfd5e068cb803d02ea0bdc76e83d507960f5c1cb956f8cd619cc3898663178626ecab78b3ea8bb0f2c1eb8b56a893375c73c8edd050e2eac1e58b56a32f51740ba82f7299a0e5cbc081f702ea5174a6686750cc6465c0ba839705ee0fbca248baaaf0309ec1f78d2f07ae3b72bb5d27512f55176384871307f64614a2e565b9b8639341418e48a9a7182430380752cb5523e1598e3792fa25ec0bb4915842e0ccc158437d9c6e38e420f8e3482eb0df4a47891529960bdc38987012ed60d140ba803d0c56534c6038bf50b562f52a69c2f7122a0df4a4794cb2ed6514273fd31b07dd05d648a87130e020bdca65837d291e5dac1a294d10cea198c15783ef02ea39fca698e4d082a0ff4bd3417592f605d2bb5d4d10cea198c01f81970c560abcbb58bab172a16ac5b5576b9cfe534c75656ddac8e336aa69c41f2ed63922a5fc7110cea1c4c33186090c0e0abc0cb80b1031e4cc2a47c37d05ee523c72f8edd08363b0aa47c1f705ca2454a6587130e02523c1f790fb068a063408f81972db9523ea65945da63605dca25cb2d14aa16cc551437d922a07dcbc082e506fa4fec0c4931aa7f71c4c38083ef03260d121bec1f72f020df417282bd122a0bdc33a87130e020d049fd8d2f28932ccc76e4d2f8c062eac6978c0686fb1c4cbc0870906fa06bc1bf4e7f9d3239a41418dca9af7091c1258e669a5f32fc6978d7a963b37846f4841b1bd9245648a8041299607dc33586630dc64d64bd7944a922b29cca2e891494e71c243808768922b07dc17b8e5f0e121c043b286dd2891) (ReplayFast.packedGroup 6 0x300c75e848f180e26e41f786292e49301e08d81750e261c045d1834498071c243808bffab4a1da2001c70902361c043b495a50cea19ac91d811b1d7a123c0cb818d0c56372c71c9647011e541c26680030fa92e9e08d813b0282388c70380fd0376071401f97c6974719d4335923b0e221c4c30286090c0e2e8a59fc60d02fe301c59686750cd648ec0bb81750e221c4c30286090c0e2cfc5d1d167067a0b2c16480c3038a06fc9984b3f82ee18340bf8c07165a19d4335923b1637046c3898701068a065c0c6811f298d05fe30681770236180c304831302fe2c6c6d88cbf07c2086ca268baa96372c6c384811b0e0205fc3b482f302ee0f141c48ebb167e1e5c4888843287a569475e4b3f8c062cfa41ec11b2f71027e01f86090c0e027c07f803082ff2c6c08d83891d8a046c1c48e990c1a2e8c38487010f621da4361838906260e8c306817707de09ec17983c50236180cad28ebd174e1c940bf95e11b6105fe247824d07120bcc8fa88650846036416f883d10fa05fc3264ba79ad6357c0bfc79702fe50f25d1c11b1636076ca1d8b1d8f5e5ea258dc38902363b0a306c17707d6183458e92db0c062e8c3028ba70236182410d8e6917fe2c6cbde4bff82361c243d58e86963b180c96d811b0c12086c3068b1d1d765134601917d05a62ffa8bec66b0cc63bd63d586e09d9307140874c038c064b6c08d8609043639a4bde811b1d760b643018bffa4be2cfe1ff8cb8963b183408d8b1d0f563b1258ec60302362ffc3028c03180a2c6e31e8ec28c1b05dc302860d0712300a306c6630e021e2496d860307120f9458e417796363bd4764860d02ee515c38086630f164b6c08d866b0cea1c4c3018b1d06825a7cabd972b29a12c765e18b3f17fe49dc3d5885b180a22fca0141779dea046c75c92bb02ee0e2458e460d82363ae495d860d22fa4a4c9b2517d823605dc75c92bb163b26dc9b241778e2619d41e08eb9257643ec0bb460da8ae1834713811b1d724aec30181bb035e071471e94d11ca62c7404982bd019a3a1405c87e1103645f45ff8c0717864d6438d8e6d2c724cba8bec7130c06182438090fb06820d0c99697ba8c1b515c08d8eb902ea19d438986030cc61814304870106aa3a1411c916722fa0d047368edd167e2ffc6038bc30c1a58e2a2bc11b07123ae295dc05100a64aea77ac11b0c063bd4a2b801f00de46744dd81232925515e77a9249a4924b6ca2b89b7167e0f249b28bc2a8af0f4c1e3897b26ca2d5a924d249165a301c1e39365197d49261ea9248a49b387c71886271c553bd60ba86050e02046c389834122ce19ac33a86030c123bd4038804f042e0b2c96d82e52f813bd608d87130e020d0c87d86750cc649341e094570f020f2ca2e9781260a0ac49ef92a1192a0b04bd18ef4a8af1c4c33a924d078205d4302870102360d048b3866b28ae32fc96d957b29a20b2c0d982c8a8af493438086630792455408d871321f61c049ef91bf0ce619d45d580b12991496ea2b8e4aa49b046c38990fb0e020d0c07f94c0963719d43028b1f163651646da9479079649341ea8c732ade05dc92d54798c0a2c6c58f811b02ea1c4c30186090e023ae4764838918060d041a191671d0a0d5471380fd037606bc0e294d1265a4a82a2cc60525b62e9c38086630f16046c389924d1d720e2460187ab068236ccabd82d91d3949363028b1b163e0f24926544d871251260fc8e68a577389c1aa8e849e1755ec7564e95810a021c1d04b8b97163c126fcc6c71cb12e2e78886271d1d1b1e72586271cbd0ade6fc8f1c82375ec415b811b023b0ccca1f411b856e04740ba866b0c06198c08d8b0b0d8e494c12d86e10f561ebc5c58db08d8f1b1c3b086030236357c7858e018a8215247094d7f891e125477e411b8d8e046c0ba92251cca0adc74a92531afe34bc3138489023a1b0c700525382ae5e52700c60502ea4894732926d1aca1d843258e0111ae39c440a81e104493a56302811b02ea48947328d7f1a5e189c331811d0cd6096c3708d652c3a01c43d58e94a44b1814304942c9e17383c2a28efc9aff047436387af0d8e35fc02a8e958fa618ac57797cd1659391e23c8ef89a5f3be43078e728d8f0adc331811d0cd61b84bd786df01de096c0ba87092576180c945815f1b5a489215bc7090e020adc3b1811b023a1eac36394831a5e3c2c36394831a5e04743d5811b0d8605d4302860906260e7411c926d1d2a35ac33a866307ae391c159944d2f013a567668e6d1d0a123c30794e12dde1932697c2b728b234bc2a08ed89a5f5164363811d0f563a5415b811b0cea198c69792530dba0ab4723944928f20a141438e66a89319d4389860303160f04bd3860f0a8239da929d253289251e633a86030cc60acc6e28e470c1e0f5c6d852538cea198c05182b31c8e0a1c92983d71a1d5166363811d0f563a5433a86631ce23b3469794490566373c1438e46a893062c916d1ef0fa534be0ab803f02ea19d433181230742007c12d9365055a34ba363c11d0f560adc08d87130c061c0436383471e165f4c9168e011ce2383c18d8c07249326dc1eb83cb2add38063078e00a45b36c41ea8bfe9c0339dc2a38e009e17180c6b58d5f17ce0f54a468ecc8d8f0474301860904b2085c172811d0f56010474a86c7056e05d478546c79ad62a9c3634f0b8c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x38a2314c04b04861f120ddc04b00923a2c1b78e28817b213405e8147027a395c714805101fa06b40ba40bd8c5206ec05e82410096180c3048bc32af64cb413d8dcf006a1f143dc8ba1102a088c601c00b01492f0e0258e712916078492241bb817a213401f8241009619cc33a86030c120d541a78e291dd2014407e91bf178607140dd80a11cae37bc720932d028e3014a6c948b25d502f61208f01180638a41aa8c031c52019c03184811dfe52246bf848901de1b742f98ef90a4613442728def017a4eb43f04c05819a5292426c387174e21341aa8e291c1e39c40f0870102865214120804b0e1218a460187b9102a089477f86271df23014603c49b0ed1301630286070ada11ea601ceff17ff12046bf8489176b5f4477c4ba78e261c04bd7834326b121367078143048239c40f08319044620544268392969303d49544b3f9dfa17dc7804629848218a473881e1167e3a845a48ba71cae20545e18222974f21345a48e57174e37bc0658dcf176a2c725e1c355069e38a40d78ee8976b2d2472b86291ce2017c1208315081a0e4c7748355035e38a25d3cb491cae21343148e7100be09041608ee9069e10341c98ecd0632064c7074b49882a0334a528ee88c5318a47508b3f81b2035420c8e571b9e2c760ca8ecc8c53180c30497af265a3b346e7841b081a032ca5d8e5688bb1fac0a3862913723a2c22e8e0f022e0c4c18c8e7126b2241a22ec907006a051c0698def008e00fc41380a30ce619d420a841b1dd23b34bd78e7103c211747148051037603f494d4b1baaf609ec05249b9a44a05fc75e8907883e3a82314c0a30776070c314445d8fee1c24389870f0c0a1c041208355044e1f2409784810a9a117421b8ef88c5303cc72080f701f6383c714803f00a24a821ddc66b0cea0b440bf82cc85ef033406c8de682eb00fcaf1411b8cd619d4aed400380060fc433586752bb6000c17b8b1b2d560fc448383bb023605d433586750c0a0fcc5e18cbf07aa0e2475c862913720b241668e9922ce105ca5f81ad1c9d2c6e00183f10cea1c4c8d649078776000c1f881750cd619d4302890722ce0b24abd82e5167d26e63018cb9077632fc38d86870c0a31cc16982e5197a18f435186c923765002483c11b0e261c041a290fb00060fc40ba866b0cea26e4029817f120e0b324dcc11b0e261c041a290fb00060fc4335867505a2013c483c11f298918a65ab86031972046c304821b28922f0a1ddd2db0c520eec1f5862902361c4c48389b902ee2f0a483c60925b6180c10d8629120e19d4389800307e20f0c17b811b1636513471b4b1b8c062c1c0bb490785ee046c3018cb9289a2d5a1ddc2f700060fc408d86750e26180c30483bb19722d5c483821b289a2f0a483c66b0cea1c4c380969f068255ec164483d9d860d3c749462980060fcc17bc175107a319400183f10cd619d4314817f05a2181463089e913d6180c62e811b0e121c0459f82e5169255ec1eb8769120e0bdc58d84151d7e511cad1919485ef05d43018c5d02361c4c380834105ed2c6eabd86750e261c0458d834529212c6eabd8713013e569447493fb28d9241e41e817518ca180c62e871b0c522cfc1728b4925a2244c73e83d72af61a1c4838edd174e184241ec83d0c524b6cabd81751692000c3018c5d02363b0c73c840d03f22ed476e483d82ea1814630860318ba046c38487010c7a318c3d587648c5305d43028c610c063174001811b107a2c6c31e8c630c521eac632462982ea046c0018b1b107a2c743144b1b9d86104c756400382ea000c58d87010c06317408d87090ece56947808c29088a30f25d1ce07083e381258dc17500061814630860318ba2c6c31e8c630f5631943d7862998aa05d44f489eb0c512c6e0ba800313d2180c62e8b1b18ca4b6c5a48bff174639e40fc8bb587d62ed25d1d2db0c061824bd78ba304352ffe08d8ec302ea000c4f587130e023b7492484191e160d0258dc1750006180c62e86870e362c6c1e28797122639f4ade861103e62e9c483c1750c06317408d87130e0251444838bb4974f05d40cb8dd7099a30a258dc175000627a44f58edd07964d9460b46298b4a18ac62642f7a4de2ed2001c003107905fe302860904a608e20bbc2f700a605fa001c1770006046c38983dd16360e244dd86289637000c08d83ff1d75183692d8e4e82ff19ac33a83ff244e0bda001c60d167e1ebc0bb80030c1a046c38986030f6248841728b1b21f605fa58dcb0b166228844be88218e3658e20bfd7af1635000e3068177023619ac33a8713247605fc4dc80031de220845d382cb03665f225d3c175023618148b397c927f606bca5f4b3f82365f02410c17f0cea19ac91d8713023618a64dc82f6800705fc59f866b02ee19cc331883d00062c741ee8bfb0b4a503c5fa42f78e260bda001c1770c1a05fc59f81750e26046c4dc86291746301c41080030cea19ac91d838f1d762e9c0c98e4e9043046c384870117fe522a001c713023626e43148c0702ea2e8c41e87090c061c0441080031d32093c3b495a524523a8424797ab16121b0c3d7933503a6367a410c11b0e121c043b495a50326180c80f97d51c9a392472b8b09091e208410182d905ae4cd2410c821103222d43e282dd0c9918a641e8629180a1ebcbe68bfa937343ec4db4003883e0364126811b0006) (ReplayFast.packedGroup 6 0x3a2c6e780d50096526c3ea87c9274a2ffc77c946f254d06ee0568ebd0376395c140831703123b32140c0ad02221c4c30486070e020a046e782b11ce20d1458e8ecd296e0a1c49c893702fa2ce459b85a716690ac60dd8e57050202b408886750c06198c3048ba70686086c0c482b0868702b438981110e020d0c58ec1bb16390a060dd81871cad06ee0568ebd082a107c7748ea1057a02f474540bb849e3bfa056cf01015a3a841408e5701b205040dd80371dfe093405d8e2917fe44d445887611dfa15142ef8584817730143f493930a8a02ea481c24d2749213604680a4850302b47508281180a2e840c481871d9a373c14280d5014a02340e08dee815b0a0460287e90c0618240568dcf007a0264996818f1ce23b3418d81871cae050408b80f301ea46fc0288e28815b02b46028ba1167e240c6f7808d109a0292481c903050230143f481a71cae050408b80f5037238a259fc28101a6032c72b81a71bdd240e1408313287e39c418d8ecd1206034c58ec1891cad240e6028ba1120602940048b1d0ec23c0258ec313287e39c477f824903763bf46bf81450a8a1f2a481c0ad109b09ec4814281909a0a0477f484d980a390407b80ad0fd2045c0a281391dfa53f47144281980a2e8472082811b9e2cfc750825b163a395c0ad80ad0cea0c4c42683a1028a04e477e8e292a060dbc1b595a2967f035458d949a909b2c7472b8313287e39c442680ad02b639041408dcf037630145d0803704b60e8459f80cb1bde0afca534b3f8492526c13d81f92fae1b0c99a484d815a2c7472b80ed1c820a046e78c051742018ca4d827b16363a8412d884c963b39041408dcf015a30145d0949d04f62c6c750890384b603bc426c2ef0dba3c02140ce4101ee06ec60287e90502395c0a08117062650fc738890318c22132481c0ad0c0a181c24080631dfe2ffc2448e371df21fe423c87e309a2139499e8dee8377012c0dd92251d150a064818ea105022c7407b8c050fd2045c189831b287e39c2140c15b015a03a401e8c051032051409c8efd1c5212848bb92391d16096473881951d9a0a04a514903815a00f407b8c050fd2096c4818117028a04e477e8e29094248e2481c6090c064cb4738831b163921360568e4101ee30143f48e570282045c189943f1ce20c6c766884d1d42096c46d86dd1206128c73f484d9cae0504720803701b21f243f08b3f007a044438887130c12181c02780970062071c08740bb8ec23bf2056cc05103200dc4268e8b00963c2c05d8ea1047e02b472b81411df638e4a4487c90fc220bc20e827b16363b346e7818f2692390459fd4d91bdd02b605d8ea1180a20644268e8b1e161fa45d080ad1b9e061c72094a923de4ce459f87d2815b028c58d919701592c6e301860904f60a0c9ab8e708177301440c884d1d163c2c5d08bc31bde305c6e7808d0176395c052827b2af6407c73840bb978637bc60b8dcf011a301440c884d1d163c2c02594891df62e8401b8141163639c4aa9823d0f92202c3f080bb09ee075260bcbc31bde301440c884d1d163c2c0259489006e180c304932d1ce208f460b818f1c82024c0ca8e570282556260bc6090c064cb47388bc304b621347458c0510321fa4088866b0cea1c4c3808ecd068e0c6ca51827b2bea026472080f7022e04e4714834905a12f0e6028819109a3a2c78587e9009e45b47388c171cae05045e1803d012e46fc079917d1d9a465618d8116a2fb0a849a44bc3909a3a2c60288191e1645b4a448c171cae05045d08dcf178609ec8cb9300978739c411e80e304b60b041778ee9178613741fb8002a2db013c12d8c051742180c3048041287e085c996831304f6373c9c6949b02723904a678e28982f301440c884d1d1639c460b8dcf203f407c76682872945407e6e78c05103221347458f0b1742062472091972a1d305e0ca9349182e3b32785cefb0c06182406e80d101ae036c7508def1b9e395c0ca932d26923b347388c1784f6528a426d4891df6213406e80d11d420afc6f7484d909a48941b78e29027206ec1a58037226a1fe4a56484d8c06182442687f90fc6305c75082bf1bde548c6e7932d1ce231861248efe982f48941b48ee90c06091473891930666103c7664c058fea3014426c84d244930163fa8111006e3a2c0258c17180a38a409c8c611c6e1f147858efb01ae45b46e74f0b980a38a407a8f0b0fea128424c901f1df945b638986030c12037406d8ea11cae096c996819502b645b2785cc051c521fd407a87090e261c3c30287011e163bf4a338437203f53a477c4f0b980a38a43fa815f11ce3ae62a685e70b2138de71486050c0e120477f84891df211ec6d8c54d11cd301671b8ee91d723a846028dcf1d8a5292602c7df1c6e3ba475c8ea1180a120412d8151182e0e84745804b104a00dc3018609265a39c40f0823d044a3bfc3138ef90936126477e8efb028a36c43e24ec58fbe391e0659522980b391c12d815100a202240d781c5007a395c6f78dcf180a548a723c6050c0e020407180ef01ce37bc77d8dcf2a2613442698e469d7338dc774866b0cea0b4c0e282ca9c731b1477f4e3787e219ac33a81c705a136c638986030c121c0406d80d71cae373c9969168982f305c7454cbd81b6075260bcc1718c3090c77f4c1786962094a6695511ce121361b7834b295a)) (q (ReplayFast.packedGroup 6 0x48fc09442f781b20bdc72a8efb009e00f404b91bf1dfa072c74f4efda9ae3bf40cb8e049dfb04943888713022259c277dc1c71c41245611d824d049e092448a8e9885030c4c3018609062e0c6476a82811ce93be624291349dd3122489a4ecd8c061824a3e932d24d9245633a86030cc618247338915287d341668294ac9d7b556c3e24ea19c722ffca344e8b81ee1f2a73fc24d048a092c73c94831d8539c633586750c0a182412a823922ee0da407792369caf3714a418dca83f701440fd4e5581b2034c6e44e41829204ec7174e39809a012c7464e3796c233e45e68cf5118e33da714c7130e020f14acf8b329c1f58b4a6c4def81b652f26e7c0fb24a135fe1ac8c618582395261fce551c920afc72580f31bfe1c443898e1b021e0d640c793bd1ca61f9c8ca4c178cd6301e33a82cc980b04e4b944bff86de4892056d7b101592ed6343871b239d2cfe78e97c51e292c7668288e6937301440828b3e817b4dd405240ad817a02b42f48f0088bb04ac3fe814d913e160a056c0bd015a17b478040ad9dfa053472b8149017a176c0568e0f1df6036c22e8e41013e062c6f78dcf232e51ccaa9445d829a395c77d80db017a3bf40a485db0c0a181c0ea88070fba16fc2e1847f1df255146f781c71c52153c76f414d83b602f208dc5db03a902f60568e0f017a03f40a6845d023626e401f862b180d02f622e811b1372198c3808e29163a02f408d8efd015a383c22e89b9163a2ed472b85df0a9a06340cb8e411b9e034c76f49b98e121c4402880550ae5046e22e854d0c0a517c2b18ef928d238a44dc804f00a637bc7458bff1cae04ec0668eff0912189c12189310f72046c3f98e4101f604aa5ffc0ad1c1e19cc38881850b3e2ed25e1cb692de62d824dccb1d0fa602b4707845d0ac638a458e8bb51cae2ffc6028bc313712ed633187011769301e331812307061f4a5ffc45d0ac638a458e86630e022ffc05e4c058cc611742b18e290e020d2c5ff9155163a1f4a5ffc45d0a9a02b47078193031a065c72b8e411b9e04ec06980fb011e04a4a7193710fea168c9b74bc38cc61c043b08788963b02b4707803f0c5511760568e0f007e19cc33a845d00a203f40d881bd0392071c8df8e571dd202840cb84111d9911760568e0f0c0a18243038e290236390422e80850106055c0aa815908f63af4a298e571dfa3be411c854f1d160d542ef8c3e823702b4707803f01fe05bc0e1811b237d117658e80ad1c1e198c380845d176b064c05e445d963a02b470786630e0211740cb80bc9637013c978445d9cae04ec07d81611b9e067c04780d308ba2c6c09494e30fea2e8440080a70b4605a258dc34b163626e675e835513723a2a58dc0ad1c1e2c6c750825b2f2911766e7813b01f65274a3a87d50bc2177c3fb8efb1dfa3c0409484a1069655d43b0845d1d792c760b991ee920f12842c842b18dba4ec20fdc0fd237d06ee0e38572817b45543e9409f809e027a05dc6050c0e5df2056c0bb015a3af4088824b048e3a845d38e70817702ec77d80ad1d7a050c05e8e2901ea07ec6e782b1022e1fb40dd881d01ba3c2c7508e8b06fe05fa158c0ad1d7a180c304831306320c5c7388ecd05030a9410d41fb817a38a407a804901763bec0568ebd0286044401b86030c12035c0dd811706260c647388ba704363a8477f9489050106ee02480ad1d7a050c01b87ed291244d205ec0bb1df602b475e8143006e01440dd82b10fda02f40fd8def008e1f145d089071ce20c6414881171c8203cc58e8b3f8c12181c01e9612920f02ec77d80bd006e06ec0568ebd028607ec6f780470f8a2e8415887ed00a218243038041120e0c4c08b80f301ee00c47208099163b373c8cb9552920f02b40888ba71d42011c75e8143006e180c304821b1dfe0a0613d947e83f702ec77d80bd05621fb40dd8051015a3af40a180370c0618244838ea103f639c402094cf1c8203dc08b8313062e464c10d8ecd1d163bfc13d82a50c52373c5d0828083f70ac43f689071d4202ec77d80bd037601440568ebd028600dc18c8291022e3904002800f299e1f1401e88191b9e0a0c0fd4907815a3af40888ba71ce20a440dc8e40817b02b475e80dd01a23a846f780bd120d0ac605d8efb103a0ac406e80d11e163a846f78907857e3a2a158c0bb1df606ec0568ebd028600dc3848701226a013477c8c07006e02ec77d81bb015a3af40a19135008e37bc0268ef90c0a181c2778478837712042488485176a3bf205dc0ad1d7a050c08887130e0206ec72080f701760c4c1a28117174e1f9c75087dd05625a6c6f742b1815a0444389870101760d145d38ea11d7a107c20994b91cad02ee0568ebd0562395c48382b11cae02b475e8b1d017637ba58ec41505823ba205dc2b11cae06ec72080f7015a3af40a180bb022e24e63f387dd06870334a6c42b1815a3af415880bd1d1605fc0d8837e85630d0c73881bb1c8203dc0568ebd028602ec08b87ed0fae3a841588dcf05060a02158cea1015a3af40ca82b0868706ec72080f7015a3af40a180bb022e1fb43eb81110c0618245d3821b1d4209ec1408dcf054a0ac620c8ecc8503023c06a80a4817706ec72080ad1d7a02ec0a18111006e1c2438887130e1e180c30286090c0e1c0418c83171ce23b340208ba70432467410d9193054a3a840438eff04f6) (q (ReplayFast.packedGroup 6 0x5d60ba800f00ae02b421e87110e26180c304810f0b7a0ad46f080d1019e396c72684a1265a5f54064800f007a362402b8dff015a180c2a48a8b270a486c30642b59636003a0bac00f02ea0ad441e8907163752a438886730b3e25fe0ed87d2920f015c02f80ad1cba37fc6f0854701ea034408c8e5b0fce0bdc05d87f329d2396241ec6090c064cb4056843d0e02015c3898187031e39746ff8e491ca60d1c2a385f786365f545f042b58c12003c301932d00ae017c38887130b7a043c0c382c1187d05d602b81751c9a39746ff80cf01ba03d46f08e5b11d239642a782b482eb003c33987110e26061ca54859f021e16f40ba85f71bea153c41e45f78a9a03440678ea71d5602ec2a78ea282eb018c2fb883d01a2033c75382f702e920f66f38df1120e52622fbc71100c61c2422c857302ea033c6ee80f5056a37d22dec03d0c12181c58d42b580c602b42a3938282eb02b421e8eab1c0a5efc07a924b1a82169469d400f856a03542de85f705ee02ec0078ea31c423aac2a78dbb0159003e15a80cb00ae003c1a5817f1762386c6f08d7f1c95003e41e85f70b7a0bdc05d82b50196015c02f8063015a19d43318701001e014c15f8de11bbe37d46f8854f025e1ff444f85831156377401f9483032605d40bb8de3056637b48aa8e29050e5be2455c5472709003e2fb85bd05ee02ec02b805f00c6018405688ab176239747258df91cb210b42a784672a56220400794e491570ad406580571c3606d46ef483d8b7a29ca17bc7090e220bdc2b945bd8b7a17de15a80d701aa3a9c0658df300ae396c15f8bb08b7b0ad406a80cb0bee16f40da8de68b7b0ad406580c90b7a17dca2f84a1015a20f412d8bb100a605fc15f91870696377c6ee8549270920f6455837f02fe493441e8d2f1bee37c43138de4907b05fc3898603008243ec4bf883d1d7e26841c489d892ff1c4c87d803f00823a4ca288ec306aa25fa455c4a111562ec26bcc0ad087a183c732944706aa3872697c04f09421c243808a110eca1b7427393a6915702b43018605057e36246fb804111552ec63358675292d22ae57a860f1bc517de25085bd056a035406580570192378472684e70a461b7473045bd856a16f42f380d700ae396c2fb8f148b7b0ad406b80570e121c4445585730b7a39e45d848ab856a015c6978dbd1af222ac2f78e1a9af317bc72e48ab8bb60354065805700be018c05686030c0a17bc6f08e4d1cb20afc216854f1bf2119c6718d7910f21114455857e9b7b0ad406b8057176136ee2668541199934be15a80d700ae02ec5d8c1db1cb50ad615a8dd100ae370ca2f81b51b7603446e9890781760bde24c9466856b015c6e182b5036a36ea15ac2b51b7a02b42168dbf00ae370c03180d1019e374c6e485ef1bae0bdc3078dc52af65ebc96d87d302e6068217bc0ad0a92112c43087f127250ad66df80571b86055415a854d0a9e37542f582f71b7603444838dd2856b0ad46e980d105ee36ea15ac0571b8600fc056842d1b7e017c03182f71b76033c6e48dd7030a370407d812b0fea1fe43fe882310fe227c23386271b8e014c0bf825325420dfc15a83871baa395c2c1860f2c9216b422542f780ae06d46e1405780c602b406980cd05ee015ca438dbb057e375c6e388e91ba210b43138d2f1b7e07046e080fb1762372c23393b528d5372e4748dd10a9a153c6ea85e709424f4a5d8c05701a634bc6df8063290e03346dd82f7057e371c6eb88e91ba2189c6f480ad085a013c06487130c0a1c046de8def0a9e3754250921b174e372c1a2837f1b8a0c641aa8bb09bdf54a44734de9815a180c302804115ea183c6e24d2f80ae034c06681c71b75015e06d805705ee37bc8be8ed50582104477640578c120bdc301932d019a02b4384870100ae37dc6f1860f1a5e37a4715805302fe0af41a58e6f17fe1da2737cdf51be2073c0568ddf27363774a1b81cc9c57033402b8de91a5e37c405682f71bee1824301932d1bc6183c03180610e121c046f2862714e619243b188d90dba2064beb827b2b0537a606680571a5e37c405682f71bee1824301932d1bc6183c01e80c90c0a1284a7e8ddf1b1237943138af724360dfc6f4835518ad38660318061107e19226c4c05302fe486c1bf4d2f89c639e2474c4e51cf1015e02b804f007a025c0b691be907b02b421e8d2f0c4e399202bc04f007a025c8df82f7057e1824301932d00ae1c4c73780c711d220f473c81c701e602b433987110c0a386470e8e1f1c5649340f0842d278631cc2cf8d89104939e630286072a4d20f617b8097058239bc027803d237e03cc15f86090c064cb402f80611c623a4c73c8ef103f6385478e86dd1d0a045c3f387ed102a2074aa8932f107a09ecbeb4e859c2a1824301932d1cf20c6ca2888db1db93626056803b0c0618140f0860f0f6a05946c44463885a118a737c2f7012e013c01e91bf0e221c4c092810f058239bc07982f7057e013c02f80c928d604a42a680bb1d0a0d641aa8eeb1d7653a412d815724463bba742c0f31d123a341a894e91d023a4412d954a9cdf0bdc1608197009e0afc3048603265a01843fd882b1d3e39bc74484111d0939be3048603265a00f403080c906b20d547378ebb03c2096c0ab822501123bc424c86271dd53a7e4158e9f082239bcaa88e889d3f3a14aa88e6c9cab) (ReplayFast.packedGroup 6 0x196443b853b0c2100f64bd86a90a7e1a7c1f4803d008247c44908e7d117e27dc33f863d141a1b241698b2d128d27de5d8896c92e714fc4a8869f07d201dc01f804300f20e8c4b983a1144e0f8c58389f71275289e01f8043164627944fbc63d071257bc876497392f61a7c1f491f1124239f4b328b230c7a28345264951a4ea5d144b9453f8d3e0fa44bd895103f227dc29f92632e8a289c58991f1124239f498f8a4c944f498c1f4897b229616cc485913b143f47c4520453f8d3e25441e989f703f20fa439085fb00ee01e41d0853f13860fa40208043088a16cc84387ab13c914fe1f4897b0ee600fc02080430a7d27de4a8869f03f226b44fb453f8e720e249738fb10a7e41d24fbc1f907a60fa4390897b13ee27841fb9355118244ec42049f787d20f4c4fb9333164625ec9d08b0f23e25e1cb328a1493ef07e41e983e90e4225ec488890b108644ec9aa8dca935b09ec1f48075007e010402180790d86267616c82ef20da15247d7495184f61a7c03a807912a226cc4fb82ef135a0b644c589ad07d201d4021807b088a432c3d6899d0a4a140c86349f792a25d144d949a18d2a5ce24a8c3e90b66262a34fc04100861a7c6bf89a08d3f1a7c4a88965154627dc5d88b0093ef25ec9d1890b2276476c50f495187d2308c4a888cd928e16cc4b9469f8082010c6bf897b13ee23bc8a697850d3e2c043938a0b144e2b7c3d688cc944f1a7c580897b13ee23bc8a697851416289c5938ac2944f168c51d49f79b1228ec34f8d89160219f4348974313ed19f633e8695147627de13d897b00ea00f4021807905de2bec35282d90d96140c56f87ad2196132479e469f8082010c4fb8a270e521a7c3104a2793ee452c485913b12f62becad98a1f95b6276234fc78104f601040218d7f0d3d27de8a5890b227625ec02192ad1a5e27649318abc932b1a948e149518082010c50f43e9944e0fa4938897b132a2a6c4fb89512296242c89d91f1151d27de1f48a27153627dc93889950e3e25ec93a8a950d4a1a04a088735151d27de9388995078a0f3c8ea89f6944f0fa44bd803d00822a1c51386891ba2254413492750d3a0f8c1578a9513ee0b4c35283f50f36248445f86c90c7a2a3a6e8c3e9151e0fa4938899512f647c4bc3966513ed2a1e6118a869a5f0f5c4bd83f70d1e452c38f8911239e212c57a978f1947087c3994c0580862c049568b229637012460243e987d201040218d7f150d27363a1876287d325ec4e69757139a374448f891d10864534651895116360fa44fb4ca39a5e328c54d4d2fa4ee34bc0fc82f30e460f4c9a94b1b87c60f6c54d899507aa1e5a1f4c97b007a010493b895104d249d454a86a50cfe5dc454d8b1b0d3a0fa41e282af132a0b4ca774dd1921644ec4bd9757139934be4ca89f71a5e4a3a6e5c9e1274247c45874aa395462592697c99507be27da596c2690d3a0aba583ca1507c625b2577c3eb067d2ba6024918295b74e8455ed1f115e92ae62fd8f1e954749d457d4a818cfa1a1c340965f15f529ee264955293d3092424793b892f727a44bd4a55a042417c307905093d31d04ab885c50b9e1e8c4f48a55157a16a45744a558b5e168456a49e9950229ec2d28a9a936f0ca43c5497ba89627a45518ab915b62ec44bd89b70f5a168457749b798462c1c4db81f918462c1c020804324d2295255cd44b13d226dc01f803d1a5e308c583872722ae25ec0fc8aa300ee00fc020804300f6076c57785cb157216442bb8fb50a924212593c2732e25287e39492de93d349c44f48aa31ba2587450f8b2d0f621c746e5976a943f1eac5938c23160e1cac03a803f0082010c03c83eb22b22c6c52a8a1f12f60bbc22283c905b242ca6e8cdd12e322cb26e8d27113d22a8c38e8d89160e372c4bd83db143e0f2c02183e721fa111452a4dcbac724a4450f4dc187be4a3a6dfc461234136f65058c23143536ee4ec8c2313c92a3e9d08a8e87c70f8c58d43db87b64a3a05ec08d019602f4a914d898082010c6bfc7290c3d34ce98683cd2d6934be0b9819a98c31eb4b9c4c3f8ea61cac17f86f8986f11148a44c238e5a5c5a5f0c85f27cd2ec61f68b1b84d21a74a4f490781962c74a9148e980a6013c33c866f05a120f6a0d81228c1b039430646c782f60c3c8e9460d8932139428f45f7806a011ca3b42b5a6f20a420bac19b033a0aa405a400f80ae02b438887130c061824380800f02ea386c0c88187032a37f40878e270a9216f46ef80cf1c4238c49968e1d22d2183ca4a4175801e015c05686730e2219d438986630e0205d40c8818b032e38d48aa859f1ca60f0415a85f71cb603442628de10b7a047c3068c77074e3182306ce5307aa2f2c2d48bc68bef003c0ba819100ae065c730818b0e2219cc2cf86630e0245542f687d2856b003c0ba818b00ae06443898675032e0f0438886730b3e198c3809155015a1c2430186051c9a033c06e8de11cb616f4474811f1cb20ad42a08e5d0bee520c8c983810c1a1b1c6118c5e8bef198c38091550cea0ab47248d33279e17cc73042b59ca619d433182b5055a39246998b3717020f3c5a642b58e121c4c30186052906464c1c0860d1bf230da0bac00f007a015c0568175030e063c6ff8549056a39340678de1009e530a15ac0571ca637fc00780ad087a1c4c30186090e024cb472483470bed)))) (q (q (ReplayFast.packedGroup 6 0x2abe3ba92ce95470f24b8a4a9b80725d92537c68b14dd25a6ad28968928f13e44a34a958d0e5dc2547c3cd2f6521761fc885c94bb0f3452e4a1f8272287a231c48308c511ee24d847a8a6308f4aa844718a6211c21cac72b07292a1e39593de8dff1cac9f743418e560d0237ec6ff0e021c0c37e833a95031cd49fb4a6f878e56ba534c72b22d1298e17a970294bb1c8ca384a4d8cce5a5a523c6932b31290634293fe94770fdcadf4a27807653fa50fc0f5022d286e14e80992be9285606d8ef8813703a4afa938905de026c36a4a0b89922552501d049082a43824fec7bd229a0bd49eb8651076127de39b976693df12dcac047918e4e1e424f2c72722a91dbe4f285a50edd279653f85af15b12786036801d07da02d24eec6610cce13c24eccaf10b5e2a9a4e9c54901ea04e49d549d18dfa1c0c2b949c7853608524e1c699070526f62d08aa6868b1cac1a247bb80961eec11249b7806a3af24d9c0cd1c1d00363f1887f001926b61229550931709540ab832d074125ee01a80d70f8d25ce12c833728364eda4b6c49f0eb2113c219833a92d3056424f85910eb254fc19d8531089d25960ae85eb0b221d64a9f85590675257e3a3876892b7031c36083ff25190ac625082b081570a1c055495581a6543a4a8c48b092644524a5c6a7112613e49654947894e1a9c26a49419abe0bd40fb83cd04c2357c0fc868b04f625044a38845106e0a2cad782d31ad21a5435a8ef4928f0bd46af872306260c7c9aa8387187a1c9c3a393a10eca1eacbcc49419abe1a2c13d8d6b07462a94a32893b879a098417a81f90e461a2c4898911121639f441b884322be4524145975917d60c941db848f0496050c74541f78e460f341308d3324f6104c0fb4937926e4134209903e926f107cb984447891a111a487c03926410d1e3958305068d233609f812a8f1b140c27c8c7e8cfb005c33e469f802e480a33ed21b0ec918ce0c9818d039918be35d95eb2852579a308c693271514fe00b805124a911ee2b2862f005a11ea29dc35129590fa69f381f922be243a1edd0bd1e7a0a1c83943618e464bfa19fc7270f5a1e3203dc3c92d8501e678181d480eb132c863404387ca010634a87270f561e2a01fc6af284500ce1e8885480370f549644019924222fcb7d401787d225ec01f80330082010c00c831324e2005c13d927525c20f6c00d91e500ea27945918b0114361ce48ed86a50cfe0be4490891f124a39f445f884b0f820f9cafe833f149a0b4c1c392fd141a1b2c213835f06c2190c283813b2ec901d600c801707b649d4938872b07d225ec38e8a8100ea2854ad689e080eb005c00c897b24e20f6c8f2804325c20fa403a890b2276476c4de89d907960f9c01f80412bfa0cfc169838716a501d638e94010b660f2c4f7401b9762005e29d801924e20fa44bd80170e421c746dd801b00ea36f46e08301180a43ec03bc3870ab501d600c801b12f649c46dd83f70e5601dc03d96c32b7e1a9435686a911da30146c4867d14c62bec57a87ab0e86498428885910ec5006e1e283c9251e36f200bc53b003249c44bd861105e20c0431991e5002e0f244de801b23b624da00dc3e9184600641808a0b0bf625ec93889bd0e720bc448f891d0a7e57542e58a02802f14ec30888cd0a7618441788019060218cc00b927100ea010c03c869f05de24ec16c89ad128236ec00d90b30c1e42ea4a0c633003225ec01f80410ab60e1c577493b80321a7c938897b126e5b0c4f048cd85e20064180863324e20fa44bd86a50d5a1aa449b9777119a27444f089c724c2277249bc3010d3e2852466c97b0e721ab435282f100320c0431983e92eee1bec295869f119a2aba45dc7ab1175233634f8a690b8e2b3a34fc70d0e561eac34a89b71d0d18ce00b801924e20fa44bd89e514363b441e496c32eee1a9435686a915662c8c53792611625184629d801700321cac1f4897b2d120f1400d873907ee4a441f58a1b04c2194cb6182f922c61aa4bbb852b16262acc97b8ad48ab70fdc16c921d23b5006e00c927107d6279200bc01924e24b441eb890b002e006c2ad96571379156e8af913b2eaa25ea00dd6390036005a29fc3e912f61dcc178830111fa14a44fe401b80320fa4b2b85b313dd005e29f83d70d1e0064938872b12f6005c00d89d30e720fdcb1c957f2ce6473c5018acf0d5a2b243bf830114ba18143a1871724c214e229fc5a907d114ee1f4853b119914f639c83cb2cfd14ee4bd801924e224ec39c83e90ee601d401f804300f61e046118dc112ca25042fd872105f225444b691db123e247447e95d50a52256c4aa85c7128e252c28f844509f214f47e943e3a43a1e6a00cc69f003214fc34383e90e4225ec2d9898b07aa1e0c485913b07c6291c8ed89c32742287a1f1d275128d00f635286c8803314fc29d803d0a7e254400c8b2307c64e844f243e38e861aec4bd873907ee46dc48f884b2f1e087c31a40198e4e1de401e87430d76181429f89510d3e0fa403b8075002e0064021807900f64e8431983a124f21da43d685910ab611d438b852306220e8c1f18b071276251c4af8389088a140c875403d8a7e00f44b48bb1162500f629f803d0a7724dc5d889b2807b14fc4b9803d078e25045d88a1a807b25cc4bd87350a7e25441f4869f0e4200f45918a1b0cfe18f41fa82f50df6) (q (ReplayFast.packedGroup 6 0x146628c92c08a970d5c2a585b914f216cc51645b98e5e170437a87a50c2e1c742dc8aa08c2f381445088cf114a4bbc41c8967108624449eb868d0c2d233e01a80390d1e098496895a9051d22964a785b31289228654285b31471222e32893d69073264c2d989888f4b1cd435483f51c0a473448e89fd0f4a5d6cb5296732d9e1a344e082f1128a262451c83972ca91e968e6891d13fa453470286ef0e3a0ec44c98a8504c24bbc4a746f593ea16cc4f645c18b8224bc2d9892c8b8337746e081790b8216cc4c489450e3a00d401c80370d1e4ccc4898911106e210c144828f064a0c9c32b86f5082659cc30bc5b914a5170601c894f13261c7c8a5891110864c6c9aa89ca8a970f141eb83cb07aa152c2d98a79125e35fc4fa454b945a17042a589271afe24fa2e0c9291afe260a2a5d63313d90d5e39783570a96170401c8c610d3a1a644a289630b4e4c7c4ac88c50b7244ec8f889788b83152c3d69153129d152e45297450a962894b9f8a93006a00e416c8289106a20c441c887711161e9430b913b0d4629842e08b0523b653c44eb96651411152eba2854b148a0b6445088a5878a0cfa450c7ad006a00e401d8289106a21dc46892b51471152e2d3833f006a00e41e2854b11424c7c467883b05120b6456689331bae284a450c7ad2e7219a495a8ac12e2628222a5c3c50d221eb401a803904c20a3c41a883910ee222c98f92b515822be430b893086af0d5c2a58b210f5e221c4b885e711422bfc34988a38d6a1b7a450ca99007200ec390868b0c32228c4d348878f5e50e230ac51905da1b9a2a5ca990b0e2ac429485750e5e00ec01b88d312e21854490891f1cfa152a30ac58715622a642ba872f1142221c452861514d92286294803b006e21dc2a5c8a111a2152c57f872525de26c2469ca9915621cbc39d88d314da118449a89e31072222c45249e385b200d401c828907920f4c50c89b123e259745954935923e481c8d048d385b200d401c8615124220dc14483d3136224d41e48a191bba278a1abc35711a62a623d2c67f0f49278e5638ad291a72b1c2db8ad291a31c849ee46158b8247c459543578e5e29b430a85bf1562234c4f1835715fe18f459087af15322344422892111f62b6c4d88b2b0e562c42468c03911a10d5e54c872906ae2b6c595961d16231d043b14adb87ee5c821abc52908c21cec490891f123a235490391a50aae15441ab854315b52bce3a0957095b714a439d85fd2c0e57543b98ad30b722caa47dc039006e0e2417987250645234e536872f0b7e2ac4230873b0bfa00e43a3964b1362234c39487630ed21ea41c38b2b0ee64abc48f891d2f3a210c903821f153214a4392855711f6298c09282f114320ff41c248d39532234c52585a715a616e49578b2a91a72a6457f80391242234673e931f149522965258617806a00ec253868309f2133a30aca6d0e5e00e401d86171642229457f867f11a21852452c72f14da1ca445287a916562c3457948a58c2e2c84452876315621d043a388ff1656278c469891f23b5185e49a87af0c2e2bfc39486b1250e229459587471562278c47f83f715b5185e30b88d1918a234447f8af28c2f00e401d86170e422a62586c8ff23824aba579cab10b6a2b4c54c8ac78b4e292a546d2e32b0128fe08095e493b7481c294965106ae155a4d3c03b006e15d42c3854b0a522ac24b3c039006e0f3cb5949318b6e29823d2c039007618f430a472f926228fc5638df71622375c63980390e5e2c643d289a707064e7434a8967161a09841e48a410d4a5a4a3d2c72f16321e944988a3f158e37dc5888dd718e60f1c54689670f1f1a744f2472f8e5e269c4ed878e8e5f37dc58887a50f461cba3c7cdf7162228fc56387a528662bcc4988dd718e600e401d803705ea0f1c18e88451cfa452470e89670cfe1e3c58647a5926228fc5638df71622375c6398039007600dc1e283eb07da269c4b382f504c22a3458c89db063a211473e88372292290457987a51619276e6fb8b110712276c3d188ea951b098417a8035007200dcbc283f510b6216441b8843051e0c94375935c947f2a342d38a3e9c3b00e401d87230c31383e192929d051d3816343879724ae00e401d871b0c3137de51f85b3151937d61ea83cb176d37ce07d81669123528c18d881d0fda287a355c73b08c21aac258852d1122135200bc0171ce137b600b94c283f7005c0fd4de9802e488a0bbc01702ed379e00b93649bcb005ca5f462b802e18aa6f1c0172ca5075e00b81d69bbf005caa446b1802e1ac26eec01727d5375e00b92669ba3005cb78430b802e0c2a6e5c0172c45370600b96309b7b005c9524dbb802e587a6c4c0172bd135fe00b92dc9a67005c91e4d2f802e48e2611c0172aed301600b921a82fb005c0be4599802e1662299c0170a652fae00b91389763005c9534b53802e4a82596c01724f92c8e00b909e9627005c9274a11802e284246fc01711bd239600b88e4920b005c4824b0f802e471a25cc01709712c1e00b91be9603005c8bb4031802e00c2044c017011101d658084cd00e92c0679d84c51e712bee8b382ca95eb42dc85a84d31ee12bbe7a0828320f92b7ebbc8adba3825c8256ac5fb0e460bcc47d4acf8a6a14bc23f4ac9a34e5002561c0170942480255ec13d02512ace04394f9041e115a50ac04d1429) (ReplayFast.packedGroup 6 0x43c58350578c0e4a0a81ec0db009204ecaa795349dd73e8c82b903d1dd6421a4a8c0db03aa202c40687c9142a25427b8c0d91ee13e8e7d18fa8a0ef0f245e04f2b9e563dc27dfc41f082e3efa7cbc1411f2d3cae06e8f2a9e930934122824b1f8641e27a3cf490d8a3d1a838d0712192120c8675071891e1224862421b9f863eb20f5c1eb04363f3e30487169f8708eca138e9e9f5b091c12790709f473e8c3628fac9dd713cc77586c51f9d3ede7db86c51f853cfe06984cd136d27a67fd8fc121e643ac83b89e91e7d113601c860f091e1132846c4891b61421e82b8b1b1fd12c865908cf4a10b131467a4f5580923d5283ac05304a60222836c50309fe288a81fc66904e209a497a4f55808e3d52819c0d701963e3280fd0f5082a44327ccc0db1f313f960a1814102723f92426cf4f109a3e32804d4b1014a02347c34b97809e2e5a505d0131e7a282c8654015802a02d2803c05301113fceb3188d29fc740d485e841b215d3cbe1aa83928a131424283850119893c8e79180d301b63cea791cf2f01ae40ba790cf231fc6035c0688f209fc73cc40658f629e47034c06d80cd1e453ed67da8fb69fc342a420a90be9fa742a41a890be944b1d1c5124fcfa05e40cc7f1849316353f2e7e084151f993ee6856841521813ed620a8fb89f6304ec4694f97828e04ec7cb4f9b809e037c0444f99819a3e327b8d33f26763dca7acc5df21a53bc624e8ef08d9f0d44b1446cd8d9e193c3664f578bc2435a7a6d0af206a10548614ef181d23bc27a5c41d20c13cd657c8b6109fe2d62796c2d31e5918ee35d863a9e5b4a5420e8419207d3be60a08ef89e57033c7b14f279ff6107c7f44f1f80aa125c0444f0b81e20222781c5e10bbe44a2780c1511e013bee0298efa9e030dbc09a4eff808e3d6277ec0f502593bee611803103ce45aa77cc14502723faa77ac13b02923e6a778c0152af13bb601080889dd301347744105820a04d2775cfad16363fb276ac69b24b936c602480370f721fcc6d885908cdb00ec95c46658ef619b433287790dc61ec275fcca907e6313275ec49b0b213aee26995450fca118a753c0d70f721f243ee87d52a2613dc05343318e560cc438b4ea3853a57d274fce9f1d46093411f90969d473a7c846824321593a7e120824f04964242746c36b2d813a266ef92c688d3153ca7493b508d109e613c80309d0b034c02689b6925f3d5c2698ff289930d644974011a22e151c0048011099139e679f80bd1eed39c68048ffb1f32401c7968fe102861334a754e6f9cde132c2628f4a9cdf44742668f4e9ccb3dd426990d09caf3c942698f4c9cab091c125907295df152458d43db87b63cd457747c384c20f2493b87c3148138c624e852487a30f44130868f2ef60ec2358c7a70d6122963a188a4806709840194e2b8b46554a714c7370f3137a60278de89807095c14d82ee8403287c3f687d7103a080c1008061180538860f482149c3b03ec248845c9c0b19cc33584f09bef134caa287e508c9378e0748ddd893a1472274c483085a134c274846510de1f6a6ebc54f01ea4e0a6e0c15d0b2127de17a83c70e3e27da586d35f0d8a2c32640c6bb2bd5154e9088423027605242a94c6383f24a14939931e95271b045494b63804e2d8a630c1ed04710a0e14180bc96e313dc5b84c438e721cd439b8c4295f3140c57c4ba9892216125cbc0e301112e3e5c78f2b01b63c9a5c7c0d701a63ea25bdc05100a60dea5b1c02506212c8631e8cf696331cd45574aa38d722a8a549c0c7242d188654995d9089e18820f5c1eb04352c4617a83e9879a0fa257fc7210c252be627c8b6e91970d84465914895b70a1c3078a44959b1e346408cae8f1b1e3463784ff18cd25065f38b8312823252563cf8d1c8e3d3a560c1b903312ae633486612bb52ac639c835e8c4307ac3104aa38e865c8a3cec0b70f392a4e016802f06211a36348868c951f2a143078fca950b3f3c18c90e694f3183c2479334948b29145bd8b630b76169c5c74a6d8e3e0f3cb524a63846e4d42530c945123907f60fe9379272529165bd8b970b5a2d8a51cc52b2b15289639583970ec92866360915c94270bd41e383b0941312ec6f143bdaaca5db203ec07d074107de17a81f682f70c3c0bd83bc93fb318c614850318a927b65d497c316d5130e352826105b20fd41e494f110724d8c47684c293c71c9417a977693af021497249cb8d2246ca4e0c2f5157111ce11b847293630fd48da914f2639269e19982149347023c0b3499384b60964155498981ea52ba4c1c0cb293525e601a80d52269259e0249587090e45ba4b1c5df0292268a22ec13f08b925661fb913d2ead223e2fe8461111d25161e789fc8993546c26493b2927f03ec0b449358c061ca438b49338d364e2a498c2ff068124be11f93ad0fc202e4004800b1ca924b6602960a924f0564a8f412f86a204ba469c0cb2c5a391a239c6b92b2a11cc063840505a209d4138830b006204c498b48d18e86233e394876489cb12642729572914b1c9c8fe94190c761d8c34fc4a10d3d22862ba85509073098435282d92d260a3204ec09d01691e9639181f915462a3c53184172d0a210237ac6930dc51a363ba97268a971d5451f435786ae152c2d5868c851300d401c82d905111a362d48a248c2f03a428f45c1893a147a2dcc2590741))) (q (ReplayFast.packedGroup 6 0x1f4c03a800481e303c47c080050ec22cfc0c785cb0fa63d343af87610ef25ce41f583e50ab2462c1b6950516c605d2078c19b1f0203c40b987d3000a057c2c48b0100eb1d7c3b08f470f1100160a18e87000a1b0c2ea87b0800b01d40cb8075000a07ae1f69348800b08b403a81950f0a1e1c1f580050b1616242b1855f0ac2156403a854d041e44dc834821b1dfe2dec3bc832f0bc20fb44a881eb1f65083e3bc845108ae1c5c30e820f29f24b12197cf2b1dfe2dec3b7841f1e4e0cbc7e0901521e643bc2448edf0b423a2a3b7cff51f76433484690d4865f107c79390152e1a3dda116c6c321ea01d62e587d30e8a08b403a84a3065d08b603a81930f0a01d41168f811e461d1433295a507d6086c8cc94b51e7202b401d855f039651a47d68fa28ccb1de451f422d845a128c03a8561065f1de485b422d80ea064c03a8005065e0144116432f9f023c8c3c280750ef215342b0855f1dfe162485b90bf296a52247988f3907d6579410d80f3226a3e8c3fc85e1025638b2116c0fd16a6159c2e586c323321cac1f5822d23321574395833d07ce0cbc38b8ddb279d08b63d8877b2cce014407e91990aba2d4c843407580ea050e2e587d280eb3a1c2e98fc3036a3f0c0d88fc303b241ac3618fe10cca05743ad80050baa1ec45478fb90f0e1e442c4855f0ac215642a68143058e08b4a14905713a61874a97807482873bfc3b790d51ee63eec79d8ff51fa642a48668e9f019600dc07a81430912460a3b7c2d90ede104c73c476fa0423df20f7c76f03dd41ae0db8fc29fc3128407685229f8700140cd420fa26e4e641074f4d8ac60732002c17300093a1e3a28e86800b1d140028e870fa53d1e330866905953bae0e18372926f430c7fb8351215d0dce49b8f4c800b0704002425d81ca031cbd04005831206340e1800484373f0c10d40058eb63e040b6818f02e206f42c585890abe1b0c2ea8a8f1f7219943d88005231646a41dd400581e23cac12e8053285202248d78373047659847758f471e563bac83880049f6f2e347dacb790b4e2d827c0c5d32a653d1e8488f46927f024c49f40059f6e3cac7da8fe10bc20014a9b8549009a011c7c04e71a22639c27d6c5e11fc13a7e74f94291f593ee68ab87b09e67454c3e94e719ed24dcc7994cbd8bc232f2547c3eb0f6127f636096ad2b01274e36186c5178a2b3416c8a8507e63ee203ac07513fa39c48668fbb13a6431a4fec6c3178a32dc4fe8a8f20d53ff624986489f6f3edc7fe5169a36e46e401e42e38cc219a416442e185c60b8404449fd93fa0fd41fb8c0893fb27f41f98c7893db1b0c5668cb7178a1e947dc94ef13d93c2e3618acd196e2f1431e95b515f22d92499cc9f0b5632c2107c933041e0a947855163a7aa1b2a8aecc5507122fea776c67f0d0a291212ec37b2a120c4412e8eec8a3f128428f515987b6526a89ec0d101ba3dd228fc0e50a3d44e6340956d2801233e46795ec9f3b050409d8f9ca2470f2463b511d91d6496288acc2322d5444e79984cb20c12bbe5778e1aa1f7057c2c850f58942510a876c0cd01a63c92873c0bd1f191e8635f87a09ff701fc1d04fa392a254dc7d18ffa886710cc29c50e5a02626cc7ba504ba41623ac82550dd9e1a5512869d0d321b52ec638087130e222ec2869d0930c4e43427b8c6c522213cae7b88f2aa10700ec01c9082a19f1d94080833a9fc720040b441ef946e2bb42d58abe83db07b418881ef059519f6038867c9e5b3cb47f150c981ce19f2862c5e12a6d430635f95b0a17f0564a97845725a600b449a832f024542ee39583350ec942de3938a3f87d628fa4f0c72701ce278433e50b59f7a152486550b3aeba436a856c2d926d93e5e3a08f972ae1427e071867ca12f039c04e509589421492848c6c51fc1421e1978716a0ff026405a50699e563baa833c5e12c8941560b987d284f3104c814417ba84a05ec13c4b078e261c44583503b81fa5b42816c62b0fa53bfe0248efe9f47254481d95369dd73e8c775854920aa40b436290509f4b127c2184f978f523962798c03b006a3cc27a4c49f25a504160a981048437086c7a49067049242b272cc7a30b9e1f4a6fcd45f1c09378633186750565348e8c98380998f0a54151867a996f331c6918cc709f233d25bdcf971f4911f624d847c89d302b46fc8de11cb639642748dc2845b0deca14822c8a271a94289422d96f608b404444f196660f1c65b906916a912e625c84f0a0971afc90b4a85950a41fa7fccc5309fe30b27e9cfd31fe90a9e7fc90dd06b2425214bc2a7052d40ee24784892225408605e8f429f6f05040a38fb6800b17840024ffd8282051c7e04fe1a0963f8420f841721c909f613e80bc9f7f066c150819c800b05048c8800512a13ed67df8fb49f9f1a0434296f69d1705047454f29a6b2095c14d92c50e2d18c6318938f1f9d301e1b38c070e2d3c8e7918f289ff7448c241911a9fe340ec12390209fcb07047904eff809a3bfa7d2cfe51f2a04f47d24fb995f22d025e2c6c32d2a13fc5e24f479f72105c20f90e69e733ce47fd421b9e92086a79cc13b028e3fc43628ffc9e633d1c79c4f2381b23c8a794cf2301ba03547984373806e00e401a8f2883db07b41b983109d3b5f54b2d8a449b9302b41558dc91d3a3ab456d8e66a0f357d475192de9ff704ec0a38ffa960f) (q (ReplayFast.packedGroup 6 0xc257dc7d315f617345a986970b2605cc0ce8c11120a12ec5a9819f1a6e07240e58db1208e403c7f38f610bba04fcb8690450a9e510424c90429b631a5c2ef85e122021b74a6d939f2172497420f897321bd34de5a986971a6e411c82085dd208a1b74a6d939f205249742098973206d304636886d31821366e12691349a6f177c2f090f72202105c36e90b89a47443c2ef904c95f750e43e98173033e067457d82e5182132de2ef85e1083643c2608c0070cde55f42cf8537276e4f6a57dc5cd0d2e1b7436894411bc6241424c925d0cf24e7c01f8973182210340e481cb15f658f43a3964b1a45103665b840f081a409a65bd039083240aa655d12b20ca17748304c118bbe107420d90aa9807048c0ab93da97231b5c074809c971712c445b96da96f7411c2ee904496c727dc5ee4b53a20a177c8244b1da7c6354257bc9f717992b864fb8bde9593320c27b8c76958f0394b8d49ed8da227b2551caa30b5e16c466b4aa39a1616b46b3444d815a11345138e72951f343427b8d36950b02b426684c51ba524ce4998c6e950732bc1fa8da895034e244f6c6d70cf51b8635a86e093d3128437149e1815a123c2418f088ea71d4c8c649d39b36111467c49b795062b842228a36927747fcab342e98956450a173c2e705d20222483d7532f0910063d38400800b17540024869a356344a3ddc71f17bd050e3b98735256647c205fc6b5017e4c0a002c0052e8a050a3c6c5ad19e51e1e2d68c788e9f174c68946f187ce2dda1ddccab18dd0a061ce808882ff04cc3784005800a0a041f285cb02fd0a061dd875b151e3ee42e582808777050c2e580050776355466b85a31a950eee00283eb07da1d3c393874507761e346528b9117e20fd4bc282f507d247fc6c58925239a1e1a3c6c72707da0fac29585a1195e33e45fb8b9b07ea12ac17a87250d2209841f48a811b361e1e5518da0877700141e28787194a33bc5c88bf10776347a3c3c005078a16846578cf91a4e2fdc5cd83bb87ea0eea3a7cd691a1a16b46d44281800a0a046b48d5519222dfc5f183f52f0a47fc49291cd23c221a423a8d14850300141e282810e9e32bc6c18b9b17ee0fd429582f50e4a5e1437d91ff0e6a24946d0847523c2349a3a7c0050b4232945c88bf107ea5e148ff8925239a21a423a91e11a3d0a066d485a11b2d05fe140874f02fe35523a7c5a90b5e360a378c40527b10a066d382811acd19f6489893b2ee50eee356869104c24f9c9b091ff0de24ac21bfcca90b523252140c5a11b2905fe2d28d4a800b19f400286c30f0e0fac0bf92db225e1e8c88e97b882ff19f44db817f018e37e20bfc67d0e9e1d842c480050d861e1c96d912f07d60f944db80ad2f5e19ac33a86050c0e11e40bf80e722fa065c83a82d107e20dfc7888e8f1d8239d45c58e110502183c9cb437f8c0618145e28f0b28a105fe33e86070c0a162423c878700061d3c3b086a5000a4b6c1f583e5136e02b421e97af0c060b4c1e283bb032606348cc95e506fe03cc0bf878d196e27b4bea478da4da02b401d8e431e0a3a3c6e98e751716023c21681e10f750eee33e85890f0e1d3c3b0800525b61e342b181c106fe070c1dd478d8d8644bc3358675033603ac83a94968e9f001433e89b72f5e1d3a3c3c0050cfa5ebc4db87870b921f4a3c3c6c30f621d3e78a80ad087a1c2430187010b1225b46fc8dad196d0ade15b8af68cfb174c33e81b50286001433e87790e8a42dc0e089a68cfb1b0c002814307da19f43d18761225e1de43a290b70b120fac1f282d3078a1e1c0e780eb180641d42e591af0e9e158c0db837b0f1a144c77686cb11da23dc89d87c1084a10a4ae1890722ba0fd48ed8c10920f16842d68b5f183a33ccb618c6c8f0f1b0c002814307da19f43d18761225e1e1c3bc8745216e1c9c2c483eb07ca26dc2a685590ac6157c79493fd235e59844e9818f03863f943c68b7b120e27847f4904f1f523fc46d849e19f961054875854913d1274e4e98f4c8f1b03c43c68bc507ea3c2c54249d383360b0c84b467d800a050c3a287270b1225b42e9867c92db013c84f467d8d8600140a183ed0b121d14393867d13c21de485b83e5136e15342ea85630abe25b40cd80f10f1a070c1fa89d31e8a3dfc7ce8ff28cfb03ac33e9746947f31bc64f85a71915269e7df960881e3269c07884ff1995274e830905b1ce126de361800509424ec215cc2b9058619ea4d3c50301e125b67ec8ac7163a4032483cf431efa3f34483900292a312146f748a5890a37da182c7dd1c8d043e182810e801b239c00687f88f13201c40487f317424e040954785974225523b7c0fb28d519963528ac88c3b56944b6420f8282083a2b0c695114904be09d812e89871a0c26144b5847a4dda238c1391df911460a08ef486db1ebc921432f84b2269a158c5f305610b8e25a847084bb1cb4bb4422d810a5cea10dc0d3136d083e069962e837f1df46e541758e5636ea078cd2b09f233f2070cf71221901d667e85b31ab1001603a80050b961d843ac875f1f022cfc33287d280eb03c4002807501c2172c0d9815f0b121d8458087d305c65ce2078c0f100ea00140af85890b9605d40df809701be3ccc05a41bf8b96066c0df87d32e721984334961916020b220bac0750d860972078c761000901d600280f102be16242e581d91602) (ReplayFast.packedGroup 6 0x38607090c2859f032c1674f4388a23be47d54f39a1da032c7b44f33a7260c143f345998b32167a4ebce9513ae3fec2924f3184b20852718c6dd1c613ca663485b1192505ae3ff816a9e4f0f24a4d4f2383d25eb2788c49d25a53c3624e84309e17023c0498f249e13199c33786e29e0b3bd454f8ef50b5a2942781c6b32a22516a77ec747196d3bd62d785b114553bb64f287b09d831a049794e9f8cd219c4371440d9d460a74013958e84f310348208279206d3a2ebc490bd0822430a743c93f282e4cf255ec351157939e6786933c95f32d8457c8b9a9ce73f1c2a085451f8939c629684b128253886a148e212b45390e81290589c5b3b5410c4dd19eb240bc2ee903080330064ba84a8f81e22a3a69bc71f0e3a2f9a65bc72b27d9325e781905f0bba418a184c30907012416151890498a35f34b888d6a840b08141a0478786824f9438a8a090b3d15e63478b5a877708cc165407580ea1c0433191550fa618ac03ac0750f0e0eec2bc89e50cd21de40b883c1033a1c3438a830f067658f22bcc78f008215e45f7cd871ab2169c67e45799f6e28fc1e4857902c22fbc0cf80a310712fbe6c18ba999f2169c6aa457987ea0ed48ff89252ea235ccb718d828a431a942908594877735fc3c38075175205cc3c789e50cce50cc2cf94ed0e161c542938041033e067405193490b9a146c6018bef1932322c56683bb22323e0c828901b0af226ca601c397260e460494c4befa07607341f88bef1aee35646cf8b9f180631525f7d6c917de0f2441c96c318a1300e2fd87212c412fbe3bb8b9b170e2de45228b452ea214a439b85fb0e420be49594ba980ea279433381730b3e067429b8c028f0f57c43c34b7b8e4e4c3a3c3c0750f0e2dec5d48ca9192a169c63c4ba996f62ea42d085a318d12ea664b8c890aee2ea49ce8041196d2ea6a198ca117761e3c5a781f907a641ec823821d226234da5bdcb7b0f1a16842d18cda8f1b1e346a74b7b8f1e2dec0208ba917de37442d38e1196ea130c69f4dd18b4233325f7c3f50e6e168c3cc891d229a2f3c93b85a12c9630625e7c5a116b52ea65e78ba90b5a2ddc2618d4a97530fd46678b5f19de15dc1e495c121ee101460e4b7ba8662ea45bd85a307ea01045f74b7b87ea1cdc29685a30f32247c48e914d16f627042d08bc6975338445d48041179d2ea61fa87370f3224748a68ba9008238b47218dd109862fc2721c3f505ea5e14391977716ed38b61e383c91ba138466678bcb16be33b466e8577078e1e948234dbb85ea0f1cb354cb7994a325c6368b4f0d4a5ae428191b913952fbe5ae8ce519c256d45e44bcf9ade33742618b8493831ddc4e04b7b96f62f3a5d4cbef16f75e14522478797522dec3c38c9496f72ea43c78cb700822dea65bc3c9191f2dac2d68b8297531e3c708804116f62ea46478c6b0b5a321a647c04116f6173428d8acd191e15dc82e8cb71b760e740b9972f033d323e5a68c9118d231ec64796b8975338b41e98ba89c5b2d342d68b4a9c2350cc4f280410cc2199c5bd83c91c222dd42d68b5c9c230f2452285fb078e0fd43b987370f32247c9038dd11c2214a439091d711fa049417c8a550b5a2d02708c3f50e6e1e6449088bf07922dfc5ad817327d217342cf863d16da1c2c4a58b7c9ba32cdc2d68b349b6305cc2cf4ba9977216b45db4b7b8b9a146c5bd4a5585fe0e5c98387472d6d01d63e98d7f14aa01d45d487d299571c74a004ba98f6217346558def209244140a4851b2206124406d953100f2202c4578af70a36440c56691052d920fd439b91b5123a1ef45d4871d0b66500467c4cab9aea32c46d58da71a520fd49578921112622fc655910521f207248008cfb0a9e251a655cd291b4e33ec28d91e709f23d2a63fc6810d4a4d6a57bc0f11b512b865c083c91925295603a87b119561f4c2e6851a80eb1f4c6bf80748417082c30846f78d520ea6347935a80eb29543e983a915c201d464c8cb30e6e32c45a8868f0b9a31fc64586ad0e3a504203acae1075229543e986f700ea17341fa865315ee16cc38e8cdf16c2331439b969095ef2de466893191a2609849b046f79aea36ac37b85cd1a511bde5ce83f50d5a5c84490891d229a1bdcaf98cfa95c329545708db119612b867088ae114aa01d2570c3a91c22215c0b087d30d2e29543be819d05ca09a4ad584bb0b2e374457085b315ee337a570cae11a79374608f8dd09c231f4c2e68a551aea36ac1fa8d292e42248473e86970fa605cc0cf8cfb1aae1ad41728269055a07cc98f8d9d255a378c0034df7880a314a344d14d0f7a0f421d4ca551bde1f4c2e68a55268a2ef46ba8cb11b5634a439b877707ea1ab4b9093e31242247c6ce8cfb1aae17ec39084a70d1214a41d488c89bdf0f2c6d8cc8b0b6631ba140c39f05012beeb1e834094ab1f4c6bf8a5519562bec3e98173033e4e242cf8c118e061c2c3b14a5595f61f4c52a8b7b0efa05cc5c8819e94ab05cc0ce819f0efa164c9a48b91182236c42cb86b5037e1b646dd8f2b0d86592c9ed903b066e1844a7691891eaa29548088feb1eca376ea6c8dcba82e24fa52ac5dd1fd240bc82f908314aa04fc12693349b7710747ac4db18b3e199c33784bd2bea1b8a5c8c6d1172134de2ef968a98232cccb7c83d320ed2dee5bd85df0bc2440253cc039008e092453c4b5384d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39b476e85410bbe53523c8c25b0dba577a251c32f001602b430186630f220634a2a89e509451e46197800b0c0618141b4945523de067c19a87d3150a4b6cba28e368ae7378405686031cbd0da6197800b0cc647bc0cb8368886f002c33191ef2e721f4a197c00b065e10dc2b99745203637b22b9c5731e0a40b2388c5df1e3515ce0568603094726dc81644799d6210747714437865e002c0ce819b245a198c25187ab0e020e0c38488db0e1219ac38886750e1e1c044eb81eb180e0b2a1e0c541245d0cbe00580ad28aa0cbc1e08a851c0233421e0c0ad0c0626dc3158663031e0da64f287d2865f47bc00587090e0206740cd87d309461eac0f588db182e0724005819b033a47bc3e987090e02128c3d181eb0cc61e441c187110e1e181419785730ba6101423c432f8e121c4c38786050e0217640e68e05086e101474a405780ae396c06e8e4c813f0cd4b66400ba51617b400540999e0e02b2005ca73065e176c30286090132055ca418369001603fc04f8f2102460e5ca1688b124da52041e0400b80160da40cf45bd96664d2c9a643698016026419785db0c0a18240c58369072e047ca1685bd1d9a520427888b18b7e40ea278c00f078337c44584369a906055c33a86632332048c012836900fa496415680b486d319d433183c106d207349a482bf05590f066f8800f09e1026600581a3171e0cbc2ed86050c120f044dc800f01325334a1684f19d9a380a04cc3c113724a2c3d787ad171e002c19785db0132096c07382ef04f613c45ff89b9001e0cbc056803b1d9a387c035889f1b8a39dc7098e2f11223a426e2c011015913c600780ad087a3b747058e6d1c4e39cc1248b1a8133026433a8663055a41fc03694d31bce03cc2788e1a87834a2c3d787ad015a002c19785db0cea1c4c1e08dc51c7a13c46e38e5d1bfe51ec71a4dc7971e015c6e384111c19371e073825b05de09ec15e82c11d9a52046e344f18e2645ac33a86030cc60ab4599934d15c213c420e8e3e9c7b19ac38886750e26180c3028609299a4cb4a1682cb05923b242de4e1b815a3b6488b8e0a9b8f02b401d87c52a6e20646ff8e4b294639226e2c0ad1db2382ca3d8e3c980f0da4603400b801629ca6bdce991af60914734400b9b8a002c2fc87ad065e176ca4183352332371c70d82bf057a18ca70dcdf1001e49b4701ce1f116137c67208e1a916302b401d9537226a397445880109b8f0cd48cc800f031a520c19780ad007610f433a86030cc6181430482af1d3a0fbc720931b24a650b411d8eee9b8b065c005c00b14e5370e02680471be10cbe056848b091a3c3a008c541248d002e5c780ad087a17e43d48003078a176c3028609070e5224197819b0022370ca168dc505a65ebc005975707ee48726e2c66b0cea48ec6f64dc3869653340058bff80a637b2197c5f90f5e1c2433586750c0a182438088db065e50b4b8282c8865f182419785f90f5e1c2438088db0f5a0e5c6e183ef1b8a014c5ff8de49b8b17e43d683971b860fbc304832f0f5e1c2438088db0cd619d491d82c906d637926e1c6752ba1002e056843d291249b40058dc6971f5284a594011815a015c5c78e5d1cb600446e1400b809602b401d87c50f8e2e8441582230a62002c73a951b1b89371e0568dc71d223a3c0088e029ddf387ca9b4e3f815a10f4a314e0d815a3bbc706947b1c7d397e7248e531b862b6c72f4e999af63a6270dce5d027e386a70fc04b0092387a197c2a5065d2a363608a8ca03701cc03685249c9f36b4be58a449c47388c727813d1c35388e09d81471c451b86a1786e0a02b1fcc4664fe589a63f92808c6932301403e2b7903a8eff1dfc13986d90cf5400e07691749fff121423292cd0a1d3fee24c94409fe744142ee91029e0f120c2468f069fdf46bc89b8215005e113a7cac2431dd1132606784c89df30ffc139921286a307241b942a786a20a9c7ff835521313aee86b90d11eea432c75d901286a30a9c1a8834f1fdd11462288ef885530a64154867a9e872b341fa8a8e91b7236c3b44ef99df23d0c09f8f949ecf3d9c7f99129091e44627b3c4911ff53d7e7af86c51ecd3fee2458493223d3fce246849522353fc62c5858901113fae1fb87392432476270ecc3307ee35625ecc25523352bde2f18e1c951f2a3c57b4479a0ae1da474a8478978b5a542ed8bc517b101f603f807c830707e4345828e82ef060c0bb4dbf8e7636fa2b0c7ab0d5e15827f4c0b722413f9e27b96f49fcb12149154fe18d261b7a290c52d0a413f668dc92ae9fa712c458648b78a5a22da7e6d62118513f2e39b83f52e423eb448e41438bfa050a7e3c3f513c50c36258830c877709c41dd4fc59da248ca236c6b908da508a117c22f2bd53f0e0a893ca9f832c4c3b1475187ee303a239c7510c7611ca186c30d2ec60eca7c1cf8325a93ee639d93512b9a4f621c2c1bd07093ede35c95ea8d8f1844798876a82ef05dc36383ff23c609dc7db4c47971a56cc6234fb7897a12ec47480309f5b14a46dd4fa983965b627cec2f92e122ac23ddc71d0f753e0e9618ed49f031d0c3948768916f12c445b4dbb8e4a36ea7bec73f05f223f27bbc6b505ca571a1d9c3f507661e6a7b8c71d2eb53d8650190f89eb328ec1c493a88cdf199c33786de9eab1c343b24f4d8e061c2c3b244df89be5c027a5ce9f2425) (ReplayFast.packedGroup 6 0xc7e1433180060cc2384c0031df91c060018cc68dff000c4f646f9800632da36dc0030db51b960018b7a8dab000c5c842b980060ae233dc003150119d600190ce852f000c14b409d800602722a5c0030a95026e001809a8ce7000cb6b466b80062592331c003187d18ae00197968c43000c37c422d800608b2304c00323c5181e001960e8c0b000cad5460380064772270c00309c1042e001810a820f000c083433980060ce219dc003067517ce001953e8b0f000c36a456b800615aa2b9c0030dfd0406001810089e3000c8bd44e9800619ea251c0030e2d11e6216846688d319a433886de889b1ad4b83443d918654ea21bc2ff07010f0677d95ba83db0b3420281ec87773c0c373437d81463ce21b4c0ef1c610d161e58856817f0b9405f432f82661d4a057c085015d028609e80a085ef0f2441c42e18d760eea15bc367131508be35d822e85270a4c79142af808e3a9a0fdc7050c41046e39f89da80f3052403c40bb827e259a057c0871d1102b6243846880671a3c01940a184823cba04cc4871bad015e2a08962801f334c5da8cd4801703bc2508c048007002c001867500a619aca4b400b801e198c4f2800a801f000c0ca818903261c24387800e802f076c6e0400f836a06c45d8400ba05a076c001c00b00ae02641588057002e1c4c00180bb068255ec13d86030c124cb40508053015e01544f080ad00760114028800f1c461f143e4880b1742013c274811b150a4c0451b85e11ba502ee0018057002e028402980af00aa2784056803b008a01440078e230f8a1fa4b6680ba82630f1c4da40bba996015402980510e26180c3028ba7068a524c4c089a5135635e49268ec31dba262470a40a18006198c4f2862b01421f4a057c0af049e090c74040af9d86090474940a18016005c02b80030b1e163405080af05c255ea057c7130682579401280ff033e0b84afa40a185c2362204cc7090e021d9400bc05700161c24380876102be096c04c94830142128407780170d3e377c056843d0c0618146d682b68143002c3b080af0176002c3b080992906000c38080570e12028400587610006198c380878b0cd61b7c05780992906015c12d867301020bbc6f0818b120a1f4a05dce610cd6198c36f8f1d1e2a1784a2240a1a1920282057c00b0ec202b421e8099290600ec30286090c0e176c2c3974d1d4202ec1cb942d207649b4730800f015e3e8a05dc00b0b1a02643b0805700061c2438095e52d9a03fc864819e8143378405040998006015c38986030c1202648b5932d0345028605686031dc63c746ec8adb1cf5026602b800b02be49649ac80030ec2475433187010f1602b421e86031dc6385c73d8dad177e0c6c5fe40578016015c001876129a1015e00184791cc1000e001800b00ae028400280bb22c24ebc04c40a1801617a405040af827638ca050c0a10cc65ce405d80028143000c005818d02b21c2438080570b1a25b433a80af0ce602840fd87652176496420286328007002c0028057000645849d79793205a026696d974505dd000e00185e90015000e005800502621814303800b000a5d3402b80992f5e02b4384866b0cc61c042ed858f0b1a000c4f086df0eca03bc00b825b0a7e49b400782af15de37fa157c00f015a00eca9b8141027637f2001c00b0bce015cbdc83870016163430280af03361c24380896d05a60f1433586751bf237b4aed832f07e23e5c28983e3000502be2c687090e020a84864801d2be9015e157800b015e0014bc980570f5640b202bc00b000a02bc02b916129e60abe0058005015e04c6bc986632e7240b205dc18d2459015e057800b000a02ec3b080572f92198c33586e3015a10f4a4486050c0e5d343018609275e07ac0c692db06fa4bd46bd8197150a3a7409885e129ce07447428dd28263180c3028b2119f1015e00580bb0ec25f24331866b0dc6015c056843d015e181430380052e9a180c30493af02622a1448a81eb25b64bd474e82af17461524514844c83d73e5c3d841318016001405780bb031e47bc3e987a303d637e42ec40bb8cc619ac37180af2e722cfc55182f71aa902be00587090e0202bc09885f30eca065ca4180ba8263002c2f486630cd61b8c057818d23de5ce459f8197150a047666b971d1a1502be00585e90016179c38487010eca0474057818f017502be73080ad0cd6198c372800b167e10f40cd832f0c0a181c002974d0e121c043b28ea1023a015cb9c85db007619d43898369015e01fc11d839d016a3e8c1f78025027605041e18e8d1bf902be0cd800b0e121c043b2811d0cd6198c3728b3f065e0da49a48605165a02bca698b070262072490b43698b1a3794059853f0392071c496432f815a180c54b8a49088a2bf2002c58700090bde056860313a50abe0a081471c0d02ee33a8663055e02b421e86031c9d002e0058a728133370c15f8e388017002c301832f2906128c04c818d03163784945857311621e4420e8dc881330da40cf80ad087a0da48f784a3065e520c0058603066a466417b8df101763a8404c84370fa64b6c3c88e9d07821c442ef89151c8a3cfc6ea43c189460cbc19a8437015a47bc005948323320bdc05d8ea10fa64b6c3c880991be2003c01d84f11cce3aac7568249078113c619783352332128c17b80bb1d42026473f84f0916302b43018e531db2)) (q (ReplayFast.packedGroup 6 0x34f42e58d4509621d3a33fc72704c22222329c3f5121644ec329465b9302355c2e792411a890b7e12280d905be4e449c345958e8a18822adc3cb0ab6242c89d85950b9e3564329ca3b239a30cc317d3a11aa5156e2ad859587ea173c6ac455b8b9e35641e593190f061eec8a3891d229a0f449778b78875f0f2cbaa427d87ae156a0a1c5d30b7e274c2e585d50c5e09f45d481431aa2169c67a4143ad920fd4ba889210bf6196c39381430e4226a4b76888882871c9c33f85fb2d92194c1fa9751123a4724490877709622324b7688890a56050c1d785949113455c5bc41438a5657540a1873922ae2d149d08b988cb70fd4ba8891d0f7a5b24444865b0796500232dc3f52ea22474444867f0bf6472449087771a5212c44648d570a5616541d789db0cb5222638d87211aad09f62df85cb13a6360c1fa9751124217542e9862f1b023474b648777117e224c444867f0bf6351467584a709f211148f3827d119118be394862f1b060fd4ba8891d229a1ef44eb8bed128a5e146c291571719275e6c18d45120e270c6c24907879632aa317c62f13861f4a329cd130b4e3312317c729074618bc6938a8317ee194c6d38a6123c1194e8ab8907173518be31789d70ca61ca48ab465387462ef41fa82f52ea2194c48f891d128a355c2958725155e276e0a187391b464e8462949d797be169c5e6462fad9218bc5eb8b3b09620fd41e482610d0a4d8a317c2f507ea0f1c3299751123e24748a697850c5e2de458c8b9884fb133c13e84d693a716fc2ea85cb17dd26e6341960c935312c46894905920a0b6437d898116d5241616c86fb16d6102c35f85cf2b622f0a37dc2d9120a24542df86fb16c1259609993d8920b0b642a68965120a2d7c12e8b690b522d6a4b2c2d90e6e15345a586a504ba2da47e78f7116b5241616c896516b24abc48e87bd0a9a0974b2b890492cb0b644b28b6116b6153412e8b690b5216dc5af49658a9a0b6412e8b690b5e2d6a482cb6927462cd237dc2d9122a172c5e78b5e867f599460c425dad76259419f885f135209741f5804119de16844d28cf884bb26a442f83eb04ba4e741c189c30cce1a545b383c9122a14a439b8cff0e421bec17885fb2c4230943cc891d229a0ed40b089049353217c2aac3eb0082335a19fc96510be097448a8737236e248448e8925106e22fc8a687c1067e1554514821b131b4e745ad455590be097448a8555273a1cdc8db89250f8224748a68921117e20dc4c689a58f5a5c624c6cb61146a086a2aac9150a521cdc12e91b7124a1f0448e914d123e481c49088bf106e217c2bb81810aaa116410d939d0706270c3308a45284618f45b2433f922a1cdc12e91b7123a247c9038921117e259442f83eb0ee626549ce8b5b0a520cfc5b091d7024a270c52a8a45168217ec390974890bf097448a873710be5d145e891b7124222fc393898d132a26924c6c85f122a0974ba28bd10e4e1cdc8db89250f8224748a68921117e20dc4c6821b134b455c59a421b8d4a1a141e4826105ee0b641da8a4108421b2c21282470926051c10d485f84ba245439383c713c6455cba28b5b10be335cada8cd290bf2d6c317978510be33524b2c9650e4e1eb4b9f974522ae5c646388c7516962edcad988c7107230224b2c25d122a1cdc6378799123e481c63485772342116496a896492db116496a8c7292cb31cc2308c670b9a1684636425d922a0fd41fb96bb181225941f583ed04ba2d2c5db92b518e225b4ba28c7492db231c41c425d87ea25b41fa83f718121e4c5a587ad07e21b0cb5c86a50d0a0b6449088bf0d963d0c9d08c73280631c412e8e212852095cb37498b8b4231ba4b2d569067e0fd41fb96bb181224544b2896d8f5631d24b2d43318e21e4c36196b91dda248434e88bf27422d2ca018c72922b245467388db0f5a0fa61f489152d76339a4b1c3e5067d0fa648a8ce712c6245467383e92e8a33921f4cc6b122a339c1e3896519d21a941f491530e8e2d74b618c1a87d30bd44b28ce9122a339c1fa872722a64ad41f48b5c92c75c645e449358e8e1ebc95689351e924a1a327c38907aa1c7ca7784210c9e5024432491591b616ec66e85a919990fa61f48ce091b7258c66f896519d2236c67383eb2bee25b46358915080a0104989935119ca087c11b8ce32efe18f4b258ce1124e44da46dc8db2bee31aa46dc5a5122a236c66e49659302259467349639316339c4b18cde93172f2466f898119d21c9cba2915719ca2d74ad983d318362624b328c6a93131a9416c868507ea0984a78936711da57fc2f086ca93031e8c579496d87ee0fd460d967718d525964b285c519bd25962e785a519b9245660d83f90e7225945ae891519ce5dbc4b3d1ff124a1e624b2c92d19ce258e2d78ccc925b1c9c8ab491587925b0cae086a919ca158467148db999a2454395915711b5245666688db05fe05cc1f589c30706199c482c59f0e16300a46dc5af19cd0de61bc900e8eff0fd4679430386061dfa458c71f22960f6499248578e6e46f429689a890734e84639426f84de2d4a3c8d2d3126913c634b84f08f170f5c5a7475187ea1d423bfc20906811d4e1fa91cd2742352238bd1db181d1c4e394869b2d891c461c6824315611b1e1fa83c713c5081e30886c7250e1dac10387471d2a3fba001c0030efd0aa600182a88e1f) (q (ReplayFast.packedGroup 6 0x123ca5690d9219625a47de42259e7a08ec03f808701062c0412c90732126078401c8013206a430c112842b838e3dd2112c0d32126012c86d808d01721f844138223044a0d2c1ac862321a63fdc23d90d907b70524b74401384b2004c0d3818703123dd479e83db0179004e03f808701062c0484990130026064c0ca8fbd1e7a023c0d88ff7036a06dc7ba90c30196194a009c1b11fee0964839807f010e020c5809093217a004c7de831b2c520d640bdc1b72185004e85e9013013205b412c9073007201fc04380831602424c0f0804b21b601c40c88f3d13260f6c04788d3156216f41d189a30026201421587d702f6260c0d98f7495630c4c99793cf102e164ca8e48d3a17a4ad456d93f482db06c47fb80fb01ea05b48094567800a370204ccab1013243640a488d281332ac404c8ff71d6a076c81a8147028242bc7de80fd0ace2ac40ed9035028e42bc04c8ff702823ef407e8e8d23320cd474545678ace15762ae833a9563076c81a85db01323fdc0de81c721c9234e0ed90348cdb034c0668f3d26923dd204cc1db01310aa62ba8fbd01ea036c9f888071dbe46443ee854d0a9e5cd415490d089d7021c11d8477085619b2154d4df25863dd489e954c82db06147de412faa42432a04cd0350552179c09790d9219616fc540816d21a202647de42a991a617e2097d0350276176c2f390d90a8212340978f75019a075440588af248d04be2f390d9206a176c75a81c101ca404c0978dcf1e7a15342a7809721a2072cac484990d7613ac557819d055202d2557c1971d15234e81a813b21ae32f440388090fe62e843f488d3202607047ba95551e7a062c0c78fbd217a03d450f94ad295e0c4c18d834b215e41cc0af85b891a740d409d90d701b6176c44494e31e7a5cdc7ba8125009e037c0e590c3126e0d648498255165910c6265936b014d05b624e85df02da3cf40c5901315024344243854f1b9e24542d985a725a610c4b34859f256a35c20b6c5df029204bc80981c111a504be0a485df01a60754404812f2196201c3f9808f02da3fdc07d8edf29d215348688a8189c64b0a0b6c14903aa201c3ee81c701723dd2097c48d0a824fe2052d0d90bbe02940c58fbd0a8a07047ba80cd1501029679e90d90292177c06981d510122e8440387f30fba06f40e081c31fee3dd486180a5011a544c857950709a204bc865854d0a9e4b0c86840a59e7a43640a485df01a6075440487e9174205b418981bd03823fdc7ba8a1f011a3ef4052818d066e0f6a469c8d31ee92a160e08f7482db43642ef8f3d01a6073c0b6818d1f7a1514540d4ab14ff06f47fb416d82da59640d14a6183862982539c7bb20e5298625085e70b2200147454a55858a424a4f6c491090a122c86c90d1219613bc2af92c293cb27946a385b31b1927962d5921e93c312742188eb501d21274302809d0d26564a426d033109a40cc8044851862e58a204cc545013109b61368850926b01cc9cc46158d26184495687290f5e1c1c94392892a5e24d48cf80231626185496249db978e0f5400749d78b6629fa4d4ca9f15b2169c52849a181b65912478cc4325912326002974a9113132cb15486980c607523ddd16703ce466ca1143a7874e37ca375cf271345196e07d835902510abe046804701a600d415795368ca70d6468280b88c5f3dbc1aa8f5a8c271d043d395708ab70bec17e959687b303d42a48118865f0f641b042df8cb635641978bdf05be322c13983ff228a575cae88b791aae30cc3dd873907ee59cc32786ad05a621a2197c2df2bee322a16fc32f05be355a197c32f18663e5c2ad8d5885bf0b7c5ef832f18663e5c6ac86531aaa476c48e914d24ee1cac444432f9f2e0cbc3298d550c26354431e862e8c27194c16f8bdf144a1ec46aa8d590d4a4c648d792ef03e62de413083c905b253c493f432f85be2f7c1978e5914490cbe16f8bdf072e194c6aa93191ab20fd430986eb22d21cdc1978d3c8dd7194c6aa82df17be0b641f38b788c27356416f8bdf072e194c6aa861305b22de49ce87b11449184e16f8bdf05fe0d040f986531aaa0fd43529319007a45a447888ed0dd621dca78861316f247b46a8467f8986086a329c6531ab21e9c3298af31ab1194e32987810cfe0b945bc83a90d5a344c2e687d28cff194c16f8bdf0e5619fc1f38b7907521aa46a9874324c6291c6198a951aa119fe35a82df17be19fc4648c33260e592c20289e926a21a5c80848c98ab6194a33fc67f1192194a108c2110c2119fe1fa865307960b7c5ef8387072e19fc6198d530e72328c7ce48c985be2f7c4648c330ab72a543c1855b1aa123261ca964b065e16423c1c7810fa519fe35487930ca60b7c5ef83971c3a0ea45da8b1d16f1194e16f8bdf1176355a16fc67f0f062de432d8d5905be454c6ab42df85be35541e3865327451e0e33f83130f0635644c08d570f7658e44758c328f070b7c6aa84c319a10b7e33f89a105bd1d3e1f6804085bf355c18987bb0d860f1c17a931927ae244448589171086457c3e0874f18660fcc1c4963922b64ba49aa832105be10823a7c3c722be0c4c3dd867f263223ac6ac83f52f0a473c5bc95cb1aa519fe18993190cb635643a7867f078e0fd46ab87bb14da473cacd474f8cb61ec433fc7ab0cb635641fa83c72632355433f8a1327e647fc49291b70e6e) (ReplayFast.packedGroup 6 0x404c86193f1082a538c76f880d215e0d2c1ac854d22c2057c84990db1bbe243c5394103a76a1dba05dc42b014b02ec80981c30176404c53f80a50176404c009903502760dcc745815f031e298479e90d72aaa040c65e40a58176404c00980a4825f004c81a8fbd028202643f587f7270e589c3b780830aee0c4c1c4854d06964364857815f1d2a164205dc161002640d405b8eb31d5e0d0c3f087df0fd61fdc40080bb043e05a47fb81cd02761dbc04183f10e7e04bc7de93872c4e28e449f412f825e42bc009903506861f7c5d080bb083642f40d48e5520e605a47fb87e10fee020c1a6876f0e7e058405b81cd07e203ec09d88010126033402389b3127e059c1c4852d02f506a619e942904f60a94a4e8f3c82f7153440d80990072098c3e483b10af6216486c9207124e154424190ca825f004c81a83430fc21fdc0b48ff701060d2c07d813b0fba1f7c4008ba1019a011c0978337066a41cc85e80390dd63cf486d83bb04921ee20b4c1c902d202ec009837306f203f475a82b71e0215a454484a282d302ec009903506861f843f58fbd0282589c189816906e60544a8b4169802640d41a18fbd02821f843f59627062602ec0008377069242bc1489073232623448b340bb802640d41a18093016e424c163817b044a004c81a8fbd02821f843f596270fbe200407b8167078e4e1c39281690a561fdc7598eaf295a0d7405d92e682f702dc16384052126004c81a83430fbe20043f0881b012605ec857812f066a0c4c19b90bd20e64cbc0e48ff701f60f240b3417ba12602dc1638013206a0d0c3f087f7044a05b61aa8082825f055c00083a081771f7c40087e10fd6004c81a8eb31d5e3ef40a080f7270e589c148816702d214ac1e3973d07e657ea041c13b2681004e0da81b7058e004c2a681b11fee06ac80980fb036e06d47ba80490002026405d802f03be0b8411881e7152641cc23f803921a2153c86c80831b8102ee029800103ae004c0d88ff70356404c07d81b51eea06dc0248001090202ec86c813f0a9e434424c849721ae436c865913d007653643f087f72a86561409490af04920d2c5ec9073207e0b3205dc1b7036a000482580130a9a06ac8098f75012606c47fb80fb0132128424d90d721a227f4aa285d90fbe164c7f140838126128424f90d72196551421691ca802706c47fb81ab202603ec00990d9119a1fe43f187f50fd206d47ba8e4701763cf2009c1ab036e06d4000815d02da020c0768012810706ac0da816d0002020c02a81d6810706d486b913d03623fdc0d5901301f606dc8618f7501323ad48688ebb01061214097800d0ff23ef455e8969215d05b6250849f09363aea097c7e310fe544caa284631e7a435c21790ca8027401c1634001800206c400940018dfa00040e19012814b029481a40139fee00048098013070e06a40c28189126e3ef442890bc8177064499c8fbc800304bc79e8013017640d40a3800100fe021c04c816d0a3a435c7ab8888825f004c05d9035028e00041c3823b010e02640b6944121ae036c65e880d0c3e15c4aa7812e82db40d426884e309de435c7ba8f2b1cf232f205dc0bb036a3dd205dc01303623fdc09e816d070e08ec03f8087013202ec79e81b7218624dc55e82cf0fea1fe42688ba10bee1474aa984f521ad02ee0d88ff7070e06540c890bd1f7a0c5cb1481b7126d000600982232026000481a81b11fee03ec0bd87f5100202ec79e81b5036e3dd48618093032a0e9c85e40bb806a004c8688001206a088c80981b11fee03ec0bd87f90fc60e1c11d81b5036e3dd449b80cb267a551405d84d121ae540c86c417b83623fdc55e817a8003000479e80d3006a088c00981472026434411d807f010e02641758f7506a2435c28e84d1267a1f849d290da85d7004c20a81cb2185000600082eb1fed0d4686e8cbc85d7004c0e7838706a1000600981470446404c868800105d61fea000c013028e088c80990d1009a08ec04380990b261734a2090d71eae121406d8cbd2a6e201c3ff800085d70494026823b00fe021c95a91532b2619b49a490cb1eea00ec241864d05d644d42d18805127d1fee04c87d2844706ac11146fd80260e1c1b9464d809a00ec24195368c3f072c1b942eb9fee08ec04c80cd05d61dbc9a7970d1dbe1fd42688f570b422e8451389552196378c79e42eb9fee02642a6854f275e4362111c013070e3baa041c1b51cc9004e8578013206a088c17590d701b60eec12c9073007201fc04380831602424c025823b01323ad47ab9537027605240a08ff721b23ef407e89690dfa432c859861f21090bae1118087013251048578223085e004c81a807f010e0264175852488f7062c80942eb89a2096485983bb00fe436c11d86c30d660bac83f866d2692404c7ba933d0fc221f4326442f8132378ca2786b313c10eee86d80990926123c24490d7219643446f1944f085e0eea111d0af002640d412c9073007201fc04380831602424c02590db1e7a088c23d81c90386072c7fb90131eea1fec2498495091e122486b90d9219643442af8a808ff7034c11d807f010e02643dc95410fba435ca8984d10a3911ee81a813b044b07247fb4223a186004c81a8f3d01a60964839803900fe021c0418b012126078402590db0476026475a82251fee04ec1ac8223102a20ac3dc87fb092a)))) (q (q (ReplayFast.packedGroup 6 0x4b43f64015825e0f2c097801502ce3da4055818702f656dc4fd417b825e0f5c00a81671ed202ac0c392d9128504be0b38f6901560054b8c8187025e4b6450e412f8792059c7b480ab03223d440288f5b002a5c640298f6f004601cc44889771eda084c581845314a23e1c2228a9e802b059c7b480ab030e06447a883c501423de40298f6f00a23d6c037802100e200544488f6d042a46748a9812f02f623e450e417ba65649ac1b285b8825f059c7b480ab03223d440298f6f00a23d6c00a88911eda01c4010821522a60f544da898f0b66265a00ac0ab00de01b40388073002902ae09796cd1e4a059c7b4812f126a3e1c26681851eba3c2c0508f7900a63dbc189833701563db2097cf25078a02847bc80551f12014c7b780511eb601bc7a8817b1eda04bc0cb919d22ca3e4c31385b92c2226ac1ea8b16832f008c03984531ea201447ad8313143e1fb446180531ede05ec7b680a11ef20cac09c81671ed20f1402a8f8900e215c430587311f26090c313848912f2191c00086c32e8d04be0288f5b00a63dbc792817b1eda059c7b4806d004201c40978313032e09ec142821700024ab4177412f80a23d6c0298f6f02f63db4097919c832f01547c48f87090601447ad81391e4a287c3f387ed0fe221e43eb889f109a065c7c8854f0a8e16020cbc0551f12014c7b7950309a253d47c9417b850e2242097c0511eb60084038860b025e3db476a821482cf0f140e7817b02ce5b340d1416782f6059c7b680710042085414e841d0001059e0bd80511eb604ec02a8f8900a63dbc0378071007208f40cb8f8703525b347a8889102ce09ec3f68ef1142a3e320d4c0531ede05ec0288f5b1e4a0a1c44881de832f014c7b7823d00a23d6c09d80551f1215c424181971e4a43b41438908832f065c7a8817b2d99065e0298f6f00a23d6c037806d00e201cc112417b80a63dbc0288f5b00de01b40388073032e3d440bd90ed01b200040d48f6d044b224400ac27b002906a600e8ea282f70c4c0288f5b032e3d4450f87ed006e04ec0bd4197832e014c7b780a11ef20cdc7b6823d2e3206a2100c485218906a60288f5b027601547c4802300e6113c782864d1f0d065e0508f79066e3db4395831300aa3e240298f6f00a23d6c037806d003a008c038807321da03647cc818b0002536cb8c8f5d1f0e03ec00a90791e0a26dc13d932f102e1fcca7485e71f2106360288f5b027205ee02a8f8900a63dbc096cf951f25028602980511eb618bc05081a9025a05ec7a8412d832e3c9401a80551f1204b47b4837d031a12247c9418d8142014c0288f6f1eb604f40b480fb08363d740c68f7a825b028402980510c5e3d6c09e8193030a3dec7ae8f0b01f604b43fa8801074e079e0db8f7e832f06440cb81e71ed106a60108071062606a47b6821504020a9414e8f7b04471064000420180e20c4c01081a91eda0854050805300a218bc7b782411eb604f402a8f891e4a00d41008f5108e20c5c3fc8f7b0536000406a8ee91f25080618996cc83cf106c7bd41a9814201447ad813d06320c547a88f7b0326065c0c68f691e4a43b47ae8f0b1dbe1dbc9b887f50b461e12050c0a1062601447ad80551f12153c7c8854d070e01bc010807100e61644b6685eb1ea23da418c8317286a3db44e38f7a814306a40f380511eb6014c7b781a90402213c050420180aa3e247c6848500a60144317892b1eb6153c7c88f6f048204f42b88a15226a3da42f589d50a0a27120f3cf8d00aa3e240288053070e0dec7ad8f6f048204f43a380a10702213c17f8929142a06dc7b441dfad9a3d420d4c0551f1201447ad854f1f2201cc0378eb882f74ca4238416984820d5457441678636287a097c2870636080205dd44f0d665102052c4ed25850266025920c8107482c23e40138ffa1fcc44f880710d2160a000c0a51eea00040e09012800302947ba812f21ae004c81a80831e7a034c01a800110022e840b490d901763fdc09d8049013203ec047816709ca434424394e90ff244d40e595751d16430c24e83f321b6432c455890f04863ef483981a9212504be0418001174205a486c80bb1fee02947ba8013206a04bc8098a0b15ee15342a794df21a104be0528a84810705a486c8013206a020c86b85e3025d020e0528f75010605a486c80bb1fee153c868809909c904be0528f7502d2436405d8ff7039607048098013206a2abc154408382d24364009903501763fdc09d812f0fe6201c04180a51eea4d2409787f910fe026421784e52196434423184d12872146a097c0bb1fee004c0bd9034800302ec7fb8013206a1fd4000812f02f7239c3b7847b1f7904be05d8ff7101205a486c8013206a04ec0528f750132153c86884e50107435c06d954680030004009817a8003004c81a8f3d01a61fd440480bb1fee04ec0528f75000207540e081cb2026430c7458083011e0d2c1f99253025d05a6009903502d2077c7ab412f9be604bc40141df802602947ba80011bd2057c0bdc373014a072c7ba416981763fdc0528f75000205a486b8de902b2057c7de90af02f614eca5690c306aa29520bdc0bb1fee3ef407a90af002640d43fa87f30fd2201ca5790bd02f6034c79e842f031e404c85a938682f702ec7fb801327e240d20b4c0bb1fee004c81a80db027601240528f75000202640e081cb13da) (q (ReplayFast.packedGroup 6 0x344361847b113616c4287447b80a2401409c803700a6427404c911088bf0344286889711321f745d0933d2aa640640c58f4488570d2402b86c3003201bc02a8053008a007c011804f00a201cc00a845f0d2a5aa426e842b024646742298fb308f64014886909d22163f44840910901a2121407a813903c208f421687cb00d61f147f287b510de130422284c7012a1194b418b0a88f7117c26e869500aa013c47486092e0227cc1fa8a7488bf013c02a835514e10d261a48057003201540278015086e23a455c860909ba117cb9c847187ea2872231c04f002a015402884628693015c00c834888c732b4805434988c61374027801500aa10dc268847103b616ecb63816102e23ddc13f825f069228142d589f086931dc41fa8abb15ba25f41f984b1283e1a3c4f588b92c2a0d2458f44718bb22ae40bb89d907ea1d22231c5bf0e96013c00a8055086e172c4748ab90c12118c57883f5140d118e23185a515b9118e2d283f5140910de88684d322150d3602980510699015e02b84370816117eba28b30886f102c02b80190d6a3ddc20283ff1fc225f44f58a2110422c2a217c04f002a015402990a109a6428a215d6a90042008c8b2872d07da57621f4c4d30c4e428a1ddd4e126f614c202bc0550032013c26f8056874f16a45154057874e5d1452880190e0e008c03986e70cde015c2278e6e8237046c56c43a780320df42df802300e6113c02a803f07e20e9c48f92070e0e014c373866f00ae39bc1f48a43144628ac3b685411b7d015e036801d016a0b0c380401980ae0df400c43a7a3e24784533437d9dea28dc1bcc5b305bd0d76183918486ab23a4b80427f80a6013c35a82d080330d541bc87a30032015c5728b290046008400e801f04fe5e3435687271492129c8ab896f0d22168c5688b27142e0fd413083c926c509fe2e6835c8033015c3d180190e4e0df452f827f09f228da1bec055009e27747768af107d60f941f68a0712c2174c261885e84ff2bc452f9157146e129c036801d00e2258417780b504fd00663d1837d00310b364de8adc80330064393806d00aa014c027807122ae0bbc54640198e4e006453a8a23059a455c4a642cd8d4a130c4e589f311da599489d91db13910066036801d00e20b341d3892d05de02d41dd84a70d061a9c02983f504fe478400c89211126501c89080bd06e63cdc313896a87771a9c48289490d0a53c447682ea874f1c9c1dd9157094e01b400e807105de02d41d343bb84ba172c51585a114610e9e13f96bb128509fe34187730d4e0154029804f00a25d0416c88ef11da3a947fa8f73211e3cec89d914101960234ba8827f0ca60fc457a86331f750b36353872700da015400e804f00e2296434184a722ae0bbc05a897d059a5d0416c8a2111de3aa47528f3b07ca450413f8af4859b1ddc25386830d4e01b403882ef12fa5d0413082d905990df63d1850320da29642e9825c86f30d5402b8b2515da0de435b8b170b9e2b641be85d70baa29c455b86ab0aee2a7a1bec50314a10de602b87b086ab015c3d5837880af0eec1a885f10bd21eb43d78057164a09f61be85bb15a1015e02b85bb1351046e2d38a9e80af1a048f8891d0f7a248445f88d51cfa1aa402780730236238444a96fb0d92265424282d304fa23fcb0684d308be0d541d392ef08ae3e147af80571f1d0e9e4a989570b6a10aa1aad3a3131d09f616e82d327460154029805104fa1e5cade841d15363fb409f8e4284fb0154029804f151a0d5208dd1f1123a1ef49d1806f00da01c4039863d02360d542db8463085e1cac027805513ba008c039844f1ac1046e31e91f1123a1ef49d1805500a2046c1d389d10b6a5d2c1c3843704fa118e4c785ab133509f6b2592ef04f910de037806d00e201cc217ca8b0b522b1213ec42b139e09f44a9442b8e3a16a4968895c86ab4e8c4c88a6525de296c1aa894c874f4e8c4cc8aab25de29dc4ab83558e3a4b4208dc63d23e224743de93a31242224c2308947131e592c08d92ef1479046e8f8892111aa5de4230891d0f7a247c08d83a7139e254c1aa827c82371c7408d92d112790d463d4835087770dcc3d68b1707762a4220cd4f111da26521ddc5a90b762b2a1d3c06d00aa013c028807112a60bbc16c892f1fe90df62d48a9686f700fc58b43799e0a2bb21b9c7430c750d765728a970b422b421a8d61d154d0d361cb84368693015402986af2b290c5635683a885d71a9cb7f42e1833e5b540d142cf8db213a2166cea52b910ade1f9925e855314e4251429b8e56308c2514205804e308c140820485231c94b2742879382247a0efc1df0b762ef20efc217050e0f1c0ef8bd2850f085c2dd8bbd04c731dc112c5ad1925085e2dd8bbd0b6237d20f3c6a7094e13e426b41df8b5a2f920d4cdf517a5065e4da83cb130d063635184ff11c647420bdc85b12424d0a0b3c0012262408a097c24b049e1b22096c6a507ea19fc8e140ab880e298a050ce2d1e61027e07e81352b1a157200ac09f00a23d6c0298f6f002a0d640f34015802a3dec0288f5b03263d4403993850a8a3e442f58566813f00547bd80a11ef237ec7b4812d0156027c7a8412d80e243b406c8f9900020a8404d40ab80a23d6c07a8037027602ac1a58129031a1fe2055c03701423de402a8f8900a63dbc0288f5b00de01c41d08313143e) (ReplayFast.packedGroup 6 0x546994071802a3012037c01502f901b600a853280ab00545914053802a2842028c01511bd013e00a88e4808b00545874031802a461a011c0150061008600a8088803f177c2ee8f62803b1a948b14019897e161a00ac0190b7600544d4802302d1005600a80190bde17b4022801500de007c00e971922a6048cabc819a8033008400a806d00e601c402881e3162e015428e801914a2014c02792650b9a085450e847115b20ba44bb405580a2005403680730a461014360811a80a3005402a80710032279c02889b5008a2c5c3548095143a04c41e2963e8263014c02794ef05a60ffc163409580e201444da8019002a01b4029807302625b0ca0294ef12ee097c16982152dbe148a038c051003200541158055032e0e8c03880950e3e29b417a81ef13bd065e0288071003201441158267002a01b403981fd137e1474029895a80ab01b402a8073007e065c11e41fd80321ce41fb864f2eae0e2417983d50e3e247c48e884310961ef49aa8321262a438c8a585af0f2e09140f081fc84cf013c503899f13aa1c7c1ea83f72afe193c57282d31df108ae3a3822b0e920ff41ae422b802a078c028801900e208ac57189f70b4a2ab42e58aca84570064028807105ea1c7c1d1809503df1cd4bb341e380da015402980732b2a00fc0cbc6b90a4501c64cf85af132d014602881e300e200540368053009e01cc1f882d104fe065a038c0710d6a00540368073032f1b04291407183c60064036805500a601c491d822b05de5b4c0cb826703de279a133c26712c225dc2d8894884cf1ce44b3927684570054036807305ca14920cbc1970455078e13481e2847b0154029863683c7065c00c81e3143a25dc4f383c92d861aa411e41e3832e00641b981e3137e07be49e86f713bd078e12f819700325d5c48e914d03c6250c1e591a283c700648a6976f0455065e96c804583c601140cb817903dd065e0cb804504571d2450e4197808a00540368073032e149410ac26905ca1ad491d4197832e078e0228020832f00641fa804502c2065c0f1896111ba0b7a0f1c01902c201140cb83f500aa014c2d281e300661a84354863702e62b2a0f1c17312b9065e1fa805515da25dc1e483b5131247fc5928925239a0dea0b4c9d7146101160b080190b8605cc0b885bf032e01140f183f5068a2b640b48a7083c7281473889f2832f070c00a85ed15725ce20b4c8b72e4101164ff8345156d008600a97452035006601083510042011400c87ab13b22cc2022c0210f521e9c00a806d00e6148c35e879f0235008602285c5004102560cb8095078e287208dc053009e01c416382d104d2577a04ac3d5032d008e2d583a6804301bc00f802300e62a9c0109719256a454c4dd812308a62c2c8ce897d03f25d144be806d00e2267459440518e8e0d32010c0211661011602285d7012a005403680730a46046c53886b7162e015402980510e9a17544f38ab708c2428480583590816442a08dc01500da01ccba28522812b175435b8ef515c600542798aa90bae297c04a85750d56046a04acef515521adc57185d714be118404a411b8b9e2afa04ac055224e1dec00f82df0e821dac608854506763f5a02bc13d02d101165788a590b5a2a9a010ca590b662a9a00cd01b002b00640228f970042046c00a8af1012a29d427f80570b9601548928abb08c20dcc58f40959f2e00640228021002a0854134811b15e2013c02a89dd0c0e0b3200ac01500af046c00c827d22a607ba00ac019002a046c13e915306fa294200ac11b003201140108055009e09f400a89ef0d061a9402a805314be140c851912500ae0b4c36588ed2276476c4e4913323e2299a02bc6a500a6013c8b982c714ce0fc48e6862727a1005613e827b003201140108683009e005421784a709f23c4c04a805723cd0256352877311de23b48a0913b012a078c8ed975123e208ac1fa882704cd015e00c804500aa013c01084f9085e118c13e827b0d06005402982d305ba0b1c1f881b72ea24afc49080bd0276107445f8057220658341528349a462422a13ec019008a0084027801500da0154029801d00e20bbc05a800105b22a344a680bd00ad046e00c8f97008a046c13e83a70b7628c213ec019008a3e5c08d85bb0b56275a11ec373162d046e13e8021009e005402a8053047a454c528868302360b4c8b98a8d058e2c5c53883f1239a13e44909125117e0fa4b06411b8d4a015408d8a7123ce23b489d91d923e2279c8998b16823716dc08d427d804201b400e802300e201cc17780b5042a000416c86fb12ee4ad42298e6e847b08548a98b30842b01b403882ef12fa0b64000405780aa013c72b8f4e8043015c592806d00aa014c010804f00e20054b8c9153256a26bc177896f042a2bf40fc90892116134c5468a6a80af09f45728a490b5a2a5a022c0570692011426e8055009e0d5453a88e9157218241fa89f2808b0d2402b86c300320154011804f00e60054886910b090a01147e8845f098a113c8844045808a0c4c02b8019221a01548858485009e00540688051200a10ac1a486c3143e1fb444e850f0b621432022c0570032443402a910b090a013c00a80d100a64274028900508560d243618045004201c4b668fd1006e04e423d850d1fca226411f823d174200048409553042a0a747a2447b80aa442c242804f002a))) (q (ReplayFast.packedGroup 6 0x44ec63491d9067d05de08e8cd9001e006c66d8301183205dcb998b5b2b6607d45e341778036336c0bb89250f8224748a68921106e047466c800f14520b9a180c177124a1f0448e914d124220dc08e8cd9001e006c66d8a292b9e0b9e634812d0e4e455c5ad4177801e006c66d86a523b230640bb95cf18d105de007801b19b61a948ec8c1907ea47349d08cd4823b003c00d8cdb0d4a0b9c634811d178e4e8c485913b23b2573c60c411d8036336c173830a8037006c4c08cd88037171416f85a50b9e03e2007c00f00363364180834c803704745e3800f003633541ea871f060e30641a2817716b61a3c2e78cdb0d520fdc478417799ae003c666811d178e0d141a88c690d2e05da1a8c9f70b9e336a1a2c11d178e0c1c60c82f30e3e1dc40078ccd0036335407c852d0e7a24448a58b5b2e6631a44fb830119b50c1e08e8bc70e3e0f5400d8cd5001e333439d834519b61aa41738c69060e0feca0893110af10d1666b840709b904761a28c690aaa33641738cdb0b9e04721a6c25d19b50d16b2b811dabee003c634830119b6047412e8cd88603184c66b400f99ae003c2df88bb0fa622ec66c872b0b92165466d830105ce31a20fac3df231d003e00785d519b5003e5e3801b19aa335c39a86a903ea573c00741f598320fdc1a2800f98d20b9c0fa800f19b2334c3a781f716b50d1613983ff2e66575c5ad978319b1006e00d8cd6861757dc634401b8036336c2e2801b19b61e9c2b08cd9007e54849568cd3061631a41978bc70d0e28a49eb867d28722d6a197c03f0e861cac4e687650abe4ebc8b0839f1bbd0c2e00d840119b5006e931830b18d2158466c803f2a424ab4669871b18321ce41fb801b05be16fc1a2832f16b50d163d7803f0d5e1a5c2788511283210d428b84768037158466c803f061631a460c83f70e7254849568cd30d0e1c6c2d280f9068a2d6c301963319822f1c356801a868b0fdc39c832fa5a2242c89d87988617158466c82e787ea0c2c48e91cd19aa0cbc66b81f505ce334a197c3f5061624748e68cd523b60d12185c3cb07ea45343de894507a21e5c5e38b5b25de334a174c3f511da0b4689d975084371a9420c400f87ea28a41858cd50e6a003c66b863d236e334c490891d124a1ca441b88bf229a1ef43e0821b16b64bbc5e393a322ae3362007c30b03ea003c66c82d1061607d40078cd900820f143d58cd305d2335435483f504c20cbca028c18865f1d1c5128b11178d003e1fa83cb001d0c2e1858cd3065e335c2b08cd905cf2a54173432f8616334c1978cd9152a0d169d08c18865f1d0c1fa8a290d764e8431a8c19043e1ce4bb68921123e24744928837117e212c8a687c121c6086c4c68bc686171d0c394830b19b21a64b62430b83ea335c3a18c7f0e262d6a174c7270e561c640fa83f519b2276c29e82e7a4c630620fac72903ea33543a18a4683eb0fd435491cd123a0b9c66c8945075207d2173c91d229a22ec5e3978505a31d3c5ad41f5978e4f8c5ad417587ce2dfa08ec0f902ea04740fa85ab19ad07d663f81f4823b03e42d583f507961e0408e866525de1c6c669417581f2169416f888702ea07d62d58b5a82eb03e42d282df07960c540ba890b2276457cbaa41758f2e16ac669836d198103e60fa8d4d065e0d1416883c501f232240ba890b227628ec3a98c3082eb07d46a681751a960b4407c8c890d4a55845ee83a90de105d6174890b05ce2ddc0fa8d4d05a20f140ba979a85d317146a785bf1a760b9c5bb81f51a9a0b441e280f91912457cace82e918610b9e17386131a9d0b9e0fa8d4d05a203e464485bf1a760f9c5b141f581f232244c08d4f07ea0b441f583ed17ba2ddc9f391ff124a47346a4856103e90b461688d4d05ce1e3c5bb42e785a235341738d4f0f4655a2173c0f919120b9c0fac1f51a950b9e16880411a990b4607c8c890f060b9c1858b77069a30c42e28d4f05a20ea21a6c0f9191205d46a38a95068b17146a7417581f232240ba836d1a9e0c54688430b85ce03e4644830b18620d146a78a9514da351c9f18bdc86171e0c1a28d4f06162f7417380f919120f2c1fa82e504d25afc6a38bb5108e3522173c78301f232241e5834d068a353c1a88c3106160b9c5ee4351869a03e464483451a9e2a545368d4725de2f721a6cd4b01f232245bb8c7f1a9e0d162e28782865f0c8416f41f58986333a07cd5f104e657441e283e507ba2f741f08b7718620bcc1c48d4d0e3e1dc453e92d1116224444858917108644ec3e09355065e07cc0fa8d470c22579c6a58d4923b60b64351940d2646353c2eb91390852190407c8d110a025c7a174c78113ee0f2c1748bdc8643176c3c1430b86162ddcb218c8913ee16fc69d430ba296242c8af97852b9e3222174cd4d05a20b9c1d48b7685cf56e464483f525de351c5da8a951a924e8461842d18d521ab46a484731a210b360a981e2854b0be41d8429b8202596200ac0150535081600a820484df0054137400b802a002a140c015097109fe00a8ff084fb00547e04267802a166212fc0152d9508f600a828080eb005403a422b802a1e1a10ac01505cd07f600a90c883df005488a41e3802a2b0a0ebc0150d3d06fe00a8a08832f00540eb417d802a35fa0bac0150d6105a600a830a82630054526411b802a06fa04ac0151b79022600a817480e7) (q (ReplayFast.packedGroup 6 0x3a6c12981e2829717fc2fe854d0aca3b3c2448466826f090c76d409f891e3b6a02fc05f03623942033ceb7049e3b6a032c4151d8d017e02d8eb7082a0724763405b86d60dbc9a8919880b318042fe806500b239440a081470276382475b8e2500b60d2c1b791991d064df40a5405b80b2394409d8e25028238240a38eb702923b5c09b8db9013d016602c81a51c4a04e40c28e0880b3016475b813d0362389202cce3b00be382409c8e2501ee016c02c86010bfe019c46b87b30507024c0a2c1ad1bd5019e76d806700ca029e2fe85fb0c91017e0a2805f00b6016409b8db90c0217fc0c88dcd011e0b0c1418e25027e03ec76b87b30fa2541c0538ecb099625a42fa8ed2850706446e681ad1bd649642dc8e9b050639aa161c1911b9a023c0a2805f00b6016403286010bfe047c0a5881710361ecc3ea80fb06e6403c712414b8c0217ec1a2414580be019430085fd06960b0c76b8145027e052c7048e251d6e061407e836f06e238ec7418227104a2e841b9434586260cdc1a243739b7206446e6808f014e541c2658ecb1da63c4419d42c38362389409e8eb7027238241a5805b00b218042ff82c31d0609540cb81850322127c2508e3b1b9a3b2c76980fb011e5934a8d42c38272382402d805900ca18042ff85fd044e209441387e1058637ac0d38e3b01f61ed41b6c08f06bb06446e642c382723824161835381260d460c28e3a868b07fc73542c380be02e2054d0a70151079e172851b125a5ccc0f383510f620b0c1ae83450b6232ea1a2c92d05ca09ec2d88db71a6a1ab427b83f5221a1e6c15e82c1036e070c48e90a31f1a0d14830901d229a0a741a1835321161f84509881b265d0d8635684d686bb24b468583498b5e003a161c2c32e6624b4172827b05a60d740f583551a1e33241fa8fe7221a1e6c15e82c1036e2484851834520c222fc14e81d103a60d24366435d83d631da161c2c32e6624b42d68f28858724b41ae88ef06c2140c7898f170d0609ec161910d06da129c8a083a5075a440c80e82a103820d121b6c3f50b6234e21b0c5b106a90d76281973305a6479cb7e86a50a2632149d082c3185e0fcc88642c38a063c64496827b05a60b04161834505421c0488184a506ba23bcb7e83cb06a90d762818f130d061ddc2d8835522820eac0e1901c86ab1a943538d3886a709ec1d583ad2206443415082c106890d462e7892d0fa507ae2d7801a83cf0b940f381eb19f20d4c0f582e506aa2fdc1f3892d0a361ec41a8435585ca07ac67c9733195e349c0f38ec127ae242c89d83531b522a0c8f043538b9e16ac6c141eb85a60b94b9981e71d820d4c6628c6f0d4e0d6c48988bf0d96142466284fd0d4e5ccc6378a33146a37bc7608355183e0fcc0f588650f7a0d6e483801a86ab3b0466296250a1213f4353973318de28cc51a8def27422c849778bc527ae245c3e081eb1f2e3d0a1a9c37903cd07ae2108425028e04bca9b41e7ae6624b4172851b05a633ec6d38cb12d3a34a48f386830eee1a9c25388ef03d63c4c0f39141078a0e941a8840b2219079e169892d05ca369c8f388ed111a09ec88182a1068a02dc0f34351ae6624b417282d306a2440c6f78cfb1b4e32c46d58d2923ce1a941fa88ed221a44ec8ec8df686a30b9413d82d3159a2a3c7a1969d2d923b041e5885521f2099415e82c121363dec05e80d11e8202e414e87e120fa206c413853129de4cba1a2d0e71e9d0c961c881d108450b5ea9b8149027647aa16ac7452f490a3e06d906683cb03dc04780d70861060e29b802282c73b7c7f5411587ea09841e49686822707dc13083c705ea14ac2fd877505aa0b5c14788cb06c2110c21f88451082044c41b915f0f9e04540c19277076e0e9c1a281630faa209c0f287b6851f0b5c16a81f70d16104c1c893e70226216c221956282cb05942c9836d19b624b4b238d0e84530d546b541e584521f320b2c37306a21c8c30585fb0eea0d744a0852b06f6295c5298b6b18f21a2c0fc82f5079a09841be8165250a5d64147824d02260d1405381150faa0c9452e8827108a21040b18e7d22be1f3c30c93e7087e1edc3e6835b045105961e682f503f21a2c391883510ee210c48c8618822709841e682f503f21a2c29587230f921ee43ea8815074e044c1d4828f106a20c443b88431382457c18f83b727ce05941a982290c32079421f87b28453189411443a9868a029a1d3c261079a0bd40fc868b0e4629747078165014d0df631f86431a1234342d485611a1d0d161e6808f06890dee305835d0b4e25021aec35d06a22dac0fc868b19b614ac1b987230bf61dd41e9837b1a1e0f944b18cfd0086343431e82d91a12475461486e926aa1cfc4228ce9117e11d41758cca86f716a466d435d8b4e5aec1ae437386da0d4466d837306f631e21b9ccdb06e624b40fb8b6a86f7168467e896306e716a4687436d8b4e182c1aa835d8b5635aa1aad6bb125a25021a8cbd50b4e2f9a1a6c26105ea111461b8c63119623142099684868b098417a8a5d076e216c73e85492291007e00f8f8b0bc23d92112c34d068a2604112434d868a171457987a319610d162d885c50f02173c499433f8b460c2e2d382de860f097467e419980a20662180c10102160662174c5a300350b9e12e8d0c82ef0404091401b82ee047466c800f0036336c35288ed05d2) (ReplayFast.packedGroup 6 0x4dc704816d1bd604440d2818506da38ea0d2c04b1c4a012430085ff119a1fd40d287b482db3b4c0828e51026e38240b6814d034b00d41ae414d81a2017c765804b1c4a012402c86010bfe1ed40a687f509a2134c0958ecf0a9a4b0a0b6c13706a6382209bc05f1d96012c7128049006e03d409b854d0a9e04447678deb25860344268814d011a024c6e681871c75053630085ff2f1504de0258e250922239c3fe889f0bba04da099c0590299044602f8ecb009638942a6854f021b537c76741059da6178c06d849100be3b2c0258e2500b20754403887901e601ae2ff85fd0a9e119a02fc06b1dae17ec2ff805f0265027e3da8ec480d7017c2ff85fb00d6382404f952c80d7017c01d85ff0bf63b6c2478449020a39440888eb700d6012c712804900b217f42fd800b1d36093406c810c8223041472885ff0bf6017c76d848f0892107c74d84c51da60ac477041078e8a1642082c5fb0bfe017c76d848f089206442668dcc80d71314769405f813e017c728886d0fe6012c71281071dae0694704815900d6036406d82c302223a6c7698e831c76002c0b68eb680d700ec430804b1c4a012402c806b020a053e0a58e9a820b012c712804900b2218401d806b0476041c76b81a51c12056441181e31da604146f58edb0c52053a082c1071dae0694704815910e21f544368879007606b4767810501ce29ec6e641ad8bfe17f40ff41a5807621840838ed710da1fcc43c804b1c4a012402c86010bfe17f407a87b3035a01ac0d2814b1bd63a6c0468dcd01ce06e475b800b00e23b4c24d8ecf03ff134c23241b980963894120853b1d060af476341ad80be394443087f110ea207c0258e2500c2036406980db1d363734769800b143e3adc1898253081a39aa0d2c04b1c4a012402c806b02963a6c0d282c11d8d06960258e25295a0d640a7c2bf1d05052e1268eda8223034c0c58dcc820f017c7288823115a01642a085df248d017e436803b00bd041643088750096389402480590bfa17ec6ef823b00d6386476d40e39d063adc25a8e6a814b012c71280490c0217fc0c881851b9a38ec04780fb0f65017e0258e25009218042ff81ab036a38ec6f580fb0149012e0d8805f1d9600ec30085ff1ca2012c70481c7037a37ac71d8047019a024c07b87b50fbe5362025ce5100be3b2c02585fd207615342b181c7037a15b476b8deb1c763b3c24680cd08f221acaab405f80be3a6c0d881c901c63942079d5211d9d038e20b8ec6814b024c3d9405f8c0217f402f849d01de051475b80e31ca2053c697907504763b6c74180a51dae019c46b8815044e0d3c0d78ec6814b053c0258db9014a04d40838ee081c7017c0a28eb70096044481d8e0901e63b5c16681050476095c71d80e31cd503ce02f81451d6e04440a580f3009640ec7048059101e1fbcb4c93391bd606e471d411180be051475b80a51dae04440a5c5db06d23b82052c2cd0476095c76d80a51cd5051612d8318822315340888373026f01642c14111916603ce41f81ac80cb125421e806680bf06c4079805f0a9a39447698ed70bc6124406d8ed700f2394202fc0651bd6011c025903b1c1200dc0d88e511da603cc76b85e301b6017c75b8059277e550c76d40658362394402f8eb705820192079c1b11ca2017c75b8ed3093e3b6c0a980db0096016430085ff049e124c0888e6b04ae00845cb80e71bd637340238035277602341b587b301e604d2088c24f009600e41b58105207638ec70480e3856a094a052c0390bfa17ec0a5836b1c32220202fced30bfe17f40a8825b00be14fc78f8edb093e3b3c0528e51034a38ec4528144814b096c29f8481009618042ff85fd0bf60294704903b0a9a46642338313066e21ec7358819049207fa052ced71da6178c06d804d04b614fc24080590bfe17f401b80a51b9a071c6f584d308ca3ffc43c86c30f720924ac88e6a814b044476b8ed30bc6073c05180a5158237aa052c4d3041d017e769805901d6038c0738e511bd637340528ed70922017c15740a582a2012c6dc85ff0bfa06f42b18e3b026a22940168ecf2e9a02949e6405f80d2039c6e680e31bd602340758e5101920544769804b0bc6017c7049259062606f4a188e3a80bf012c6dc85ff0bfa40ec2a691990e560cb42b58ecf08ce1f94a7d404b80be3a0c09b804a86331274077853e8097012c76b831906e7125476d4319869618042fe805f1d06089c2fd882d116a0a0e3248eda84a718042fd831903fd06b60338eda826712342a0844a80cf17f42fd824f092a192202fc3771d8e0dbc75b837500963b5c1a580590bfa17ec76d824f092a192446c88b5107e208c4298393082a104c1898e511d3646640a780eb04a6382401083191cd6240414e8dcd00be3b2c24b849d1d9e3b4c026897a80bf17fc2fd85470895012e025805f1d060dbc033405f826e012e02f8e09006e054c1a580590c0217f40d68e830096089c40a88070506394409981c71bd603343dc84810b22176c02c9698868b55cc6f54283869618042fe81ad1d06089c412804b00be382401b85ff034a38ec07b82830f6906b61b783771d6e3b1c1a28e51034a38ec0a985ff0bfa104c74d80eb04a6377c0f181ad1d9e3b4c4528dea86e3094c029436b8aca3b3c026805902961224a9c434586ee3b1c1b784151d6d0b0e06d80d91da6))))) (q (q (q (ReplayFast.packedGroup 6 0x441402d90010a9a153c05690fe80d701acab4905480d741242ed805b200207047bd818b1f623d0202fd04902b2017c2f39103012e43f403580bb0bb6016c800813b03aa20340248ee7220e124c487907d01e6233c7a6802d01d2048a035c05b200204ec02487430eb2441c1ab806b051d03a63958ee70ce9025e02f85e72206122c82480bb0bb6016c800813b03aa40f407b880c80bf056402d9001209204ec0248ee7012e440c06d805f0e061c2c2ac8591124e120424d90fd21fe441c3b2803b085a1314079907d04924adcb24405f9dce017c87085f30eb20cea02fc097220603a40ac805b2002412409d804901fa1644493849b21fa43fc883803b049e017a07ed049012e440c06d80e900b640042a68edf202e062c7a084cb01f9025e074815900b640048248ee709421644083854d0ab2041408195e501fe405c04b8ede81d305648248ee70bc2440c2508591020e156407481058be60cea074c1592092178488184a1020e03a417081038e56075c79640e982b212842c880e90ba65c6a07ec05b200204ec0ea8edf0f12405c0c58f4081ef016c80080491dce441c127890f21c241f4079c5f3276d037e05d904881a7152487e40bb81b6025c88140ada586246c89f942b1f6d025e06980cd1e82025c7bd409983223d0202dc1b100b501e6a90967480b7412405d805b00f2441495180a7015a06f40e4901721f2071c0a485711ef6105c85e825b028a03bc29f90fd220e126401d94d90fc202641ed909b04920dbc3dd907c80f3071c0de901702a6412405d8f7b00f243fc06f8fc9006e050407b80ad039243e420b90bd0016440c24295450fc21fac08b831324b20dbc8838099213501e60a9805b0bb601e475e405b80f2412405681bd202e071c7bd89b302823f2402d903a81c7426c15f90bc81bf01e477380fd039240ec87c834b14063c048cc861d21360c4c19b90fd20fa441c30783ba80f3158c3b580df1f92158c882856d21fe121c824854d017606f40e4901721f201e407b8417254642f40a296752705037e2b785691dce03f419d80ac817703340e38f7a815b07247b040a7892a441a052c4130001025e05380c726921a5c30690ff014a000404b917920fa091406f85c10a3e146c05690fc814f4d2413480a50002037c77384e1014e43f48839439049a183428f851b21fe02b688285db03b6412406c81490c99029ea1c85c0814b4d2413d809701be3b9c7518295054641f427082e5057e441c2e0860d213643f487f81e12b064dec9e1409fa09243840a380370f8a1fa43dc87f302a6400407a8a1f011b400482490e1028e0e24094406ba1c2093c8834057827a0124123803903e617ac0c28191202e3d0407d806700ae1f1484d8ba106e24562033c0d70196440caba8f7a80cb06cc0d390f9202e0d6432d88291359017e06d84852781017602e80f90b66364202ec5a70b56358a029c25700a5016633882990139012e25085f51b8100c612680d91635005e00b80651dae01740258e2500b2382407a805f1d96176c46687fd2a4204cc2438ece802f012c71280591c1203d40328ed700ba23343fa805f1d9617f400b84d1015a03ca00bc5ff0c02012c71280591c1203d401880490f6a017c7658017093a378c6e6808d0689019603285e7002d019600b806700ca2b1c6f54067802e01942738dea80cb17fc300804b1c4a016470480f5006201240328dcd011a027a032c01700be3b2ca6d8029093a115cabc869b1e1a36e42f380bb052e4e2a02cc05f1d96005c24e806502b201646e680e929b6115c010802d29f24bbcaf2405980b2017c7658edb091203ca02cc0670062012c712804900b201ac40a80a51d3603543e3883f1db6019c05340a580ca056402f8ecb002e12740258e250bfa002c07781e320ea095c071406b80ce17f42fd88d70505019e0328159002e08ec0f1814e80cb3b5c03380651b99019e02e805f1d96012c71295210322062c7678e511c76121c081806a80cb005c02f8ecb01460414735806504b20432032ceb71db60174018805900ca019c2ef88d7014a3942086c157276e03fca92819e820b017c7658017093a041412282471d363adc077825e820b04342ef8e51030a041471d410d80ba016476d849500ca3adca9d803100be3b2c00b849d009638940248059226a25e4064825f1d35041602e80310096389402486010bfe03ec047961680bb153400b805f1d96012c712854f15023b3a018c05f1d96005c01b8e09007239ac01a8dcd00ba03a42fe872f093a2acc22b80311f010176074849d02b22acc010401780b217f42fd8ed3002e3944082805d197a202c43e8ffd1db5041608681c10209043600b8e511bd63b4c02f8ecb00b232f4403887901e612140d641059da6012c7128e3b01f604146f580930299041600b8e510096389471d8ed301b6017c7658111011e37342f08edf29c615340868ed3002e394402c80db00be3b2c0828ed7093e012c7128049040208ec0a58f9b1d36057c16082bf054d04460258e2501f6012430085ff0f6a202400b8e511da6016465e401780be3b2c0828ed7093e005c7d2966125a650cc2cf85eb0fa5005e02f8ecb020a3b5c24f81110a9a005a088c04b1c4a017c76581851c123b4c07985ff0bfa2542082c1051ca23b4c09b8e090096389408880fb06a1044676981051ca2) (ReplayFast.packedGroup 6 0x4e3a280050ecd00460cd8335033d003600680df00d6005c882805b200200c42a790ff0a9a0034031806100223f2409c80d1220617bc54090032b1243f4361862307b25084883400d802e004c7f9805321fe003401a8f7b0026176c02d900100223f2407a803b00ae4124ad387e71ff6019202bc0130bb6003402990ff09325402029c017220a016c800854f006300c401dc017220a00442a28fc8801b00d47bd8017220a016c80080111f92134401d84e321fe153c006403b8026005c88280111f92016c800857b0afa4dfa01ac013002e00d487f803b036a4a8a01dc017220a016c800854f01ca139c2ed801700223f2402d900126fe3774b3a40358026176c00b84ef036a4a8c07284990a39004e00b9105006a43fc24380111f92004c02d900101ea117201ac0170022004c03c803180b64004008937f1f91004e00b910500b640040088fc901ea04e4024854d0a9e43fc01881190fda00d4a7b94dd0026440a01ac05b200200447e480f5027200c408c87f1113e005c88280690b0900c600b910500b640042a790ff0a9a00440569674802f016c80080111f9203d409c8ee5002e00842ed8031209202ec01a919103aa201c40487f30fd2239ca568a1f0a521c94179838b2816210418f8249220d00d60108031209202ec2ed805b200200447e48139006e0124a9b803b0bce440a018c1db004300d40088fc900b6400402980690042412402b91070062090c07140578042412401a80111f923dec02b90170386017a032c3051e81017e824803500223f2402d90011d16441c124907d14363ccc7a0405792724e1a010c021006a016c80080111f9203d409c81b51ef606ac80b939529b10086010910301b6015c824405380a6015c01a80212206016c80080111f9203d409c80490f96121495590fe80af008488180d100d5014e01091032092036c01a805b200200447e480f5009200ecb8f403580223f2401a849f01a500d6010910300b640040088fc901ea04e401a8dc10a9a04ac3fc805700a64c9a02bc05b200200447e48139006e01240288001220e03742498d9a80a7016c80080111f9204e401b804921c24a5c029800101ba092c89a803b8926441a01ac0212206016c80080111f9203d409c9049197a201c40487f30fd2239c50f854d21f60232010c0350022067401081b721f1008625080ed02ba008402d900100223f2409c803b00160154580823d0b72000484d907d099201947bd403b80b640040088fc921c21b3c94b8257014900d601a854d00b640040088fc901ea04e409587f90fc655a4250803b1e82391c0e08f7a807751042e387d2806b06ac250859121f6441c8709049017600447e4805b200201241278035013e43f42448082806b43840088fc900b64004024848f049e027a008c01101d2016c80080fb007600d402f90fc806b015c88180350022016c8008067220a53a4041ca8121fd019e2fa892680bf004401d805b200203ec02b9103006a017c02b9103002217bc0c88f41099a03b401a815500b64004024813f29d212342a090ff0932138c010806709d501ae0da8f7a8077015c8818035002200ec02fc04b220900ee02d9001027e017c7bd806b21fa12343fe889f00ae440c2a0803b093243fc2a785808077016c800813f00be3dec03590fd091a023c01d87f90022015c88180ed02aa01240108083047644d2047c057220617bc00840838022019c04c406b80ae440c008849d0bde55d202fc0112dd6032c04c405780be3dec06880f3202e024c02b80350022016c80085eb124e43f4041806b1e82541c9b4893e8107004402f8f7b0b26020ca8680988107004402b85eb00be3dec01a84d109a6176487f81b70105017e0da801080af01ac88284911e82035c26584f31fe603cc80b950f0fb6220c28584d100b640043ea87f701f600d4a7490ff258643f42a0801a806b00440c29017006a43f402b9105091a016c800813f0a9a004402f85db0a8215fc03588ad1e822e8404b405f80b6400480b80fb00ae00d487e854d0022017c87f80a703223d040479105091a016c80088cd24a21fd47f98ba10932019ca8340a780ae441401a854121f9017e80b803521fa015c882854100b6015c01a90fd085a400407d91050a9a00440c88f41099a2334439844680af16240088185202e00d487e803b0a9a016c80080491dce06447a084cd0bd619ac02f806721c2015ca87813d20fa1f543e480530496000201ac011006a17ac7738011006a127c0aa81070ab254bc01695e50e5619d201ac05b2002441409f854d002201ac7a08035014e176c2f79103092215fc4568ba1012e03a2053c03500d63d04882854d0022029c7f980e9093a016c800813f01f623343fa8ba12aea3dec715970c814f1534008805b200206ac80b80a71b9d03ce0c2801081d3061480b403580d63d0401a805b2002441409f854d002205540248185202e03ec07485db0afa3fcc076849d0042019c11d90150f7103a602d90010022061480b80fb220a04fc2a688cd0ffa227c0538582812f023c2f79519220501ae0c8801080bf123424191050abe43fa009ca8121f9004602d9001209204ec02f910500d6405c00985db01763b7c0ea854d0a9e202c87f88af0bf22a0400890fc8027412402f806b202e016c80091050276177c16f854121fa025c009876e812f)) (q (ReplayFast.packedGroup 6 0x345206bc5ad18f500762e5892d00761e4c2e6809f2e8a5b2400e80d707060c1c330866707ea36c43cd870b124204345cd8b8716de037cbc8894b1731043604f85cb00761e4c1839745003a173408a810c81af172c04f9745003a0b7c496803b0b9a035c5b7810d8272349a06bc92d013e035c59d8fcb170d035e04f83f502722fdcbba8d72803b027c2e5892d164e00ec2e68b51193232bc39b868505b22b3400e403b9302035c593809f19661ddc04f80d70b9a34ac49685cb173e35dc130810d00762fec17a97451b520b7c35386852742369418385fd0522129c32f403b925a0fac4e182ff0075043604f892d173e315493b974510b636a445f9741060d035e2e785cd01ae34642d68cca81af172c2e7809f01ae350c2d688da81af172c593892d0b9e173404f80d70386071cba28a8f0b5a0b9c0ab8b6b17aa340c53793e10219071e0e180d7125a173c2e69745013e2a3c0e3816d8e8605b20e3c1c7112622fc0eb810d191d075e68688f31b65071e2bb88a71b7e16b468441c381ae2c9c49685cf154a2a8400d8c95170625043bb8261000a35a40dc888f2b864e846b240d78b962c9c49685cf07d60e0c4e180410cce36c429387150076035c0e18aa5154235a464a8b832b8606e20e1c5fb125a1c842d681571f9a2daa06bcdaf01ae29145828cb916120fcc0dc40df95f2037c5ac84ff16cd06e613083c90eee1a9c27f82d92cfa1a1447788f7229a20ccb4687c1076a0ec414684a7095e12cc21282fd05f659344aa40798a521c8403c41ad83ce0bba0d2c7511d7d066e2d8834882df0b6434286a504c20bdc10d84c326ce4fcca0295b50122191421087d9084901a695a806882a70e1c009406982de260404f806900020b646d78cff07ea5e1408a91ff1a5a24948e68da108e65d5c06b406982de0b4c0cd80d70e8e260439380691b5e26140a9406982de09ec189898100d2340c2d6894083370e2415b416f930205bc34282d9256a31c465c85030d4a1b2c476913b2d72326c2e585a3194105be95a8cb482db1a640b6952124b905b631c9429235d0016496809f00821eac9568207000a4ebc24f8fee82cf0fe4ace914f118105662fe86a90d19055e12e8c7882a70fd492f414d920a000204fc5c52e7e05344d28153013e16fc12e4153934a0534b9f87ad0f0200a42d397392d7608a434e85bf029e1cdc2968153177232445a68c8d2b66231c41c8c0a82a7054c5f18d5b16fe270442c978482a70fd42619751148a0a1c59b414f9c22321a0a6c5bb029a258c654973f1b1e1eb4496971903b62e545fa81f90f4a5d146cb82d902cd05364b187ad2e320534ba2973f0b761eb4ab483c50b7e097449680f907ea054c2618d8b029e2fc20a9c3f51672278c5c2414f869a56d4677414dae7e2694ba285bb17763284652892d169e231cad98c732742303a0a5c2d90d4a248449288bf0f8259f4b1d89948293109421086c9025f1b2c0a3812f1341051610d94f109860f249b393f311da109421084b1102259f209ec737003904e6261825c826f0fd45f041198232414c2a28fa6826748743cc412984ea008a08ec2e3004504662a085491f55045e08b911f0a923f6a08bc5450a823f52088c6ad06190436353967c820f2b841e583d7169904160b7960282070e1c1e2841b04f103fe13c90390822105c85240fdac3a006a07bc6b50dc6001c8088f4681e71cac19484a281d31aec96a95eb08d608cc01140e385d6240cb8740df8a062dc206ec4bd0045035e06e8c5b01ae037a06ec0dd2e8a316206fcc4f01ba00a462c40dd81ba317406f898118b5037e06e8c5d0b8a035c62740dd81be03740718c13175e316c074956081bb30d406f8c5b0e3a0374485890725a2304cadc8a4481bf037c61040e38d4a038c62780d718b624b452280dd05b223b4b7e8c2081c7038c48e87bd175e4e8c4b18c5a81c72ebc4b18c5b01c60fc48a28a45229603a648580dd8d4a44ec06e8c490b961e5439b8c4081bb44ec07183f5182609cc1f895d701ba316a071c6a5239a46d462b87371882478423a8c2a81bf24b452284c32d76304a06ec5ab1841035e2d78c3481ab012401b8b4881a73f4418d9080819b1e4422b40cb8b5216ac00d40bb82b616e2057c74322cd02b62d985ab01f1029e09181a0814b055cb02409f82ca340a04dc47f2d4101ce34b82b2805300a403987af0bce1b9a039c0290b1a163c10a405988360032014c02900b20e641cd80730f5e076c2fc40598f5e1daa014c5c30f5e16fc2dd81db0bf2146428b876b0d6a5d14383823d013e00a412d82552f3e0b2c0e5890c80534af4052819d033600a402c809b07de4d2477c40598c0a02c425f4029833a066c02c86b5005200bca16957905ca5c14b7240a582e207040e186e1242a0fbc6c4409f847a5d14117803f257a11dca1c8beb005202d41f781710335026621b8f7e812f037406a8f4e807b1ce48da891f10960d8c49287c1124222fc01e86cb084a0f8c0338147051d024e2d4811c811f0fbc2de800c811b1114220933681071b6415c40818a6a10ea03cc7771ef901ae017820480d30f244c4406787ee1c42032c0cd2955018e1fc83bc80c30e8c7e240358e7200d202fc6d10cf50166334805880b71e0410b4057809e23d2029c081015d00ee3a38c02806b0fe47ce40318eb6152a00bc7051ea9) (q (ReplayFast.packedGroup 6 0x98a001c5cf000a1d743ab877d0536000c3d8817303b60672001c7610f4e1ebc2e58003097614d4aaf80748007000c3b085cb000e1b64369839b00aa1ebc3d3877d0eae1d7402b81690db605dc29b802300be13a425b859d00ea014407581a1016a103410582350135017e001800700ae1df40b486db0a6e09c401140578db21b4c3be84bd04ea13a2003c00700aa3a7c0db81b52425001e3b085cb0f4e1ebc03a400380aa001c00181791e12015a022cf531fba29e47ef4025849a5182001c6d30006166c02240079d2a01543be87570eba017c0038025010e0c040cb81b704aa2432043c77d1d2a0144180402580fa1df401286d30db20b9404e4025804a01f4784877d0c0a02d2003c07d00aa1ad40438027000e5c1c05a4007800e021c35a805f0efa028436c80c30b3613a2050d3050d6a015437a93c90592087412a8c610141030e74a807d04be0662003ce950f5e1e9c3b0800700a2029e2e58074800f021c02f86b500aa001c37a821d0142072c0f640a18f5e1e9c3ab875d0ec218840f8951502b601d2043c05f0d6a3a543be83110db614d406e802309d21b642e680c3241e0b2c01f942c80bf021c138805e810f015474f925902a23a54028877d0eae1d7408586790cd20ae415d81cc80bf1df418886db0a6a04a202ac7af00be015403e85cd0a39015602f86dd0eba015407280870b2a0d9c1b282c6810f017c02a80ed0f5e1e9c3b0807480bf1b743be87570eba021c24e8e95255a02840898679273e017c0534113810a127424c877d1d2a05cc36b86d109d2020408986db04ea05a2089c77d0a6e09bc09186d5034102863be821d014218c413585970dfd029e3be8085097612f40b486db0a6e167405340d19efe0344886410d872e04341f3930a81bb10e429b80dc821b043419e83952c96164417286970d6a27a2086c39707ce24c2083c0052cd9040e00292fa81ff001489196f881bf2d0c0028b470b662d0206bc005020d023e002808e813f08c4184400f800a0b7c0078c511e52066c08a8d16812b00143e9401d830a167a002c01d012a03e4002809e819b0bac16e80e2813f007404f892d171a16b45af4095800a24b404f8fb500d316841744005800a007404f80f9067e006a021c4a9095a156a002d7452d760014021801d00d235bc65285d3003a33bc00e8d1f022a26046cb4069800a5aec0348043012a16b400e809f11b631b42e88261079233cc3bf86a529e205bc41880df19d9025600296bb00d200742d68a2d145e31b466181b91f2e1dfa034c01d013e33ac64f8d83098626046c3404182964732002c005013e0cfa002c09f000a01042d08bcd18de0fac45d8cf900d2307c93b91ff124a476c07f406984c2027c1e4930703e63e5c5208cfd10620fd435291fa80831684021809f11b600145e6817101290016b5d85a1019a01a43928313013e14ac3ba8cf7008233d40028cf92e5a035a07fc98119f9035e4968905013e5abc2fe826105ea0f4c14588351f2e23f439a8cfc8083027c5198a350e4e0334034826105ea1c941e9804311b6182c34581f903ee044c94f8b21070e33e44648040819b01a4189809f0b4215840818cf919ea56d44c083f502c901a604f898a8087035c07f80430b42035c07f82e90087010c00e87a30f19010e4c08069003a5c645fa801d1b1e33cc4968b95013e0c4c0fc80431b2e140c16c800123e644c48454043803a24b45ca83d30626363c0218ca9069a2502034c92d003a182c08683a3019a0c4c09c8981172a001403441398f460bd41e38777125a00745ca82610f56365c0a78139189a4e846c9829101f103362a6810d07460334496801d0ef21eac3d18d97172a2fd41f5814f189a4c4c384811f086644da0a7d72d0f85033634c892d003a1de4b548bf50e82186c89b88eb03f6033209cc83501bd0436b5d801d1952089463640e389fe135c26a80e32aad03fe06b80ff021a00742d180f8821b153412e40ff8a9a16b412e40d78a9a24b400e809f05be035c4c080ff02ae04e40218041078a0c1c086814f171a36041a68c9e829f153404f82df1302169c18341398a9a053c2a6892d003a027c18385a7171a360c26181392cca327a0abc01d013e361c0b28d9e81ff260406b809f05be44dc07f854d013e2fec0a7c10d04b903fe04f82df000a1a64393854d125a007418396b1020610cc07f814f02ae5aec6594157803a027c2d381390dca327a0a7c09f2d7632ba09cc92d003a027c2d38c46821b007404f85a717d903fe1e380fe820724b40b640ff8e4a153404f801d1ada24b43bb82f51f8e2e7c6d282610bfa1cec40980ff1b51035e4c0809f01ae00746c3854d06160c1a07fc09f125a2e7c41b80dfae5a290206bc09f0a9a0c1c16f80d70b4e00744968b8d098607d464f40d7813e153418383eb00820b7c04f801d0b4e360a026c04d0092155a01dc27901fe040c20a841f2161007606b809f0b96236c01d801d164e24b4ba285ad029d035e01d854d04ba00ec00e8737021a47a4490889301ae13fc06f892d0b5a251cbc8845925aa04545be410d803a035c2a6803b04ba037c49697450b5a04545bf40df8076153412e801d2e8a037c59385ad1921037e01d80d70d5a2c9c39b801d0a9a47a4490889304ba501c479896c81af153401d825d164e24b4ba2801d0b9a035c2d68b6d0272) (ReplayFast.packedGroup 6 0xf2c08b812b003a16ec2e6851b159a079c000841d036e418200ec05b022e0f2c0958155072e1df41ea83d7078a401401c806f221e04fc01b811f066e0cec840874325de44446398495003a50b4017845501aa442430785b31919007688883372102047cadd909d02622a6c313801d0192442c826823d01b612648864037a21e04fc1cb877d0e563f4401b8a1f01ea1fa4045832b067216543a1911118e6459c24a909d0c4e18a488580c9123608f4884849901aa445c282910c81171cac1e2916b0e1a1d8a037c72b0eb24bbc33a911106723f448408a1f04921fb440e82030c1e454488440398092016c08b83cb02aa0f541eb83c50a5e14d4037833702fa420400f952f01aa4bbc01c904d22124444745813b0492183c0058cb5191a4434283808c80df14d438587150b2645ac7e88209143e03d403780150fce4064045816a82fb1c2c02d872b0ec505be262910c82ab1cac1e28a8701120554874841b209a005c2ca917f003a007cab541558b7617340db81e71e5904ae08381198b760ac208bc3cb01ae16cc06a4107879603541e5822480b70f2c1ea805b0b56035203cc5fb00f1040635691f881ff1ca438392ad0c224a1c24f87650c2a4b4c19c40f3928a24741e7934323ee451a074c65d01c5016e02d8bba81c3038406a80e9005208a2074c5ad0139038606a85b30b6200a416f40d582de006c2d78c6f02de006c2d485bb18d902e638e801a814f168400d40878ed2000c3b14083969e16a45a640738b6603e202ac1f101f216cc679404b85e658da018c10d0561007e00f81dd22c1007e0ed81b7275e015400f84dd0bae06b200fc01f004b173404a401f810601546e093af0096249c2ec819302fa06440c281ad0efa0554956801f0062009403987550da61b6416384e880e73d34337955e80631df411580730062023a00fc01f052608aa041c0551b82126c493819100964ebc0c28193036e1d8404192ad08d225cc1df846900e60034737805701ae16bc07f408385de3b540f38973018e5804ac04055924e06440258193036e01540da80870d860ac400680830001021e7a582b11cde0ba467c4083881e038202ac5cf0129011e1738cfd008b0de411a4025a55a20f200fc4a10cee00c4234401198f631f42d38c6680130f2c3c54003800600242dd81070ec2173c1f380a680131d843ae87570006041c2dd80870f4e00243be833502020cec297807480131d843ab8003020e16ec04387a70d860c4c3be81830392072c22885cb0b9a05cc00880750daa03cc19985370a6a165c308808308aa3cac7b3800905be046408b81d5100e202c3ee887d003e483c567862301d2192c045824d049202e47b5401f83aa203408b8f671f663bfc02a890f20de15147d740099ece3ecc79584511ba2325c00f824d008e1f2489a80250fc21fe431194d9017211fc022800901aa04ac7d0854f1f3d060e3ae87570006041c1cb877d0b9605cc008870f26920732008c173002100563be81830029046e013802b0781041e08386790ce219a40b9811a859f33dc48a8cfd198a1184316410780061d5c08382c78b2e06fa083c5bb0b9e0ac40da81b70efa041c90941a983360b1a083c6d3059d015e02b8b5107ae08a202bc3cb020d000e02b800302e61c548e9400380ae1df400186db077205cc0274005800a06a2185c0051cc50c26002897e860f00141aa42d5800a0b5202ec00500b90c1600297a283bf00140ef4301800a279217ec0052dcd0186002806085f7001479442eb800a2b22174c00515450b9e0028c5085c70014b4e42e1800a16f2166c00517790b2e0028ff8859300147e742c7800a5be2161c0052bf10afe00293ce857700149a342b9800a35f215bc00525010ad60028bb28567001476842b1800a1ec2157c0051b390a9e0028b1485470014597429b800a2b5a14cc00515a50a5e0028b2a852b00145274291800a2a72146c00518bd0a2e0028c14850f00146254283800a311213cc005156909de0028c8284e7001468d426f800a2f6a133c0051b4d098e0028d8484bb00145754259800a2b9a12ac0051939094e0028bc0849f0014653424b800a35c2123c0051b2109160028d6a848700146294241800a2fe211dc0051b4508d60028daa84670014616422f800a3192114c0051961089e0028d74843b001467d4217800a34a2107c0051a61082e0028cbe840f00146da4205800a34e2100c0051a1d07fe0028baa83f700144ba41f7800a25c20fac0051a4107c60028d9883db00146ca41e3800a0fba0f0c00517d1075e0028bf2838f001459e41c3800a30020d0c005199106660028d0a832f00146784179800a309a0bbc00517a505be0028c7682db00146834169800a292a0adc00516d1055e0028b9282a300145c4414f800a2dca09cc005173904a60028b54824700145d24115800a3632089c0051a01042e0028c3a81cb00146ae40dd800a359a06cc0051ac5030e0028d40816b00145f240a1800a2e0204ec0051925026e0028d1680fb001454c4057800a000c0b9877d0eae1d741f7829b00ae1b6c2dd85cd010e167c25d84bd02d201f474a851d1e1201447df4087800a16ec2e787b080bf00146378cfb179a27dc67e4057800a000c1f7877d0b9e16ec2cb86050f61015606c8117049a3e8a027c04f04ee099c1e184bb097a0c3c0114007800a)))) (q (q (ReplayFast.packedGroup 6 0x1fe03f824482930a5c1518307040a0984342877709625a3443288ef029104be07185db00ce0fc42dd812f028b1a941308685028904be352826102065014202828681c7019c07140fd8d4a4d742128421025e45a2071c0a1011a16ec0ab408d8b4e056a033c40b07e2019c04686a50066101406f80e3041200e62dd803881c70fc42058067011a1a94019840501be507449287c1123a1ef448f9207124222fc449873907461a0448380d7129e0b7c42a806305ba1bb432e82bf0b9617345ba8b6d0aa6038a046c2d90119019e2058067011a102c033801d07e203f400082c1080a15c410196bd0b5e16a417c8c550b760152101c68911de21943408aa1187a10942109639071e0e341c3871b1abe23446b286a30d920a3c36540fd825616ec02a85ab01f9019e35283f10066080c35280330d020e8c39c941d05f245a4490891f124a22fc42587c10d960d8c10480d7129e019c2128421071e0a3a104d41d123a1ef44834203880a037a0f6c6630061079e1fa80f283cb0984345968282771a0c39c83f7236e247c4258921117e1a9420e813b0d9645a4249850700ce54da0eec179071205da0eac1d707120a1a027d6e1009d017e02f804e801f003c027406f80de013a07fc0ff009d0436086804e839f113402740f781ee013a014c029009d070636182d4837b084402741b38d860c120d6c32f009d050e361814283571bfc02741a78d860b8a0d1c215009d02fe05f804e83331b0cae941958c22013a0c9c6c32fad0626237804e807f00fc0274187ad4e013a0c2d439009d060e982804e82fb4f8c0274175adca013a0b7c605009d05ae931804e82bb49840274155a55a013a0a0c733009d04fe383804e826b4854027412b8d860ac208ec7af009d046635a804e822f1acc02740ef8d2e013a076c693009d03ae361912e81c30b9402740dd8a2a013a05ec6e7009d029620185cf21820252038c3c700e102161fc80ec80ff591c185406b80fe01aa040c4bb010101c61fb8f58809f013c0658070809f038402780dd014a038405e8085192216ec2e780851ad20ac4006816702e9037607580e1010a01c469f8c9117c627dc06e40ed9092212c8a6891f117902f605e80eb8b96038205ec0bd01c3021407c40bd810a30e405e808501bb173c6b440bd8f2602f42dd82b101932894b3d808e817b1e4c08c80851a7e01c400e800d04da32444fb83e717c502ee2048964810b01c42d78084814b00740384085810a16ecb8e8070810b01c42d98cf880e3066403882670b5a0372038c1990b7607b42d380dc80cb02d40eb80518b4e05da015c63d055d009e11483f5046900660d5904d083643a400c802703160cdc7a295c5038202f2013cfd1018a06ac826841b21d2096c1e281a301ce009c038853f221e348c802854500ca07047bf4027803206ac8268313004e06f480240278282287c99387e9101232f488684a10932443c2a7910a803300640b880ba8033413420d90e9003202940284019818a413420d90e900323a543a3825b010a4f14118838480330f14a1281df05c209ac0158027005e0314826841b21d2096c77b80c90032057c1d093c50e8e16fc3af82a8803317e4077825f0b86068c00c861681930f14a1282cd1a460314826841b21d2096c77b815f278a18ac87d40bb85c209ec0c381a7017a3d12028c17105c23f4406283c501c2032418b8257053e086487480eb00a202ec3a3861a81d70f14062817105c20384064829d034503860b881df003a075c00285a70169031600080c51e8a0a141e28e8b209a3d140da80bd817a3dfa062c0c5078a3a2c826800b221e00040c881871fa2406499c87e70fba06d4b4d8f7e818b088c874405f809e00a404a404f82e20ffc02740458a0613fc0d0400f8dbe1274baf400b83b6003c07690950ec2003c25080ed02ba2c04005979f01c10086062811c801f003c2e58308801f011448a8117001e007c3b081b702ba4ebc6e0801b093e03ac06a805f004200141cb801d00c25a3c7e8405f81aa06540c4812b19f233f410e805f18fe0f9c5b0412b81aa006c09583f505cd04ae8868fd120323d142d081e481d74be4ae783a0808b045c0228761036e05749d78dc1093e04fc01080eb25f247541d040eb8612077c00e8397056605bc884400f8ebe045c00f8761036e0e1c0ae81cf0d861b9c234866f05a603ac038825b1bbe127c01f96a70256198434b8135061217346d88715292e087c8c08155008a05ac0d485ad001d05ae16f85b30452089c10b823b07ea2b7a022c2e70089055606a808f22d60f14214886710ca218c46a914d22760b3cbaa82e6827f06547374135ab9e4be492c412b8ec2228a08bc7610eb206dc3d0410788da11d42c840f58206093a070c90d03665b82002c005078e0352069c01d00190326069800c802b09c413a8014811b2e0c2d98b6a8117245c492914680df0bb491a401d803a0f14af8405b83d62f32029c5a701a900b63a180530ec5007600e83cb005900e606580f8805b02b406a401d822e041c02d83c5003a103c2dd802d0562000401bc5cd03cd00b63be803700062a1c016403785ca000200ec01d07960382016c0890c09007608b810700b60f2c00e81190efa1cac1e28155073e0e5c2e5870f026a40ec3a1802d068e16ec2e68c7322ce11fc28d8acd21464494313912c803b) (q (ReplayFast.packedGroup 6 0x2a63958189028208f405740a7802a05e405380d50792059a053c00502020874b2b809f814e065a002c177000a056c04f807b802a0f4c0b38178800b00540bc81dd00325ccc06a8005006a087c08c80e101e1006608087930032034c03d809fabe2035200cc01502f2476c49287c1123a453448f884b124222fc44981010f2604ac352821d07ee1ce40b483c5013e05dc00c82f321c653bc192815b043e0b4c16e83e101aa09a4b6f935d1362284c07481a0813f0f9c1ee815b24ee035200ac1010f26027c09580152b9e101406a8005011e0fd4069827b04d2043c26880c714323dfc15080a91e89043ea9980452219027e04f95cf01a9027e04f8915002a05dc363801a813f027c39a816b02d9027eae780d507ea00540bb811902d610142e9816d03420bf409b8921123a056c449914d039e03849818a1309e602dc32e8360802b040417f872b043a0a543a38397021e056c08d877d0cc659ec37c891501aa006c29385350a6e1cdc1fa83c902f61e6441b88bf123e24744929207229a1f040c091d7025a116409280e3282a0e040b68461034212dc08b809f002a0b1451281ab0501046e0808094821f040404a83e70f26198c0f69633021a003403d80d48203043c0bc85bf122a16ec0cb811b01aa1cdc2ed829502d2049c0bb800505ea0fd42e181a1096204044908925005222fc3e093a101fa2c340b64127821e05e420285bf122a16ec0cb852d26a208dc0b686a91f7211842e181a08237043cae78178821f170c2dd819703b60d2c1fb873903421ab4b6d85bf122a14b449287c1123e212c49088d502f20fdc39c829502d206842588b8b00520584087811b02ee07748719315024e4b540b6822126be23fc586828f084d046e48e914d02f2046c0ad927701aa0f7400492ec8237006c48f81792b6e035403c92ef0225043e0bc8739122a14b41fb81a11716058448e84b1123e481c490889308b24b0c2ab84db024a02dc0e6810f02ee002400d973325c2035403c8112821f4b0c0bc87390ee656cc56a815b1daa044a03dc3a3003a0f24002815b00f64bbc0bc91db123a247c39c82f90036044c2fd872100f2575448a85cb032d01ee1d18005003a0f14983821302260e8c002872b07ea1e4c00e807b23b646dc0bc8737072e070448a407b80360e8c002801d0f26247c03d81970b9616ec48a812b00f228940bc407b80361c842fd83a3000a1e4c3b9801d078a164c295809500f605e417c873911f901ee100930703e6084c161811300f618f49d0816c80f7164c57f88c5227616fcb5c807a81f75ccc04e405180a202d2078cfa902e902be3b480af15f500be017811a808b01140d340e3807e1d0c22c88a1010d034e095800c819f006c061809b1fb226e2056c537023e043a041c09b0aee09ca03fc45b09b100ae015823a80f7245405685a7049501de07096d8807b00f41e481a880cf16c41bc405981ca02744e080b4807b03542d682fa807309ec04795cf003309ec16c800101d649640478171002e474a009c08f001217140ed85bb007200440098061221a413400c83c51d1601640c990e88033023c004801100c2176c03f80190142054406f82f92eee179c2a1910e807300e438e803d003a033ca00890b22765ae48ed8c0c807b007401e85a9034900f638e85a900aa1a94b52803301bd004e2dd808f0012076c27985f90aea17142ed801100c24134009803d03fe015416c85c3029100f606d80610d4a00640fb81fb02a2037c0ab873710ae0be442e8a3b090a22a443188ed05ae0b6c07e40198d4a018416c96c3028a0a1a009c08f001201841e28ef7209a1cac7458059003243a41ce87590e1e06640e64011841604a414586a523b2248445f967d0b8616ec008400980f6019c20583f10e560ffc2028009025600f4041872b003a034c04b871d18162d3403b8012812f00743324083803a2d5c64a800d0e3a054c8ef403d87fe102c004840500f6019c1f8803d192a16bc659403d8d021a9400e80830dde1c744fa8c0b169a0b6401e40098b760022041c6a50d024b24abf873718190026205806707fe176c03d8009012e0fc4041801d0d4a038c332871d13f100262dd800881c70074045879b10760a240a5401181aa13e4008400980ce102c03d83ff01aa0ffc2ed840507e200240e5857080130dfc2d58009169e28040a58716819f16a465440978366325203dc06707fe01ec003c007045101ee1ff8067081601ec09483f1080a0a2ca0e8921117e0b6404b405380a6093a04bc3ff0b8609dc8f380d480f70ffc105406788160fc403380e30256101404b8001057a0b042b880cf00f608d4281820080f703c401286a500f60b2a078c1390a06056a067c0f10d4a033c06f941d124222fc16486ca81e307fc14b8235045e06e43429277040a216c45f86cb0d463edc10340cf8d4a1a1436594f111d9025e20580e30256019c104859302e61734a9980f1203a033c9a481c5012e3d3c80680fb2159033e20580e30256019c10481730b9a54cc078901d0b2608540d78f8d201a033c6ed40f18d8a03c410d8f34842b038c205806702560fc410481730b9a54cc1838593039208443628f3501e247143cd4211a0c23e34806901d1b960d0a104c2d904070284097c08d02ad038e07182d901c6019c205812f080a08bc93b885b117e0804ba082050b6e) (ReplayFast.packedGroup 6 0x22c022805b2d7e001400a85a70025005602d801107ce0b4c00296bf0e56022c7cb8045088a283498f86c503e60aac05180b3002a076c534812b005600b400b40158012016c00883e7003a0accb5f82c3000a1cac0458f97002a04ac0158f2d005b00b411e40158b76170c00a84cf05a22212009c2af0b760452008cf97008a016c009812b0b7604bc7cb8013008a06cc0458011009a573c020404d8d0a0b6435283f529e20bdc1e482610986218c476936308421094b3e8091028e036ca9e40419f2e0114009805b00b204aa008cf97002604ac2df80450366016c01c8921123e24744928837117e481c8a687c10b8601042948737009a04b40088921117e1a94b3e800900d213e4002404184f20a0c09695b304aa00240f040398d4a476c8de82828027022c02d809700720e8c020808d23b6004c121408d87ea0e8c045805b011a096412e813900ae052a046c3a3002716fc009404187ea0e8c352804500b64e8402085bf011a0ae48da85bb07ea022c02d82990536055c081814a8083022c02d825904ba04e402b8041047502361fa86a50b7e0ae48da8921123a249441b88d5117e45343e080a52e9e04b404640a5924a1f0448e914d124222fc41b82a7025a048a01cc05b0116011401c809f845201662dd805280730024ae783ff2362016417880390e4a04e406f85bb23b61ce41fb8ef302ad025e02d801c812716840ab408b808a01ce2d6800480df195432e82f5078e0fd449d83b080d309bc11995b3029d0176120978f0485016612997330072071a022c04500b602d403e805d013601bc061805905be01a404e801d05ea0f1c27f86a70e6e4abc1d983f512422474492935d112622fc8a687c1027a284c19282dd01d101a602d804500ba0164052973300d1016605a809b00de030c2dd80f909620aec2ed86a7052201f42e282450e6e46f4490891f123a249445f914d0f8201cc04e8059078e0bd4bc283f501fa02845868f8301b101be037809d014a0914039d7332b9e0284ad9810a80df01bc2ea824480df0bd41e386a700fa0fd42df82df23c205ec1d9891d124a224c45f914d0f82284c19286510cba033202ec5c300b901a6095804500b600e4050405d85be173403480f8808b016c022809b00ba173407c405d80b6011404d80690b860b7a022c05b00120274148807d008a028406b805d01f216ec16f81b907ea007202ec009013a098434282d9052201f425893f3048a171416f81b9031a0fcc06c80ab0215011602d8073008a3e5c085824523b6248444988bf07ce00144a391e71372116416996bf25aa017431e8300808b016c004809d00e6042c1f984d10b760114a998f97025601bc087407387ce134402d8009013a01cc07c85bb0cc60114a9980051f2e0074061868301a607b41fa813d021e033c0db841d22e101ce353805b001202742c984b100e6022c12283f523c224841cb82ff001202743bb965501ca5a8c1d585212c36030a045c3e70ef610242b980bb072e4c1c9ec81092bba1afc0d88673007501ce7cb805b07ce0e5c9838009013a0914069811103b604140b08405033e3a8c01d405b8196016c0398004801356e4004407f8e1a1c540df859e80f7019c002406f82e6164c0e581c9036e084202dc0050b76019a004c00925f100ce2d38004803b3e5c002801d0b5a091200ec0051f2e08d42dd81f10b4e091200dc21703ea168404d4015894e12ac0fa4005802a006c10e80050402173c04f401b802a00142e2820080330f9c0374015800a005400d80190b5e33f200cc015000a16ecb6e40158b9e17140f5809319d5001600a805f002a573c0028019003600742dd83f70115007600c83f1002a451400e801500321e4c095817107e245148e992f901d6496400b40198032006a00ec7930256053200cc0050e3a025a00ac07b002a16ec06a80050f260064661877f003a0c5407991e116be2f2c48e87bd0f2e006c676890702f900662e1801581aa0fd400a8019122a00cc33180948067001406a80f300b50066002801500361cdc3cc89211cfa03540798019006601fc2d78bcc80ff006c2a6800505fe0e5c08683e72caa16bc1ca930719ea33140f995bd1642041cb254033800a006c06a87370f32247434485af16c1006600280d52e4224743de835b000a03543568015006603cc2a681eb179a04345b04015802a0354002801914da01fc5e681eb000901fe00a80d5000a0064536807b0b762f2a03dc0930009006600a80d5175a079c0024015800a1e4c00c807b00fe307c00e85a501a6003460e877d00062a1c00a80df011302240b7401581aa0fd4002801d002901fe06a8005003a0fd403f801b0e3a1992045c5a9183901fe0028019003a0474006407b81aa01ec002401981aa00141f3801901be01ee05c853c803303541e2800507ea0056344808b123a47fc1d74005802a05e400283c5014e035400c83e702ce056a00cc101043a00540bc8005078a029c06a885d240a28ec43183f705f21ce432c884b00320a540b4817703ba078c038807b21c60c94210826901c2074c10f823f105e050402796df02da02dc0d086a909f601fa053c01900bd001600280a702b656e400c80a702b6001400a817907ee1ce406a817d02261e6448f806f122a01e400d406f84d203bc07082ad041a4b5c037827f015208e40ba81cb009d))) (q (ReplayFast.packedGroup 6 0x21049bf8008800f01ec00340118b96000a005c1df078e075a001c095000a019c01380c30022595c00080110e5600b439b80270016000c3be8593005e00c438480a10a4e00ac148809d00fa0fd4714891f123a481c8a680e30de60ed40218028805f00b4013800b00060054714891d229a00043be809d021649dc05083e7150e0222008c0010022077c0168013004e00bc04e83f502f605ac2e6889301b223cc04d402f800200440ef802d0026009c00a8e291242247c48e88931096453404e80b5021649dc152978f0142195c10f85cd002e3fa404d402b8002055429a952f27b5009e039801280170004005819b002500760138246801f007400985a1016a026c08580e523c21ab41c482f31fd61c8c48f937f10860c8c02581f9078e03ec050400d849e168404e400b812a000402f800b0056023a005c0010b9a172c009801d035a0ae400583f105fa24748a68033261204640158005001a00bc076800f02a900be253802f0039003600e814f001a09da019ca25000217342e59161003a004c0d682b900160fc417e891d229a06dc0e481cb02e6164c01580052e36084417584f7029e003674b82328017000400e85cd0b9606b415c81730026164c512801505fa406449187bf006615d4005916108fa43a4006803708360014b8d901f05d613dc0a78233141e083a01bc5e5209a13cc0da81b101a23dfc04c8e87200900ce5128015006e00ac0194037802607646914033800217342e58013144a005400e910f010606b4395800509ee129c886851d093a061c017c5ad005100ae00081848053027406c80a103ca0392013c5a101b1008e33b827503d201b4198400d803e003404a401f800200a2006c5bb000200ac2e583e702e6003401381910305003608f812107ce007c4938591001a067c24d830301620204011402b80560f9c017872b000200cc0138173036202b404381310e1636c2019c3e726260062015c3e702e6172c03f800d22fd0056159802b002900c67cb803080573e5c03040279f2e01d200acf970415004e7cb800100be0054009817f003200ac1218057027208d411480270b961ce4130959d04c6216c8ff89252db6085c0ae823b02b20012009c07b1f2e000402f82350452089c00982432412000402f8229002a0b7c48f891d00f24534157927702fa04e200bc11900ed004e7cb82270002017c0138235002a10140b593510476087c56f8013042d00567cb82df0002017c00b807b046a08a40138241044e1cdc7d68849123a00cc0b5801480673e5c11a800100ba087c0a08014805b3e5c02340178002017c16f801702d6174c2e5802d006e00cc51f40378b522fb2019c2df0002017c00b816b0ba6172c016871d059a274c17a83f52b42251439a891d23c23492016cf97046a08a401382410476085c13182f50e4a17f439a96792db5005e000805f059a005c01582290486090415a85cb1f2e0b7c39287390002017c01382292d02098a015c3790009005e7cb800100be0b3411a8cb318aa2fec69b83f3002e06540f993551082210c8af89111116284a00bcf971b3e05942e58054802b473411d40138b9a170c04a400d8ec2002e0008017017a3e5c12d8015027e1d7c3ac801302be002c0028e6f01ce07f413e8ddf007e00ac11690bb2bee00340c2803d00ad00ae00282d3070e06744d38fbf078a0254064870f039a0fc40338047057204ca00bc00102be005a009c00102be004c00bc4a100521642009c013002b1d64000815f093e164407f96608027000405e825b0ebe1d640af80051cde039c83f80b11d46063c0c5827d1bbe00440068095010207bc0ef40118002017a004c31d0dde0c9a000c09700225ccc00a808b00b6000401682408003005c008808b008a016c04f80130066022c02d80091f2e04ac0008011006e098a009c3f50b7600cc12580050e6e46dc4908e7d123e0f9c9778013263e01e40f99307050d005e022805b0b96014c0458142802b00440458f97008a016c18980152c86005c2dd81df0452009c4f185cb044d005e00880152c86022c022805b002e093c13186c70b7e092a00bc0330089005600a80110116011402d973304860a2c36385bf050500563528009011601148ed83f707120bcca77891f124a3fac42187c1009223ec213813b0009002604b8f97002e16ec15b801500225ccc004804500b600ac145824f04a6476c179852b0e4a247c39e884b18e65e3c10f8c808057002402d802b002e00b62dd80648057016c00a80170b7601140158071005900ae02283c70d8e016c00a8009056a005c2dd82dd0116107c015802d80660a1a015c6a502c6018a00bc01500225ccc00482dd01163e5c022805b046a08a41218241059a1a9415a838900e2018c3638162802b0044b99826905a6022c7cb805b080a286400a812b004e043a00ac05b003a16ec008826905a610149e38a192e660024022805b002e0054363824f04ee3f4c639401583ae09bc7e981c28013016c004801d002a247c8ed802b05664734146803908ea4784119402b80b63e5c00882d300120f9c0458405005604ac01380c501a500ae02d801d002a247c35291bd002d005600a801107ce0024169808b1f2e016c015812b004e034c20280c480570044169801503b60f9c20283970075005e2dd804500b616fc019824a802b21dc00883e705a6) (q (ReplayFast.packedGroup 4 0x23248bf8341150e00042c4858b0e8a068c011800d001609fa006c0010b1616240d181bd00d60944b308021009d002e00080dd018203da002c001000600242e58005002a002c0ae802d040600342d384ab013a450c06c400d849e0a1c12380f5141d002e00080070032000a004c0030b960024001817f000d0026000802d000e000c0098015001a006c8f0891d229a0024085927700320282004c001002600540168007001a006c8f0891d229a000c2d0828724ee00640494007805a001c1fa807b0026002c00485a101690026005801100f6009400480070002004c01685a100de026c0b58405003a1cd409b80a1039e04d4279879c80170004016801100f60094004800700061d1400981d703ea478448e816b080a453400e80f927ce1cd40498dbb039e02fc09a85272e3613940dd40098002001c008807b000600b4009800902ba002c00785a10215003e007838900a1003e009802d118224748a6891f10961ce415a835f043e014400085a127ce003c050400b8002075c005828703aa091c01a8137043e055c007c0c7002d0026003801100f6000c2a6802d002600240eb800b050e07540fa89590e72021498a86ad03a226c49b8826528090026000802d00f6001c001854d0026003c2d08195016a042c0f983c70e7228ec1c48085262a) (ReplayFast.packedGroup 0 0xf800100be000c2e580130642001c3958003001200141cb82ff12be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38093 : (runProg 6 (evenMask 217) (s38093,get4 s38093 0) p38093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h87 h96 h102 h106 h111 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38093 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,(R Z7256 u64 64),(R u1 Z4 1)⟩,⟨Z889,Z4389,Z889,Z889⟩,⟨(R u87 Z1594 87),Z5410,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6114,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3649,(R Z7538 u64 64),(R u68 Z170 68)⟩,⟨Z1087,(R Z4562 u106 106),Z1087,Z1087⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨(R u53 Z2755 53),Z6406,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3841,Z7754,(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z4686,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2040,(R Z5696 u102 102),Z2040,Z2040⟩,⟨(R u121 Z2932 121),(R Z6626 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4256,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1391,(R Z5155 u106 106),Z1391,Z1391⟩,⟨(R Z2266 u60 60),Z5817,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3158,Z7009,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,Z7405,(R u65 Z26 65)⟩,⟨Z926,Z4420,Z926,Z926⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5448 u102 102),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2611,Z6186,Z2611,Z2611⟩⟩,⟨⟨Z225,Z3710,(R Z7617 u64 64),Z225⟩,⟨Z1116,(R Z4585 u106 106),Z1116,Z1116⟩,⟨(R u68 Z1862 68),Z5560,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,Z6462,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z478 78),Z3884,(R (R Z7817 u64 64) u116 116),(R u78 Z478 78)⟩,⟨Z1311,Z4713,Z1311,Z1311⟩,⟨(R Z2080 u102 102),Z5730,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2954 57),Z6716,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4290,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1441 u96 96),Z5181,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2349 46),Z5843,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3259,Z7063,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3563,Z7444,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z4494 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1723,Z5475,Z1723,Z1723⟩,⟨Z2672,Z6262,Z2672,Z2672⟩⟩,⟨⟨(R u87 Z317 87),Z3762,(R Z7658 u116 116),(R u87 Z317 87)⟩,⟨(R u87 Z1163 87),Z4625,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1925,(R (R Z5653 u102 102) u106 106),Z1925,Z1925⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6510,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4134,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,(R Z5090 u102 102),Z1336,Z1336⟩,⟨(R u46 Z2147 46),(R Z5759 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6847 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4321 u102 102),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1498,Z5338,Z1498,Z1498⟩,⟨(R u111 Z2435 111),Z5966,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3339,Z7122,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3613,(R Z7478 u64 64),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),Z4529,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1782,Z5502,Z1782,Z1782⟩,⟨(R u117 Z2737 117),(R Z6346 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3800,(R Z7696 u64 64),(R u68 Z365 68)⟩,⟨(R u87 Z1209 87),Z4652,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2007,(R Z5674 u102 102),Z2007,Z2007⟩,⟨(R Z2907 u116 116),(R Z6565 u64 64),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z599,Z4164,Z599,Z599⟩,⟨Z1364,(R Z5131 u102 102),Z1364,Z1364⟩,⟨(R u111 Z2221 111),(R Z5779 u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u124 Z3097 124),Z6936,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4354,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1534 78),(R Z5376 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u46 Z2469 46),Z6042,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3385,Z7182,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,Z7272,(R u1 Z12 1)⟩,⟨Z895,Z4397,Z895,Z895⟩,⟨(R u79 Z1598 79),(R Z5419 u102 102),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6129,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3675,(R Z7551 u64 64),(R u68 Z174 68)⟩,⟨Z1097,(R Z4567 u106 106),Z1097,Z1097⟩,⟨(R u4 Z1828 4),(R Z5543 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),Z6414,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R Z7775 u64 64),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z4691,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2050,(R Z5701 u102 102),Z2050,Z2050⟩,⟨(R u121 Z2936 121),(R Z6646 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4265 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1395 32),Z5163,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2276 124),Z5823,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3205 u110 110),(R Z7021 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,Z7424,(R u65 Z30 65)⟩,⟨(R Z942 u23 23),(R (R Z4475 u102 102) u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5453 u102 102),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2634,Z6202,Z2634,Z2634⟩⟩,⟨⟨Z251,Z3722,Z7637,Z251⟩,⟨Z1122,Z4596,Z1122,Z1122⟩,⟨(R u53 Z1877 53),Z5565,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2817 53),Z6471,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3910,(R Z7835 u116 116),(R Z514 u15 15)⟩,⟨Z1315,Z4720,Z1315,Z1315⟩,⟨(R u57 Z2086 57),Z5736,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6734,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 Z734 79),Z4294,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1452,Z5189,Z1452,Z1452⟩,⟨(R u46 Z2354 46),Z5849,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u124 Z3296 124),Z7076,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3574,(R Z7452 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R Z4500 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1735,Z5482,Z1735,Z1735⟩,⟨(R Z2690 u60 60),Z6294,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z334,Z3778,(R Z7665 u116 116),Z334⟩,⟨(R u87 Z1177 87),Z4630,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1937,(R Z5661 u102 102),Z1937,Z1937⟩,⟨(R Z2881 u64 64),Z6534,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4144 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,Z5101,Z1340,Z1340⟩,⟨(R u46 Z2154 46),(R Z5763 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3036 121),(R Z6861 u116 116),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4328,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1502 32),(R Z5354 u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2439 111),Z5982,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3353,(R Z7136 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3619,Z7502,(R u4 Z157 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4538,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1790,(R (R Z5522 u102 102) u106 106),Z1790,Z1790⟩,⟨(R u117 Z2741 117),Z6358,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3806,(R Z7704 u64 64),(R u68 Z373 68)⟩,⟨(R u87 Z1218 87),Z4666,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2013,(R Z5679 u102 102),Z2013,Z2013⟩,⟨(R Z2911 u116 116),Z6570,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4170,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1372,(R Z5136 u102 102),Z1372,Z1372⟩,⟨(R u111 Z2228 111),(R Z5785 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z6945 u64 64),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4366,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1544,Z5388,Z1544,Z1544⟩,⟨(R u111 Z2486 111),Z6058,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3413,Z7196,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3475,Z7302,(R u1 Z16 1)⟩,⟨Z905,Z4404,Z905,Z905⟩,⟨(R u32 Z1609 32),Z5424,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2581,Z6146,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z182 1),Z3683,(R Z7576 u116 116),(R u1 Z182 1)⟩,⟨Z1102,(R Z4572 u106 106),Z1102,Z1102⟩,⟨(R u4 Z1836 4),(R Z5547 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),Z6430,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z3876,(R (R Z7796 u64 64) u116 116),Z440⟩,⟨Z1282,Z4701,Z1282,Z1282⟩,⟨Z2064,(R Z5709 u106 106),Z2064,Z2064⟩,⟨(R u121 Z2942 121),(R Z6666 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4272,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1406 32),Z5168,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2290 u106 106),Z5830,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3209 u110 110),(R Z7030 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,Z7429,(R u65 Z34 65)⟩,⟨(R u87 Z954 87),(R Z4484 u102 102),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u65 Z1692 65),(R Z5465 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R Z6226 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z262 78),Z3729,Z7643,(R u78 Z262 78)⟩,⟨Z1126,Z4613,Z1126,Z1126⟩,⟨(R u53 Z1885 53),Z5570,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2834 117),(R Z6490 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3954,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1322,Z4732,Z1322,Z1322⟩,⟨(R u121 Z2123 121),Z5745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),Z6787,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4305,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1469,Z5322,Z1469,Z1469⟩,⟨(R u46 Z2362 46),Z5862,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3314 u96 96),Z7084,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,Z7462,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R Z4508 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1761 u102 102),Z5490,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2725 53),Z6309,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3784,(R Z7672 u64 64),(R u4 Z341 4)⟩,⟨(R u87 Z1181 87),Z4636,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1977,(R (R Z5665 u102 102) u106 106),Z1977,Z1977⟩,⟨Z2893,Z6544,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z580 68),(R Z4150 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1347,Z5108,Z1347,Z1347⟩,⟨(R Z2210 u47 47),(R Z5768 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3040 121),(R Z6900 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4334,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1509,(R Z5359 u102 102),Z1509,Z1509⟩,⟨(R u111 Z2444 111),Z6002,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3372,(R Z7144 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,(R Z7510 u116 116),(R u68 Z162 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4548,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1802,(R Z5526 u102 102),Z1802,Z1802⟩,⟨(R u117 Z2745 117),Z6370,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z384,Z3828,Z7718,Z384⟩,⟨Z1235,Z4672,Z1235,Z1235⟩,⟨Z2026,(R Z5685 u102 102),Z2026,Z2026⟩,⟨(R u57 Z2920 57),(R Z6594 u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4181,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1377,Z5144,Z1377,Z1377⟩,⟨Z2235,Z5794,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6972,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,(R Z4376 u102 102),Z859,Z859⟩,⟨Z1553,Z5393,Z1553,Z1553⟩,⟨(R u111 Z2490 111),Z6074,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3420,Z7227,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7369 u64 64),(R u65 Z22 65)⟩,⟨Z914,Z4413,Z914,Z914⟩,⟨(R u32 Z1617 32),(R (R Z5444 u102 102) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2585,Z6170,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3690,Z7588,(R u65 Z206 65)⟩,⟨Z1110,(R Z4581 u106 106),Z1110,Z1110⟩,⟨(R u68 Z1851 68),Z5552,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),Z6450,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3880,Z7803,(R Z462 u14 14)⟩,⟨Z1302,Z4705,Z1302,Z1302⟩,⟨Z2076,(R Z5716 u106 106),Z2076,Z2076⟩,⟨Z2946,(R Z6672 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z699 78),Z4280,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u124 Z1429 124),Z5173,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u111 Z2334 111),Z5837,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7047,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3533,Z7435,(R u4 (R u1 Z38 1) 4)⟩,⟨Z967,(R Z4489 u102 102),Z967,Z967⟩,⟨(R u65 Z1703 65),(R Z5469 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),Z6250,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3738,Z7647,(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1157 87),Z4618,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1913 117),Z5576,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),Z6494,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4128,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,Z5080,Z1329,Z1329⟩,⟨(R Z2131 u106 106),Z5752,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3012 57),Z6821,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4311,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1474,(R Z5330 u106 106),Z1474,Z1474⟩,⟨(R u111 Z2430 111),Z5914,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3323,Z7109,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3593,Z7469,(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R Z4512 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨(R u53 Z2732 53),Z6322,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3794,(R Z7681 u64 64),(R u4 Z351 4)⟩,⟨(R u32 Z1197 32),Z4644,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2002 u47 47),(R (R Z5670 u102 102) u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2900,Z6550,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z587 68),Z4157,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1358,(R Z5127 u102 102),Z1358,Z1358⟩,⟨(R u111 Z2216 111),(R Z5773 u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u124 Z3088 124),Z6910,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4346,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1518,Z5369,Z1518,Z1518⟩,⟨(R u111 Z2448 111),(R Z6026 u64 64),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3378,(R Z7162 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3642,(R Z7520 u116 116),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R Z4557 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1814,(R Z5531 u102 102),Z1814,Z1814⟩,⟨(R u117 Z2751 117),(R Z6394 u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3833,(R Z7740 u64 64),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),Z4677,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,(R Z5689 u102 102),Z2033,Z2033⟩,⟨(R u57 Z2928 57),Z6602,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4185,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1387,(R Z5150 u106 106),Z1387,Z1387⟩,⟨Z2246,Z5802,Z2246,Z2246⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z882,(R Z4383 u106 106),Z882,Z882⟩,⟨Z1566,Z5401,Z1566,Z1566⟩,⟨(R Z2506 u110 110),(R Z6098 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3427,Z7238,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,Z7259,(R u1 Z5 1)⟩,⟨Z890,Z4390,Z890,Z890⟩,⟨(R u79 Z1595 79),Z5411,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6118,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3651,Z7540,(R u68 Z171 68)⟩,⟨Z1088,(R Z4564 u106 106),Z1088,Z1088⟩,⟨(R u4 Z1822 4),Z5540,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),Z6409,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3854,(R Z7758 u64 64),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z4688,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,(R Z5697 u102 102),Z2044,Z2044⟩,⟨(R u121 Z2933 121),(R Z6628 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4257,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1392,(R Z5156 u106 106),Z1392,Z1392⟩,⟨(R Z2267 u60 60),Z5819,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3180 u64 64),Z7010,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R Z7410 u64 64),(R u65 Z27 65)⟩,⟨(R Z938 u23 23),(R Z4472 u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5449 u102 102),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2613,Z6190,Z2613,Z2613⟩⟩,⟨⟨Z228,Z3713,(R Z7622 u64 64),Z228⟩,⟨Z1118,(R Z4586 u106 106),Z1118,Z1118⟩,⟨(R Z1865 u116 116),Z5561,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2807 53),Z6466,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3885,(R Z7821 u116 116),(R Z490 u106 106)⟩,⟨Z1312,Z4714,Z1312,Z1312⟩,⟨Z2081,Z5732,Z2081,Z2081⟩,⟨(R u57 Z2955 57),Z6725,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4291,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1447,Z5182,Z1447,Z1447⟩,⟨(R u46 Z2350 46),Z5845,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3291 124),Z7070,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3566,Z7446,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R Z4496 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1726,Z5476,Z1726,Z1726⟩,⟨Z2678,Z6270,Z2678,Z2678⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3763,(R Z7659 u64 64),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1164 87),Z4626,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1928,(R Z5655 u102 102),Z1928,Z1928⟩,⟨Z2859,(R Z6526 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),Z4136,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,(R Z5092 u106 106),Z1337,Z1337⟩,⟨(R u46 Z2148 46),(R Z5760 u106 106),(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6850,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4322 u102 102),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1499,Z5339,Z1499,Z1499⟩,⟨(R u111 (R u79 Z2436 79) 111),Z5970,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3341,(R Z7126 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3614,(R Z7481 u116 116),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),Z4530,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1787,Z5505,Z1787,Z1787⟩,⟨(R u117 Z2738 117),(R Z6348 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3801,Z7697,(R u68 Z366 68)⟩,⟨(R u87 Z1211 87),Z4656,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u111 Z2008 111),(R Z5675 u102 102),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R Z2908 u116 116),(R Z6566 u64 64),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,⟨Z1367,(R Z5132 u102 102),Z1367,Z1367⟩,⟨(R u111 Z2222 111),(R Z5781 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 (R Z3099 u116 116) 124),Z6940,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u1 Z823 1),Z4361,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1535,(R Z5378 u106 106),Z1535,Z1535⟩,⟨Z2472,Z6046,Z2472,Z2472⟩,⟨Z3386,Z7190,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,(R Z7277 u64 64),(R u1 Z13 1)⟩,⟨Z897,Z4398,Z897,Z897⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5421 u106 106),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2560,Z6130,Z2560,Z2560⟩⟩,⟨⟨Z175,Z3677,(R Z7556 u64 64),Z175⟩,⟨Z1098,(R Z4568 u106 106),Z1098,Z1098⟩,⟨(R u4 Z1831 4),(R Z5544 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),Z6418,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R Z7781 u64 64),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z4692,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,(R Z5703 u102 102),Z2052,Z2052⟩,⟨(R u121 Z2937 121),(R Z6650 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4266 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1396,Z5164,Z1396,Z1396⟩,⟨(R u124 Z2278 124),Z5824,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3206,Z7022,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z7425,(R u65 Z31 65)⟩,⟨(R Z943 u23 23),(R (R Z4476 u102 102) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1659,Z5458,Z1659,Z1659⟩,⟨Z2635,Z6206,Z2635,Z2635⟩⟩,⟨⟨(R Z253 u14 14),Z3725,Z7638,(R Z253 u14 14)⟩,⟨Z1123,Z4600,Z1123,Z1123⟩,⟨(R u53 Z1879 53),Z5566,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2818 53),Z6474,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3914,(R Z7836 u64 64),(R Z515 u15 15)⟩,⟨Z1316,Z4729,Z1316,Z1316⟩,⟨(R u57 Z2089 57),Z5737,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6742,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4296,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1455,Z5192,Z1455,Z1455⟩,⟨(R u46 Z2356 46),Z5852,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3301 124),Z7077,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3575,Z7455,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R Z4505 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1736,Z5486,Z1736,Z1736⟩,⟨(R Z2691 u60 60),Z6298,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z335 4),Z3780,(R Z7666 u64 64),(R u4 Z335 4)⟩,⟨(R u87 Z1178 87),Z4632,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u46 Z1939 46),(R Z5662 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2883 u64 64),Z6537,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4146,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1341,(R Z5103 u102 102),Z1341,Z1341⟩,⟨Z2160,(R Z5764 u106 106),Z2160,Z2160⟩,⟨(R u121 Z3037 121),(R Z6862 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4329 u106 106),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1504 32),(R Z5355 u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z5986,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3355,Z7137,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3620,Z7503,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),Z4540,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1794,(R Z5523 u102 102),Z1794,Z1794⟩,⟨(R u117 Z2742 117),Z6361,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3823,Z7706,(R u68 Z377 68)⟩,⟨Z1221,Z4667,Z1221,Z1221⟩,⟨(R u111 Z2014 111),(R Z5680 u102 102),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2914 57),Z6574,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4172,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1373,(R Z5137 u102 102),Z1373,Z1373⟩,⟨Z2230,(R Z5788 u106 106),Z2230,Z2230⟩,⟨(R u124 (R Z3103 u116 116) 124),Z6947,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4368,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1545 78),Z5389,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u111 Z2487 111),Z6061,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3415,Z7197,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3477,(R Z7342 u64 64),(R u1 Z18 1)⟩,⟨Z908,Z4405,Z908,Z908⟩,⟨(R u32 Z1611 32),Z5425,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2582,Z6150,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z186 1),Z3684,(R Z7577 u64 64),(R u1 Z186 1)⟩,⟨Z1103,(R Z4573 u106 106),Z1103,Z1103⟩,⟨(R u4 Z1837 4),(R Z5549 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2780 117),(R Z6442 u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z450,Z3877,Z7797,Z450⟩,⟨Z1288,Z4702,Z1288,Z1288⟩,⟨Z2065,(R Z5710 u106 106),Z2065,Z2065⟩,⟨(R u121 Z2943 121),(R Z6669 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4273 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1418 u60 60),Z5170,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2295,Z5831,Z2295,Z2295⟩,⟨Z3211,(R (R Z7036 u64 64) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R Z7432 u116 116),Z35⟩,⟨(R u87 Z956 87),(R Z4485 u102 102),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u65 Z1694 65),(R Z5466 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),(R Z6230 u64 64),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u78 Z268 78),Z3730,Z7644,(R u78 Z268 78)⟩,⟨Z1127,Z4614,Z1127,Z1127⟩,⟨(R u53 Z1887 53),Z5571,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2835 117),(R Z6491 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3958,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1325,Z5074,Z1325,Z1325⟩,⟨(R u121 Z2125 121),Z5746,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,(R Z6792 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z739 79),Z4306,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1470,Z5325,Z1470,Z1470⟩,⟨(R u46 Z2365 46),Z5865,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3317,Z7087,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3587,Z7463,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4509 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u106 106),Z5492,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2726 53),Z6310,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3787,Z7673,(R u4 Z345 4)⟩,⟨Z1182,Z4641,Z1182,Z1182⟩,⟨Z1984,(R (R Z5666 u102 102) u106 106),Z1984,Z1984⟩,⟨Z2894,Z6545,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z581 68),(R Z4152 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1348,Z5109,Z1348,Z1348⟩,⟨(R Z2212 u47 47),(R Z5769 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3041 121),Z6901,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u32 Z778 32),Z4338,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1511 32),(R Z5361 u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6006,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3373,Z7146,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3637,(R Z7511 u64 64),(R u68 Z163 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4550,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1803,(R Z5527 u102 102),Z1803,Z1803⟩,⟨(R u117 Z2747 117),Z6374,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z387,Z3829,(R Z7721 u116 116),Z387⟩,⟨(R u57 Z1239 57),Z4673,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R Z5686 u102 102),Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R Z6597 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4182,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1378,Z5146,Z1378,Z1378⟩,⟨Z2239,Z5798,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6976,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,Z4380,Z864,Z864⟩,⟨(R u32 Z1554 32),Z5395,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2497,Z6078,Z2497,Z2497⟩,⟨Z3422,Z7231,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z7371,(R u65 Z23 65)⟩,⟨Z915,Z4414,Z915,Z915⟩,⟨(R u32 Z1618 32),(R Z5445 u102 102),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2607 u116 116),Z6174,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u65 Z207 65),Z3691,(R Z7596 u64 64),(R u65 Z207 65)⟩,⟨Z1113,(R Z4582 u106 106),Z1113,Z1113⟩,⟨(R u68 Z1853 68),Z5553,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2786 117),Z6453,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z464,Z3881,(R Z7806 u116 116),Z464⟩,⟨Z1305,Z4706,Z1305,Z1305⟩,⟨(R Z2077 u102 102),Z5723,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2951 57),(R Z6682 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4284,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u124 Z1430 124),Z5174,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u111 Z2336 111),Z5839,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7048,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3534,Z7438,(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R Z4490 u102 102),Z970,Z970⟩,⟨Z1706,(R Z5471 u106 106),Z1706,Z1706⟩,⟨Z2665,Z6253,Z2665,Z2665⟩⟩,⟨⟨(R Z303 u15 15),Z3739,(R Z7650 u116 116),(R Z303 u15 15)⟩,⟨(R u87 Z1158 87),Z4620,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1914 117),Z5582,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6498,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4130,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1330,Z5081,Z1330,Z1330⟩,⟨(R u46 Z2141 46),(R Z5753 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3013 57),Z6823,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4312,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1495,Z5332,Z1495,Z1495⟩,⟨(R u111 (R u79 Z2431 79) 111),Z5954,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3325,Z7112,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3594,(R Z7473 u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z1013 68),(R Z4516 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1771,Z5497,Z1771,Z1771⟩,⟨(R u53 Z2734 53),Z6326,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3795,(R (R Z7687 u64 64) u116 116),(R u4 Z352 4)⟩,⟨(R u32 Z1200 32),Z4646,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2003 u47 47),(R (R Z5671 u102 102) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2901,(R Z6561 u116 116),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z589 68),Z4158,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1359,(R (R Z5128 u102 102) u106 106),Z1359,Z1359⟩,⟨Z2217,(R Z5775 u106 106),Z2217,Z2217⟩,⟨(R u124 Z3090 124),(R Z6916 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4349,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1531,Z5371,Z1531,Z1531⟩,⟨Z2454,(R Z6028 u64 64),Z2454,Z2454⟩,⟨Z3380,(R Z7165 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3644,Z7526,(R u68 Z167 68)⟩,⟨Z1076,(R Z4558 u106 106),Z1076,Z1076⟩,⟨Z1815,(R Z5532 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2752 117),(R Z6398 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3835,Z7743,(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),Z4678,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2035,(R Z5691 u102 102),Z2035,Z2035⟩,⟨(R u57 Z2929 57),Z6606,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4186,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1388,(R Z5151 u106 106),Z1388,Z1388⟩,⟨Z2247,Z5806,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z885,(R Z4384 u106 106),Z885,Z885⟩,⟨(R u87 Z1590 87),Z5402,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6100 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,Z7242,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R Z7264 u64 64),(R u1 Z9 1)⟩,⟨Z892,Z4392,Z892,Z892⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5414,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6122,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3671,Z7541,(R u68 Z172 68)⟩,⟨Z1090,(R Z4565 u106 106),Z1090,Z1090⟩,⟨(R u4 Z1825 4),Z5541,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),Z6410,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3861,(R Z7762 u64 64),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z4689,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2045,(R Z5698 u102 102),Z2045,Z2045⟩,⟨(R u121 Z2934 121),Z6630,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4258,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1393,Z5157,Z1393,Z1393⟩,⟨(R Z2268 u60 60),Z5821,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3197,(R Z7014 u116 116),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,Z7418,(R u65 Z28 65)⟩,⟨(R Z940 u23 23),(R (R Z4473 u102 102) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5450 u102 102),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2622,Z6193,Z2622,Z2622⟩⟩,⟨⟨(R Z249 u14 14),Z3719,Z7633,(R Z249 u14 14)⟩,⟨Z1119,(R Z4587 u106 106),Z1119,Z1119⟩,⟨Z1871,Z5562,Z1871,Z1871⟩,⟨(R u53 Z2808 53),Z6469,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z493,Z3886,(R Z7822 u64 64),Z493⟩,⟨Z1313,Z4716,Z1313,Z1313⟩,⟨(R Z2082 u102 102),Z5733,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2956 57),(R Z6730 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4292,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1449,Z5185,Z1449,Z1449⟩,⟨(R u46 Z2351 46),Z5846,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3292,Z7071,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z88,Z3568,Z7447,Z88⟩,⟨(R u4 Z982 4),(R Z4497 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1729,Z5479,Z1729,Z1729⟩,⟨Z2679,Z6274,Z2679,Z2679⟩⟩,⟨⟨(R u87 Z323 87),Z3775,Z7660,(R u87 Z323 87)⟩,⟨(R u87 Z1172 87),Z4628,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u46 Z1935 46),(R Z5656 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2878,(R Z6530 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),(R Z4141 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,Z5095,Z1338,Z1338⟩,⟨(R u46 Z2149 46),(R Z5761 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6855 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4324 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1500,(R Z5352 u102 102),Z1500,Z1500⟩,⟨(R u111 (R u79 Z2437 79) 111),Z5974,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3351,Z7129,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3615,(R Z7482 u64 64),(R u4 Z155 4)⟩,⟨(R u53 Z1043 53),Z4532,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1788,Z5508,Z1788,Z1788⟩,⟨(R u117 Z2739 117),Z6350,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3803,Z7699,(R u68 Z367 68)⟩,⟨(R u87 Z1212 87),Z4660,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2010,(R Z5676 u102 102),Z2010,Z2010⟩,⟨Z2909,(R Z6567 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z619,Z4166,Z619,Z619⟩,⟨Z1368,(R Z5133 u102 102),Z1368,Z1368⟩,⟨Z2224,(R Z5782 u106 106),Z2224,Z2224⟩,⟨(R u124 (R Z3100 u116 116) 124),Z6941,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z833,Z4362,Z833,Z833⟩,⟨(R u78 Z1536 78),(R Z5380 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6050,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3390,Z7191,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,(R Z7282 u64 64),(R u1 Z14 1)⟩,⟨Z901,Z4400,Z901,Z901⟩,⟨(R u32 Z1607 32),Z5422,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2575,Z6134,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z176 1),Z3680,Z7567,(R u1 Z176 1)⟩,⟨Z1100,(R Z4569 u106 106),Z1100,Z1100⟩,⟨(R u4 Z1833 4),(R Z5545 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),Z6422,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R Z7786 u64 64),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z4693,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,(R Z5704 u102 102),Z2053,Z2053⟩,⟨(R u121 Z2938 121),(R Z6652 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4267 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1399 32),Z5165,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2285 124),Z5826,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3207 u110 110),(R Z7026 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,Z7426,(R u65 Z32 65)⟩,⟨(R u87 Z948 87),(R Z4481 u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u1 Z1663 1),Z5462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6210,Z2639,Z2639⟩⟩,⟨⟨(R Z254 u14 14),Z3726,(R Z7641 u116 116),(R Z254 u14 14)⟩,⟨Z1124,Z4604,Z1124,Z1124⟩,⟨(R u53 Z1881 53),Z5567,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2820 53),(R Z6486 u116 116),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z517,(R Z3926 u102 102),(R (R Z7842 u64 64) u116 116),Z517⟩,⟨Z1317,Z4730,Z1317,Z1317⟩,⟨(R u57 Z2095 57),Z5739,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),Z6758,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4298,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1461,(R Z5315 u102 102),Z1461,Z1461⟩,⟨(R u46 Z2359 46),Z5856,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u124 Z3302 124),(R Z7080 u116 116),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3581,(R Z7460 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R Z4506 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1738,Z5487,Z1738,Z1738⟩,⟨(R Z2692 u60 60),Z6302,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z339 4),Z3782,Z7667,(R u4 Z339 4)⟩,⟨(R u87 Z1179 87),Z4633,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u46 Z1942 46),(R (R Z5663 u102 102) u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2884 u64 64),Z6538,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4148,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1344,(R Z5105 u106 106),Z1344,Z1344⟩,⟨Z2189,(R Z5766 u106 106),Z2189,Z2189⟩,⟨(R u121 Z3038 121),(R Z6868 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4330 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1505,(R Z5356 u102 102),Z1505,Z1505⟩,⟨(R u111 (R u79 Z2442 79) 111),Z5989,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3357,Z7139,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3632,Z7504,(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),Z4545,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1797,(R Z5524 u102 102),Z1797,Z1797⟩,⟨(R u117 Z2743 117),Z6362,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3826,(R Z7710 u116 116),(R u68 Z378 68)⟩,⟨Z1224,Z4668,Z1224,Z1224⟩,⟨(R u111 Z2020 111),(R Z5681 u102 102),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2917 57),Z6578,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4174,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1374,(R Z5138 u106 106),Z1374,Z1374⟩,⟨(R u111 Z2233 111),Z5789,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z6958 u64 64),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4373 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1546 78),Z5390,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u111 Z2488 111),Z6062,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3417,(R Z7200 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3481,Z7347,(R u65 Z20 65)⟩,⟨Z911,Z4406,Z911,Z911⟩,⟨(R u32 Z1612 32),Z5429,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2583,(R Z6162 u116 116),Z2583,Z2583⟩⟩,⟨⟨(R u1 Z187 1),Z3686,Z7578,(R u1 Z187 1)⟩,⟨Z1105,(R Z4574 u106 106),Z1105,Z1105⟩,⟨(R u4 Z1838 4),(R Z5550 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2781 117),(R Z6446 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z456,Z3878,(R Z7801 u116 116),Z456⟩,⟨Z1299,Z4703,Z1299,Z1299⟩,⟨Z2066,(R Z5713 u106 106),Z2066,Z2066⟩,⟨(R u121 Z2944 121),(R Z6670 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4274 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1423,Z5171,Z1423,Z1423⟩,⟨(R Z2321 u47 47),Z5833,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7038,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,(R Z7433 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R Z4487 u102 102),Z958,Z958⟩,⟨(R u65 Z1698 65),(R Z5467 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z6234,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z277 u102 102),Z3732,Z7645,(R Z277 u102 102)⟩,⟨Z1128,Z4615,Z1128,Z1128⟩,⟨(R u117 Z1909 117),Z5573,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6492 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z543,Z3966,Z543,Z543⟩,⟨Z1326,(R Z5076 u102 102),Z1326,Z1326⟩,⟨(R u121 Z2126 121),Z5748,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),(R Z6805 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4308,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1471,Z5326,Z1471,Z1471⟩,⟨(R u111 Z2428 111),Z5868,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3319,Z7090,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R Z7466 u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4510 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5493,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2728 53),Z6314,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3789,(R Z7676 u116 116),(R u4 Z346 4)⟩,⟨(R u32 Z1193 32),Z4642,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z1998 u47 47),(R (R Z5667 u102 102) u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2895,Z6546,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z583 68),Z4154,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1349,Z5113,Z1349,Z1349⟩,⟨Z2213,(R Z5770 u106 106),Z2213,Z2213⟩,⟨(R u124 Z3084 124),Z6902,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4344,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1513 32),(R Z5362 u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6010,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3375,(R Z7150 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3639,Z7514,(R u68 Z164 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4552,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1808,(R Z5528 u102 102),Z1808,Z1808⟩,⟨(R u117 Z2748 117),Z6378,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3830,(R Z7722 u64 64),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z4674,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2031,(R Z5687 u102 102),Z2031,Z2031⟩,⟨(R u57 Z2922 57),(R Z6598 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4183,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1381,(R Z5148 u106 106),Z1381,Z1381⟩,⟨Z2242,Z5800,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z875,(R Z4381 u106 106),Z875,Z875⟩,⟨(R u32 Z1557 32),Z5396,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2498,Z6082,Z2498,Z2498⟩,⟨Z3424,Z7232,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R Z7387 u64 64),(R u65 Z24 65)⟩,⟨Z916,Z4416,Z916,Z916⟩,⟨(R u32 Z1620 32),(R Z5446 u102 102),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2608 u116 116),Z6178,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z208 65),Z3692,(R Z7604 u64 64),(R u65 Z208 65)⟩,⟨Z1114,(R Z4583 u106 106),Z1114,Z1114⟩,⟨(R u68 Z1857 68),Z5557,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2788 117),Z6454,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3882,(R Z7807 u64 64),(R Z466 u14 14)⟩,⟨Z1309,Z4707,Z1309,Z1309⟩,⟨(R Z2078 u102 102),Z5725,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2952 57),(R (R Z6710 u64 64) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4286,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u124 Z1435 124),Z5176,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2339,Z5841,Z2339,Z2339⟩,⟨(R Z3237 u47 47),(R Z7052 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3547,(R Z7442 u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z4492 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R Z5472 u106 106),Z1712,Z1712⟩,⟨Z2667,Z6254,Z2667,Z2667⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3741,(R Z7651 u64 64),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1160 87),Z4622,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1917 117),Z5583,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2846 117),Z6502,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4132,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,Z5086,Z1331,Z1331⟩,⟨(R u46 Z2143 46),(R Z5754 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3014 57),(R Z6828 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4314,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1496,Z5333,Z1496,Z1496⟩,⟨(R u111 Z2432 111),Z5958,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3331,(R Z7117 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3595,Z7474,(R u4 Z150 4)⟩,⟨(R Z1018 u116 116),Z4522,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1773,Z5498,Z1773,Z1773⟩,⟨(R u53 Z2735 53),Z6330,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3797,Z7688,(R u4 Z353 4)⟩,⟨(R u32 Z1202 32),Z4648,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2004,(R Z5672 u102 102),Z2004,Z2004⟩,⟨Z2905,(R Z6562 u116 116),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z590 68),Z4160,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1361,(R Z5129 u102 102),Z1361,Z1361⟩,⟨Z2219,(R Z5777 u106 106),Z2219,Z2219⟩,⟨(R u124 Z3091 124),(R Z6931 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4350,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1532 78),(R Z5374 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u46 Z2465 46),Z6030,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3382,Z7174,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3645,(R Z7530 u64 64),(R u68 Z168 68)⟩,⟨Z1079,(R Z4559 u106 106),Z1079,Z1079⟩,⟨Z1816,Z5534,Z1816,Z1816⟩,⟨Z2753,(R Z6400 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3837,(R Z7747 u64 64),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),Z4680,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2036,(R Z5692 u102 102),Z2036,Z2036⟩,⟨(R u121 Z2930 121),Z6610,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4188,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1389,(R Z5152 u106 106),Z1389,Z1389⟩,⟨Z2253,Z5809,Z2253,Z2253⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7003,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z887,Z4386,Z887,Z887⟩,⟨(R u79 Z1591 79),Z5406,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6102,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,(R Z7246 u116 116),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3469,Z7266,(R u1 Z11 1)⟩,⟨Z894,Z4396,Z894,Z894⟩,⟨(R u87 Z1597 87),Z5417,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6126,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3674,(R Z7545 u64 64),(R u68 Z173 68)⟩,⟨Z1093,(R Z4566 u106 106),Z1093,Z1093⟩,⟨(R u4 Z1827 4),(R Z5542 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),Z6412,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R (R Z7768 u64 64) u116 116),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z4690,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2046,(R Z5700 u102 102),Z2046,Z2046⟩,⟨(R u121 Z2935 121),Z6634,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4260,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1394,Z5158,Z1394,Z1394⟩,⟨(R u124 Z2274 124),Z5822,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3199,(R Z7015 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,Z7423,(R u65 Z29 65)⟩,⟨Z941,(R (R Z4474 u102 102) u106 106),Z941,Z941⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5452 u102 102),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2623,Z6194,Z2623,Z2623⟩⟩,⟨⟨(R Z250 u14 14),Z3721,Z7634,(R Z250 u14 14)⟩,⟨Z1121,(R Z4588 u106 106),Z1121,Z1121⟩,⟨(R u53 Z1874 53),Z5564,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),Z6470,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z503,Z3902,(R Z7826 u64 64),Z503⟩,⟨Z1314,Z4718,Z1314,Z1314⟩,⟨Z2083,Z5734,Z2083,Z2083⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6733,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z733 79),Z4293,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1450,Z5186,Z1450,Z1450⟩,⟨(R u46 Z2353 46),Z5848,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u124 Z3295 124),Z7074,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3570,Z7448,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R Z4498 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1734,Z5481,Z1734,Z1734⟩,⟨Z2689,(R Z6286 u116 116),Z2689,Z2689⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3776,Z7661,(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1176 87),Z4629,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1936,(R Z5657 u102 102),Z1936,Z1936⟩,⟨(R Z2880 u64 64),Z6533,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4142 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,Z5100,Z1339,Z1339⟩,⟨Z2151,(R Z5762 u106 106),Z2151,Z2151⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6857,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4326,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 Z1501 32),(R (R Z5353 u102 102) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2438 111),Z5978,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3352,Z7132,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3617,Z7501,(R u4 Z156 4)⟩,⟨(R Z1044 u23 23),Z4536,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1789,(R Z5521 u102 102),Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z6354,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3805,(R Z7703 u116 116),(R u68 Z372 68)⟩,⟨(R u87 Z1215 87),Z4665,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u111 Z2012 111),(R Z5678 u102 102),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2910 u116 116),(R Z6568 u64 64),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4169,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1369,(R Z5134 u102 102),Z1369,Z1369⟩,⟨Z2225,(R Z5784 u106 106),Z2225,Z2225⟩,⟨(R u124 Z3101 124),(R Z6944 u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4364,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1543 78),(R Z5381 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u111 Z2485 111),Z6054,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3412,Z7192,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3473,Z7297,(R u1 Z15 1)⟩,⟨Z903,Z4402,Z903,Z903⟩,⟨(R u32 Z1608 32),Z5423,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2576,Z6138,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z180 1),Z3682,Z7572,(R u1 Z180 1)⟩,⟨Z1101,(R Z4570 u106 106),Z1101,Z1101⟩,⟨(R u4 Z1834 4),(R Z5546 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),Z6426,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z3875,(R Z7790 u64 64),Z436⟩,⟨(R u121 Z1280 121),Z4694,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,(R Z5707 u102 102),Z2055,Z2055⟩,⟨(R u121 Z2939 121),Z6654,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4268 u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1400 32),Z5166,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2287 124),Z5827,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3208 u110 110),(R Z7029 u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,Z7428,(R u65 Z33 65)⟩,⟨(R u87 Z950 87),(R Z4483 u102 102),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u65 Z1689 65),Z5463,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6214,Z2658,Z2658⟩⟩,⟨⟨(R u78 Z256 78),Z3727,(R Z7642 u64 64),(R u78 Z256 78)⟩,⟨Z1125,Z4606,Z1125,Z1125⟩,⟨(R u53 Z1883 53),Z5568,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2833 117),(R Z6489 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z518 u15 15),(R Z3934 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1320,Z4731,Z1320,Z1320⟩,⟨(R u121 Z2121 121),Z5742,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2979 121),Z6781,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4300,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1464,Z5321,Z1464,Z1464⟩,⟨(R u46 Z2360 46),Z5859,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u124 Z3307 124),Z7083,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,Z7461,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R Z4507 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5488,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2721 53),Z6306,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3783,(R Z7671 u116 116),(R u4 Z340 4)⟩,⟨(R u87 Z1180 87),Z4634,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1947,(R (R Z5664 u102 102) u106 106),Z1947,Z1947⟩,⟨(R Z2885 u64 64),Z6541,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4149 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1346,Z5107,Z1346,Z1346⟩,⟨Z2198,(R Z5767 u106 106),Z2198,Z2198⟩,⟨(R u121 Z3039 121),(R Z6873 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z758,(R Z4332 u106 106),Z758,Z758⟩,⟨Z1507,(R Z5357 u102 102),Z1507,Z1507⟩,⟨(R u111 (R u79 Z2443 79) 111),Z5998,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3359,(R Z7143 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,Z7507,(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),Z4546,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1799,(R Z5525 u102 102),Z1799,Z1799⟩,⟨(R u117 Z2744 117),Z6366,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3827,Z7712,(R u68 Z379 68)⟩,⟨(R Z1234 u96 96),Z4670,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2021 111),(R Z5683 u102 102),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2918 57),Z6582,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4176,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1375,Z5141,Z1375,Z1375⟩,⟨(R u111 Z2234 111),Z5792,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3105,(R Z6970 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z854 65),(R Z4374 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1548 u96 96),Z5391,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2489 111),Z6070,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3418,Z7217,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R Z7361 u64 64),(R u65 Z21 65)⟩,⟨Z913,Z4408,Z913,Z913⟩,⟨(R u32 Z1614 32),Z5430,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2584,(R Z6166 u64 64),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z202 65),Z3689,(R Z7586 u116 116),(R u65 Z202 65)⟩,⟨Z1108,(R Z4576 u106 106),Z1108,Z1108⟩,⟨(R u68 Z1848 68),Z5551,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2783 117),(R Z6448 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3879,(R Z7802 u64 64),(R Z461 u14 14)⟩,⟨Z1300,Z4704,Z1300,Z1300⟩,⟨Z2073,(R Z5715 u106 106),Z2073,Z2073⟩,⟨(R u121 Z2945 121),(R Z6671 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4276 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u124 Z1424 124),Z5172,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u111 Z2332 111),Z5834,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R Z3233 u64 64),Z7042,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,Z7434,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z961 87),(R Z4488 u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u65 Z1700 65),(R Z5468 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z6246,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z281,Z3735,Z7646,Z281⟩,⟨(R u87 Z1156 87),Z4616,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u117 Z1911 117),Z5575,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2843 117),Z6493,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,Z4126,Z546,Z546⟩,⟨Z1328,(R Z5078 u106 106),Z1328,Z1328⟩,⟨(R u121 Z2128 121),Z5749,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),Z6812,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4310,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1472,(R Z5328 u102 102),Z1472,Z1472⟩,⟨(R u111 Z2429 111),Z5871,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3321,Z7107,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3591,Z7468,(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R Z4511 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5494,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2729 53),Z6318,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3793,(R Z7677 u64 64),(R u4 Z347 4)⟩,⟨(R u32 Z1196 32),Z4643,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2001 u47 47),(R (R Z5668 u102 102) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2899,Z6549,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z586 68),Z4156,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1355,Z5114,Z1355,Z1355⟩,⟨(R Z2215 u47 47),(R Z5772 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3085 124),Z6905,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4345,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u32 Z1515 32),Z5366,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6022 u116 116),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3376,(R Z7157 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3641,Z7516,(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R Z4556 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1813,(R Z5530 u102 102),Z1813,Z1813⟩,⟨(R u117 Z2750 117),Z6382,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3832,Z7736,(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z4676,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2032,(R Z5688 u102 102),Z2032,Z2032⟩,⟨(R u57 Z2927 57),(R Z6600 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4184,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1384,(R Z5149 u106 106),Z1384,Z1384⟩,⟨Z2243,Z5801,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6986,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z879,(R Z4382 u106 106),Z879,Z879⟩,⟨(R u32 Z1560 32),Z5399,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2499,(R Z6094 u116 116),Z2499,Z2499⟩,⟨Z3425,(R Z7237 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z7399,(R u65 Z25 65)⟩,⟨Z917,Z4418,Z917,Z917⟩,⟨(R u32 Z1623 32),(R Z5447 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2610 u116 116),Z6182,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z212 65),Z3696,(R Z7611 u64 64),(R u65 Z212 65)⟩,⟨Z1115,(R Z4584 u106 106),Z1115,Z1115⟩,⟨(R u68 Z1859 68),Z5559,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2805 u102 102),Z6458,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u78 Z472 78),Z3883,(R Z7810 u116 116),(R u78 Z472 78)⟩,⟨Z1310,Z4708,Z1310,Z1310⟩,⟨(R Z2079 u102 102),Z5728,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2953 57),(R (R Z6712 u64 64) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4288,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u124 Z1436 124),Z5177,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2346 u110 110),Z5842,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u111 Z3247 111),Z7061,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3550,(R Z7443 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R Z4493 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1720,Z5474,Z1720,Z1720⟩,⟨Z2669,Z6258,Z2669,Z2669⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3756,Z7654,(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1161 87),Z4624,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z1919 u102 102),Z5586,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6506,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4133,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,Z5087,Z1335,Z1335⟩,⟨Z2145,(R Z5757 u106 106),Z2145,Z2145⟩,⟨(R u57 Z3015 57),Z6833,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4316,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1497,Z5334,Z1497,Z1497⟩,⟨(R u111 (R u79 Z2434 79) 111),Z5962,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3337,Z7119,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3596,(R Z7477 u116 116),(R u4 Z152 4)⟩,⟨Z1023,Z4528,Z1023,Z1023⟩,⟨Z1777,Z5501,Z1777,Z1777⟩,⟨(R u53 Z2736 53),(R Z6342 u116 116),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3799,Z7692,(R u68 Z361 68)⟩,⟨(R Z1205 u23 23),Z4650,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u111 Z2005 111),(R Z5673 u102 102),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R Z2906 u116 116),(R Z6564 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u68 Z592 68),Z4162,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1363,(R Z5130 u102 102),Z1363,Z1363⟩,⟨(R u111 Z2220 111),(R Z5778 u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 Z3094 124),Z6934,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z811,Z4352,Z811,Z811⟩,⟨Z1533,(R Z5375 u106 106),Z1533,Z1533⟩,⟨(R u46 Z2467 46),Z6034,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3384,Z7180,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3647,(R Z7537 u116 116),(R u68 Z169 68)⟩,⟨Z1084,(R Z4560 u106 106),Z1084,Z1084⟩,⟨Z1817,Z5535,Z1817,Z1817⟩,⟨(R u53 Z2754 53),Z6402,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3839,(R Z7753 u64 64),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z4685,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2038,(R Z5694 u102 102),Z2038,Z2038⟩,⟨(R u121 Z2931 121),(R Z6622 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4254,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1390,(R Z5153 u106 106),Z1390,Z1390⟩,⟨Z2264,Z5810,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7008 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z888,Z4388,Z888,Z888⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5407,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6110,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3441,Z7248,Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38093 ok38093)
