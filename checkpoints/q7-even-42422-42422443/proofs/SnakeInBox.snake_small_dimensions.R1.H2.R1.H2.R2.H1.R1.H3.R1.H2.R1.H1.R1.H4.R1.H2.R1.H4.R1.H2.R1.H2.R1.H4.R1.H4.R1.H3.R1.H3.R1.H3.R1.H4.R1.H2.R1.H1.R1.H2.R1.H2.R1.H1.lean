import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34685 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 6936723447322287325198) (lf 90117)) (node (lf 783718705347707014) (lf 1135024762163740677) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14832836819) (lf 1144009971320078382) (lf 14832836819) (lf 14832836819)) (node (lf 7449731119) (lf 1130494775464869902) (lf 7449731119) (lf 7449731119))) (node (node (lf 7379454317793767374980) (lf 8925904924) (lf 8191291198819703324692) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 94563234840604) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16711884953) (lf 1026943867054456884) (lf 16711884953) (lf 16711884953)) (node (lf 974951) (lf 1130506871569350692) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 1144008871808172037) (lf 8117414157129253093408) (lf 7748434236364146507923)) (node (lf 33539064504349) (lf 1008926169741606940) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690018385) (lf 139646433083468) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227907) (lf 1022431477776384068) (lf 3227907) (lf 3227907))) (node (node (lf 51131384602653) (lf 981886982274367546) (lf 990893079265738800) (lf 51131384602653)) (node (lf 13490512069) (lf 1008900880974069804) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 9371972927815693402198) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244337) (lf 6936696424625011425292) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3391851) (lf 5903633724897170210836) (lf 1597579)) (node (lf 11342766245) (lf 1135026961925505114) (lf 11342766245) (lf 11342766245)) (node (lf 1098999269854576788) (lf 9371954891426951331886) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 958563) (lf 1022438071625023508) (lf 958563) (lf 958563))) (node (node (lf 42334217805837) (lf 119855827861532) (lf 7674674279463350894614) (lf 42334217805837)) (node (lf 483379) (lf 1026916379263352860) (lf 483379) (lf 483379)) (node (lf 121510733373595) (lf 981886979388571706) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456473) (lf 1130506871703568422) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253401) (lf 981880382318559239) (lf 747687702258040868) (lf 1253401)) (node (lf 69823216705583) (lf 1135033558256893980) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179345) (lf 1035953265466703948) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260685) (lf 1022439175700070488) (lf 3260685) (lf 3260685))) (node (node (lf 14966513807) (lf 5235113989) (lf 122052099424304) (lf 14966513807)) (node (lf 14698504387) (lf 9298140892434703007788) (lf 14698504387) (lf 14698504387)) (node (lf 16712016073) (lf 9150621008329054142554) (lf 16712016073) (lf 16712016073)) (node (lf 3309881) (lf 747674508118507532) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3449251) (lf 720657307461222420) (lf 319495)) (node (lf 11745452195) (lf 1144037459580928096) (lf 11745452195) (lf 11745452195)) (node (lf 122610110881991) (lf 1035930175722176564) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 1022439171270885398) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 139646903238684) (lf 738675005445144602) (lf 1187857)) (node (lf 3825524759) (lf 102259682131996) (lf 3825524759) (lf 3825524759)) (node (lf 53332555702301) (lf 8265105217603160948794) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007675) (lf 16844832816) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 1144009971319816199) (lf 882795691482005540) (lf 14563877013)) (node (lf 1613893) (lf 837764092583641132) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 1144031961552699470) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 5903624713299868942348) (lf 3227927) (lf 3227927))) (node (node (lf 15100813457) (lf 138547391594572) (lf 8191345264005464424508) (lf 15100813457)) (node (lf 52232238784583) (lf 9372080991117006307372) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 9298194966416557129828) (lf 1941731) (lf 1941731)) (node (lf 3260743) (lf 972854491232059404) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605869320014184452) (lf 3539327) (lf 936830091722620948) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 1135033558861054054) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526963769431) (lf 126450682937396) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852564533) (lf 137999447097376) (lf 7852564533) (lf 7852564533))) (node (node (lf 14027071633) (lf 981879285692973100) (lf 999883785980330010) (lf 14027071633)) (node (lf 34638576050203) (lf 136347495530524) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 9371954898024021098554) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523800687) (lf 124807186726972) (lf 8523800687) (lf 8523800687))) (node (node (lf 981886983751221386) (lf 126452763508788) (lf 7231952430489609371686) (lf 981886983751221386)) (node (lf 963880284776317062) (lf 8412553061706957799468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003056068993060733092) (lf 1144040757645852750) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326241) (lf 7969669056758351577100) (lf 3326241) (lf 3326241))) (node (node (lf 55528894341157) (lf 138547391594574) (lf 55528894341157) (lf 55528894341157)) (node (lf 15101206673) (lf 8264979110216524578862) (lf 15101206673) (lf 15101206673)) (node (lf 7315693613) (lf 846753702403866636) (lf 7315693613) (lf 7315693613)) (node (lf 3178841) (lf 6124994650483552600078) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 8191102044336818536462) (lf 286739)) (node (lf 1035923583015338118) (lf 1144031961552699399) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16443482329) (lf 9298122879135705120814) (lf 16443482329) (lf 16443482329)) (node (lf 17114718439) (lf 1022424877082640398) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812062219) (lf 102263507337244) (lf 720658406972850198) (lf 1812062219)) (node (lf 130853629149326) (lf 1026915279751708700) (lf 130853629149326) (lf 130853629149326)) (node (lf 52233044189211) (lf 1144037459110920244) (lf 52233044189211) (lf 52233044189211)) (node (lf 16712130775) (lf 1022431475628900388) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 95661001654277) (lf 972865486348337184) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 1135026961187029020) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338081) (lf 1135024762163740748) (lf 6510338081) (lf 6510338081)) (node (lf 3482023) (lf 1044959921273897028) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280076) (lf 1008908580172857402) (lf 882808885621522480) (lf 85837127663781805736280076)) (node (lf 14027399365) (lf 1135001672419491884) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 9298276023513268551766) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375413) (lf 8117288045344570212364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 5903651739295679725588) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1026943869269082208) (lf 15637749925) (lf 15637749925)) (node (lf 52232775720983) (lf 9150620984139798331438) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 1022408384944848918) (lf 974931) (lf 974931))) (node (node (lf 79174300680324) (lf 125351036682245) (lf 999881586957074454) (lf 79174300680324)) (node (lf 33538930286629) (lf 1144009971319816220) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 1116994970222952506) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 1022425978204897318) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972893719) (lf 1026916379263352837) (lf 846766893926055972) (lf 5972893719)) (node (lf 1540280) (lf 1144052852273938460) (lf 1540280) (lf 1540280)) (node (lf 123709890961569) (lf 1117019159478976588) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244303) (lf 1044959922884509788) (lf 3244303) (lf 3244303))) (node (node (lf 122056529330318) (lf 119855693643852) (lf 891813885987242040) (lf 122056529330318)) (node (lf 42336231399437) (lf 9150593961442522431532) (lf 42336231399437) (lf 42336231399437)) (node (lf 893027) (lf 9372063002007264231514) (lf 893027) (lf 893027)) (node (lf 3473723) (lf 76969975087116) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3391869) (lf 7969714097152671875092) (lf 1368199)) (node (lf 6862972516324592599178) (lf 1035953267547095140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441649815) (lf 5235114036) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 124804904910874) (lf 2056419) (lf 2056419))) (node (node (lf 5435957263) (lf 94561490010117) (lf 828746997589999642) (lf 5435957263)) (node (lf 11437512784544570687526) (lf 1008908577555300380) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 16980353243) (lf 9298122885732774887482) (lf 16980353243) (lf 16980353243)) (node (lf 2056379) (lf 124809065988144) (lf 2056379) (lf 2056379))) (node (node (lf 7969822190145161576596) (lf 5100699653) (lf 1044925280483262500) (lf 7969822190145161576596)) (node (lf 11953940561512800755716) (lf 981879282806980652) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731139018789) (lf 1117012562409111630) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 6789068428839538032652) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 117656670355534) (lf 972891874627551294) (lf 2617548835)) (node (lf 43435743043599) (lf 963865983540690990) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958115) (lf 9372081021903331885156) (lf 1958115) (lf 1958115)) (node (lf 3440973) (lf 7305793435686459179020) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384583) (lf 9060319237) (lf 1044916484390125588) (lf 1384583)) (node (lf 1062952877763674276) (lf 1144040758250029158) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12691900407449987498008) (lf 981902372551442484) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980549861) (lf 137999447212064) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 1008900880973791239) (lf 738678303040503840) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 119852807864348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321435) (lf 9371972912422530613306) (lf 15101321435) (lf 15101321435)) (node (lf 140204511772910) (lf 1044938474623098940) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 51129505521691) (lf 138547391594548) (lf 846767993571999782) (lf 51129505521691)) (node (lf 1035945575395639430) (lf 9371783753541599313964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563847118798918) (lf 8265123247394833252438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309867) (lf 693631311650439180) (lf 3309867) (lf 3309867))) (node (node (lf 88255274414894044227608580) (lf 139646433083399) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5839151171) (lf 9371783754641110941742) (lf 5839151171) (lf 5839151171)) (node (lf 1941733) (lf 1022424876948422668) (lf 1941733) (lf 1941733)) (node (lf 3293529) (lf 693632411162066958) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 999877188910448654) (lf 1335429)) (node (lf 3825541159) (lf 1008926172358901850) (lf 3825541159) (lf 3825541159)) (node (lf 16443482309) (lf 8486484154289517969454) (lf 16443482309) (lf 16443482309)) (node (lf 15906709713) (lf 1022401787740766228) (lf 15906709713) (lf 15906709713))) (node (node (lf 11476770955) (lf 9060319260) (lf 738672805482364950) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 1144008871808172060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825608357357961242) (lf 1117019159478976564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1144050661371723990) (lf 1022439172210409508) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 83572884127876) (lf 95666437718062) (lf 7674737335355692335136) (lf 83572884127876)) (node (lf 68723570745373) (lf 1117015860944044060) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510288977) (lf 1035947767908483148) (lf 6510288977) (lf 6510288977)) (node (lf 3178761) (lf 1022439174492110918) (lf 3178761) (lf 3178761))) (node (node (lf 10805797007) (lf 1035930177802911802) (lf 990895278289027120) (lf 10805797007)) (node (lf 15638077641) (lf 8412679162496524402732) (lf 15638077641) (lf 15638077641)) (node (lf 136904835916005) (lf 8486511200076538052698) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522869) (lf 6789140486433576091660) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3391859) (lf 6936669407425293664276) (lf 565253)) (node (lf 3959791659) (lf 1035951068658057312) (lf 3959791659) (lf 3959791659)) (node (lf 47834326425623) (lf 9372062977818008420398) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 1022418280549646358) (lf 811059) (lf 811059))) (node (node (lf 1171471) (lf 126452763508764) (lf 6936696432321592819738) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 117653515960348) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810525) (lf 981886979388588090) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 1022438072832983078) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825475609) (lf 1035923580733145134) (lf 999889283538354212) (lf 3825475609)) (node (lf 4765294659) (lf 7895990184446622285868) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 1144050653250650188) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178773) (lf 639588116121894924) (lf 3178773) (lf 3178773))) (node (node (lf 1297054836503805968) (lf 123154228576332) (lf 999900278654746680) (lf 1297054836503805968)) (node (lf 51132727140365) (lf 9150611975841031946284) (lf 51132727140365) (lf 51132727140365)) (node (lf 909411) (lf 9298185957018279116896) (lf 909411) (lf 909411)) (node (lf 3547567) (lf 999876089398820876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335877) (lf 3506557) (lf 6125057704176870785044) (lf 335877)) (node (lf 33538393350181) (lf 1135032459349426276) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609976533143) (lf 126450682921012) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 137999044558874) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 837764092583575559) (lf 990876586591256602) (lf 3288604689)) (node (lf 3825639465) (lf 1135009369000722460) (lf 3825639465) (lf 3825639465)) (node (lf 53332690034775) (lf 8486484160886587736122) (lf 53332690034775) (lf 53332690034775)) (node (lf 114852565098911132447113276) (lf 1022420481854636088) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 50029725442059) (lf 119855693643828) (lf 846767993437683750) (lf 50029725442059)) (node (lf 1630279) (lf 1116987273641361452) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1035951066443415630) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473693) (lf 7969660049559096819724) (lf 3473693) (lf 3473693))) (node (node (lf 11476983971) (lf 119855827861582) (lf 1044957166320730174) (lf 11476983971)) (node (lf 100949364644900102929432590) (lf 1035923578652360750) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1859787) (lf 9372081032898448162936) (lf 1859787) (lf 1859787)) (node (lf 3359055) (lf 8191327223218675843084) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384581) (lf 126452897726469) (lf 891794094777942036) (lf 1384581)) (node (lf 1062952877763625100) (lf 1144050653720461432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101272279) (lf 1135024762163740724) (lf 15101272279) (lf 15101272279)) (node (lf 8523817079) (lf 1130522264463933472) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 1026915282100977708) (lf 7305658338692754096160) (lf 10403094675)) (node (lf 103916399583387) (lf 138546787237916) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070935) (lf 9298276008120105762874) (lf 14967070935) (lf 14967070935)) (node (lf 8523849849) (lf 124809065988158) (lf 8523849849) (lf 8523849849))) (node (node (lf 33537051025421) (lf 139647037456436) (lf 990883183661137958) (lf 33537051025421)) (node (lf 5973286983) (lf 1008900880974053420) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 9298140915524447191126) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506477) (lf 7674539165976971395084) (lf 3506477) (lf 3506477))) (node (node (lf 8412490009117514285188) (lf 981902375571374166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794259) (lf 1008901980485681198) (lf 1794259) (lf 1794259)) (node (lf 15906676909) (lf 990868890479984652) (lf 15906676909) (lf 15906676909)) (node (lf 3440987) (lf 720654008926339086) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 936826793187852302) (lf 1335431)) (node (lf 7046766629) (lf 1035947767908483077) (lf 7046766629) (lf 7046766629)) (node (lf 990910679371776148) (lf 8412724199592309817390) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 15973843152) (lf 1022418280415428628) (lf 15973843152) (lf 15973843152))) (node (node (lf 13624369291) (lf 117656670355484) (lf 8117315072439892623382) (lf 13624369291)) (node (lf 1369121227708629008) (lf 95662746484764) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610379350227) (lf 1144050653250650164) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121032761) (lf 137999849750566) (lf 8121032761) (lf 8121032761))) (node (node (lf 118207768879251) (lf 963865986695086126) (lf 7969930276531855818784) (lf 118207768879251)) (node (lf 16980091053) (lf 1117018059967332380) (lf 16980091053) (lf 16980091053)) (node (lf 106389051217826615441096736) (lf 1026943867054456908) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293449) (lf 1022438075651555408) (lf 3293449) (lf 3293449))) (node (node (lf 14966595727) (lf 1135009369605242938) (lf 108856349278256) (lf 14966595727)) (node (lf 5302231115) (lf 8265123224305089069100) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 8486529214475047567450) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506487) (lf 7674584201973245181964) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1613957) (lf 3539315) (lf 8117261028144852451348) (lf 1613957)) (node (lf 90067113590792198824411146) (lf 1117015861950873696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511432038389123694614) (lf 963872580610506804) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056437) (lf 1022425977131155478) (lf 2056437) (lf 2056437))) (node (node (lf 9731956875) (lf 136348502523932) (lf 8117288053041151606810) (lf 9731956875)) (node (lf 93091568025196665124454420) (lf 126450682724380) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725718605901) (lf 1116994970222968890) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 103360737280048) (lf 2056315) (lf 2056315))) (node (node (lf 12416393367) (lf 1135002772535476270) (lf 846766894060372004) (lf 12416393367)) (node (lf 13624713411) (lf 8486285994806401679404) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1026938369496236110) (lf 1859683) (lf 1859683)) (node (lf 3293461) (lf 7674485122781442850828) (lf 3293461) (lf 3293461))) (node (node (lf 1297089471455625232) (lf 126452763508812) (lf 990895278289043516) (lf 1297089471455625232)) (node (lf 100344827885064449117683724) (lf 9298194935630231552044) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811051) (lf 9371981940512506298464) (lf 811051) (lf 811051)) (node (lf 3260741) (lf 8117414146134136815628) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598033) (lf 3408255) (lf 7231871355800711905300) (lf 598033)) (node (lf 59926403915789) (lf 1144039658738401380) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076770979996205891734) (lf 117653516173364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 1022407286104293408) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805715087) (lf 963864884028997637) (lf 846761396502233114) (lf 10805715087)) (node (lf 16711622825) (lf 119852807847964) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 8412724206189379584058) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703804) (lf 1130512370469748792) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14698111123) (lf 125351036878853) (lf 990883183661023270) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 837764093925867564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 1135032458745249870) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211553) (lf 6051207673089068548108) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 126450682937349) (lf 8191345279398627213400) (lf 1351717)) (node (lf 53331750412365) (lf 837765193303277614) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023323630321834) (lf 1022401787203895308) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490127) (lf 666610814337318926) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646737) (lf 94566925828124) (lf 999880487445446676) (lf 1646737)) (node (lf 26941189316623) (lf 783720896249823260) (lf 26941189316623) (lf 26941189316623)) (node (lf 136904298930391) (lf 1035947767908483124) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800679) (lf 1022408385884373028) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 1116987274514333740) (lf 972865486348222496) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 1035945568885194780) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 119852807864396) (lf 1843297) (lf 1843297)) (node (lf 211114689265784) (lf 124809468690494) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 33537319477269) (lf 963872580610506757) (lf 8191345251910836518950) (lf 33537319477269)) (node (lf 7047028805) (lf 1135001672419475500) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 9150593984532266614870) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457327) (lf 8559982881516640485388) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 1026938371710943318) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 981880382318821422) (lf 14430134467) (lf 14430134467)) (node (lf 7449927759) (lf 1130525561656688652) (lf 7449927759) (lf 7449927759)) (node (lf 3277151) (lf 6125057700878335901710) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 90119) (lf 3375461) (lf 747675607630135310) (lf 90119)) (node (lf 8486285992611741450374) (lf 1135024762768031830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564352197) (lf 8043744282121173909550) (lf 14564352197) (lf 14564352197)) (node (lf 1958119) (lf 124804099604494) (lf 1958119) (lf 1958119))) (node (node (lf 1138699) (lf 3489890311) (lf 8191345242015231868948) (lf 1138699)) (node (lf 96218677297294) (lf 963864884028997660) (lf 96218677297294) (lf 96218677297294)) (node (lf 136904298930329) (lf 1035951066443415604) (lf 136904298930329) (lf 136904298930329)) (node (lf 974935) (lf 124805576114212) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 1144008872278605868) (lf 882793492458749984) (lf 1220629)) (node (lf 68723570860085) (lf 1026940568519524380) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338137) (lf 981902372551442508) (lf 6510338137) (lf 6510338137)) (node (lf 3260675) (lf 1022435875822960708) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 981886982408585274) (lf 999900278654697520) (lf 33537050976269)) (node (lf 14027399367) (lf 1026915279751987244) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 9150621006130030886998) (lf 1908841) (lf 1908841)) (node (lf 3260721) (lf 720652910354235404) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335443) (lf 3441003) (lf 675621311187435540) (lf 1335443)) (node (lf 12416524455) (lf 1144034161046044762) (lf 12416524455) (lf 12416524455)) (node (lf 1761367) (lf 9150611976940543574062) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 1130524462681915412) (lf 958547) (lf 958547))) (node (node (lf 80999653353768227677749252) (lf 123151744991237) (lf 8117396137233185439766) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 1035923578652311580) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 1008908577555447866) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775456441) (lf 124805710331942) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910037) (lf 1008901982968873006) (lf 7305658340891777351716) (lf 1677910037)) (node (lf 8523341871) (lf 1144040757645852700) (lf 8523341871) (lf 8523341871)) (node (lf 123710025179297) (lf 1117018059967332428) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326221) (lf 1130525566756962392) (lf 3326221) (lf 3326221))) (node (node (lf 87971266216078) (lf 117653516156933) (lf 127550328651824) (lf 87971266216078)) (node (lf 14698504331) (lf 9371927868729675431980) (lf 14698504331) (lf 14698504331)) (node (lf 16712016041) (lf 9298194960918998990938) (lf 16712016041) (lf 16712016041)) (node (lf 3359035) (lf 7969741114352389636108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3187075) (lf 6936696429023057936404) (lf 581639)) (node (lf 12550791339) (lf 1144037459110920199) (lf 12550791339) (lf 12550791339)) (node (lf 135804653084887) (lf 1116994970222805044) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 1130525562327777302) (lf 2023651) (lf 2023651))) (node (node (lf 1140973581) (lf 139646432673799) (lf 7969732114849716273178) (lf 1140973581)) (node (lf 4228276263) (lf 102259816349724) (lf 4228276263) (lf 4228276263)) (node (lf 68725987057693) (lf 8412679170193105797178) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072827) (lf 124807723647024) (lf 2072827) (lf 2072827))) (node (node (lf 12416458905) (lf 1144009971924451374) (lf 972867685371592740) (lf 12416458905)) (node (lf 55530505183301) (lf 94563100688428) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 1008926169741606990) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 6051198665889813790732) (lf 3277079) (lf 3277079))) (node (node (lf 1843361) (lf 139646433067013) (lf 891820483057057854) (lf 1843361)) (node (lf 44535523106831) (lf 837765192095268910) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 9371981942711529554020) (lf 2056429) (lf 2056429)) (node (lf 3342663) (lf 990868890009976844) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1106053) (lf 3244417) (lf 972858889278455828) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 1135033558995271782) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 66526963769417) (lf 136347495546932) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980582645) (lf 1022420480244023328) (lf 16980582645) (lf 16980582645))) (node (node (lf 936836693155233932) (lf 981879285827190828) (lf 8191291202118238208026) (lf 936836693155233932)) (node (lf 94905178124558541550665770) (lf 138546787221532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418639) (lf 8486529196882861523002) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523735135) (lf 1022424880169648188) (lf 8523735135) (lf 8523735135))) (node (node (lf 18143888236565) (lf 136347495333893) (lf 7674674288259443916838) (lf 18143888236565)) (node (lf 1035937878814244998) (lf 8486340038001930223660) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074083391570215076) (lf 1135043453861691470) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 5903651734897633214476) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 138547525812302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 123159329702032) (lf 8412553062806469427246) (lf 123159329702032) (lf 123159329702032)) (node (lf 8389501005) (lf 1022420478901846028) (lf 8389501005) (lf 8389501005)) (node (lf 3211609) (lf 7305586271203111387150) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 846754799298150414) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1144031962157006934) (lf 1384489) (lf 1384489)) (node (lf 14832836757) (lf 9371909855430677545006) (lf 14832836757) (lf 14832836757)) (node (lf 16040911023) (lf 1130522263255973902) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885804043) (lf 102263641554972) (lf 720658407912374294) (lf 2885804043)) (node (lf 130853629116558) (lf 1035922479140667420) (lf 130853629116558) (lf 130853629116558)) (node (lf 51133398278171) (lf 1117018059967332404) (lf 51133398278171) (lf 51133398278171)) (node (lf 17114783975) (lf 1022435873675477028) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182728842672787832836) (lf 95666437521454) (lf 990879885126254624) (lf 10182728842672787832836)) (node (lf 33538661785629) (lf 1144034160575987740) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321753) (lf 1144031961552699468) (lf 6510321753) (lf 6510321753)) (node (lf 3514795) (lf 1022435875957178438) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663780156267462668) (lf 1026922976333217797) (lf 891816085010481200) (lf 85837127663780156267462668)) (node (lf 14564270277) (lf 1144008871808450604) (lf 14564270277) (lf 14564270277)) (node (lf 13282196222757367775272) (lf 9372062999808240975958) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391797) (lf 8191075021639542636556) (lf 3391797) (lf 3391797)))) (node (node (node (lf 106501) (lf 3285391) (lf 6125012668180596998164) (lf 106501)) (node (lf 15637881001) (lf 1026943869403299936) (lf 15637881001) (lf 15637881001)) (node (lf 48934106488855) (lf 9298194936729743179822) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 1130494776001740822) (lf 974899) (lf 974899))) (node (node (lf 774698310208405636) (lf 125353251864604) (lf 8191345243114743496726) (lf 774698310208405636)) (node (lf 33538930286613) (lf 102258474123292) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 1135009369000869946) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 1130512369261789222) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214797333) (lf 1026916381478387758) (lf 90164114620452) (lf 2214797333)) (node (lf 1540256) (lf 783720896652492844) (lf 1540256) (lf 1540256)) (node (lf 123709890896033) (lf 1135033558256894028) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260687) (lf 5903597691702104670220) (lf 3260687) (lf 3260687))) (node (node (lf 122056126677134) (lf 119852807847943) (lf 936849882932035640) (lf 122056126677134)) (node (lf 51132458688525) (lf 9298167914032467279916) (lf 51132458688525) (lf 51132458688525)) (node (lf 1007725) (lf 9372081016405773746266) (lf 1007725) (lf 1007725)) (node (lf 3506491) (lf 936825693676109836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3416479) (lf 8117288049742616723476) (lf 1630343)) (node (lf 1417261) (lf 1035953267681312868) (lf 1417261) (lf 1417261)) (node (lf 135804250415255) (lf 117653516156980) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 846761398985261082) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 94566925893676) (lf 846761396367917082) (lf 2214731789)) (node (lf 11437512784544570687510) (lf 1026922976333217820) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 16980386013) (lf 9371909862027747311674) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 138003205521456) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 8926101556) (lf 7674728330355460833316) (lf 1269787)) (node (lf 15369543875) (lf 1008900880973856812) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280644) (lf 1135026961187029070) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244315) (lf 6936642381429482881036) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 117656804573262) (lf 999913472794427454) (lf 11208532131)) (node (lf 52232104501263) (lf 981880382318608430) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056431) (lf 9298276032309361573990) (lf 2056431) (lf 2056431)) (node (lf 3457357) (lf 7969885229540465754124) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646727) (lf 9060335621) (lf 8117396136133673811988) (lf 1646727)) (node (lf 1062944631225090188) (lf 1135043453861691397) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12691900403601495359512) (lf 1008923970718318644) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072821) (lf 1022424878290599968) (lf 2072821) (lf 2072821))) (node (node (lf 1812127763) (lf 1008900883591462956) (lf 738678303980027936) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 123151745400860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862871) (lf 9150620990736868098106) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204511772894) (lf 124807723647038) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 15944730714125) (lf 138547525812276) (lf 8191201136722760400934) (lf 15944730714125)) (node (lf 1646665) (lf 94563235102764) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 8412697199984778100822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 6789095450437302304780) (lf 3375405) (lf 3375405))) (node (node (lf 125905692565667) (lf 139647037456462) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107586627) (lf 95662746730542) (lf 6107586627) (lf 6107586627)) (node (lf 2072813) (lf 1022425976460066828) (lf 2072813) (lf 2072813)) (node (lf 3342681) (lf 693632412101591054) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 828740400922951694) (lf 1597573)) (node (lf 7046766631) (lf 1026940568519524357) (lf 7046766631) (lf 7046766631)) (node (lf 14832672917) (lf 9150566940944269787182) (lf 14832672917) (lf 14832672917)) (node (lf 130857723298000) (lf 1022405086275698708) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 13624254603) (lf 5234720773) (lf 6936714444521079078934) (lf 13624254603)) (node (lf 1369121227842879528) (lf 95661001654300) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 104576584825608357357895706) (lf 1135033558256894004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 1130525563267301412) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 95662746484741) (lf 7969885240535582031904) (lf 1237015)) (node (lf 12685107373) (lf 1135030259721961500) (lf 12685107373) (lf 12685107373)) (node (lf 53332287299617) (lf 1117012562409111628) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 1130525565549002822) (lf 3211529) (lf 3211529))) (node (node (lf 14966595739) (lf 1035930177937129530) (lf 999902477677985840) (lf 14966595739)) (node (lf 15638143177) (lf 9150548925446248644652) (lf 15638143177) (lf 15638143177)) (node (lf 16712016103) (lf 9150593986731289870426) (lf 16712016103) (lf 16712016103)) (node (lf 3408183) (lf 6936714439023520940044) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155205) (lf 3424627) (lf 693635710636474388) (lf 1155205)) (node (lf 3959808043) (lf 1117015860944044037) (lf 3959808043) (lf 3959808043)) (node (lf 52232641372183) (lf 9372080992216517935150) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 1022420479572934678) (lf 679987) (lf 679987))) (node (node (lf 9961448974183116652550) (lf 126452897726492) (lf 720660606935629850) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 119852807651356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555817037) (lf 1008908577555464250) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121531563521802424) (lf 1130525563401519142) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972959257) (lf 1035923580867362862) (lf 6936804524210208047140) (lf 5972959257)) (node (lf 5570601027) (lf 8043564137036567134252) (lf 5570601027) (lf 5570601027)) (node (lf 1013431976714698912) (lf 1144052852273938508) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195157) (lf 6789041407241773760524) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164750401552) (lf 125351037075461) (lf 8117459206319666413624) (lf 10625756950164750401552)) (node (lf 51132458639373) (lf 9298185928430976794668) (lf 51132458639373) (lf 51132458639373)) (node (lf 909387) (lf 9371972933313251541088) (lf 909387) (lf 909387)) (node (lf 3424579) (lf 1044912086343614476) (lf 3424579) (lf 3424579)))) (node (node (node (lf 598021) (lf 3539325) (lf 738671705970737172) (lf 598021)) (node (lf 26941055082509) (lf 1135032459483644004) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571270) (lf 136347495530548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 1022424877887946778) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 837764097751072812) (lf 999883785980215322) (lf 5436088337)) (node (lf 3825639449) (lf 1144016568389681180) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034767) (lf 9150566947541339553850) (lf 53332690034767) (lf 53332690034767)) (node (lf 139104664395965) (lf 124806918291512) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 50031738724379) (lf 119855827861556) (lf 91263626248230) (lf 50031738724379)) (node (lf 47834058006599) (lf 1135001672419278892) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307766132933) (lf 1117015860944044110) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490077) (lf 8117234002149041668108) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 123154362794062) (lf 8191345269503022563398) (lf 12013854883)) (node (lf 100949364644899552838074382) (lf 1116988373152989230) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859755) (lf 1022395190134030348) (lf 1859755) (lf 1859755)) (node (lf 3408207) (lf 8191345237617185357836) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646725) (lf 138547525812229) (lf 936830091722735636) (lf 1646725)) (node (lf 1433647) (lf 1144052852273938437) (lf 1433647) (lf 1433647)) (node (lf 14564384969) (lf 1144031961552699444) (lf 14564384969) (lf 14564384969)) (node (lf 8121147495) (lf 1022438072430329888) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1035922479140667397) (lf 846764694902800416) (lf 12013707411)) (node (lf 1126003273486450858) (lf 139646433083420) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 17114587355) (lf 9372062984415078187066) (lf 17114587355) (lf 17114587355)) (node (lf 8523849825) (lf 138003205521470) (lf 8523849825) (lf 8523849825))) (node (node (lf 51129237069837) (lf 102259682131973) (lf 999890383050096678) (lf 51129237069837)) (node (lf 7047028807) (lf 1026915279751970860) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 9371927891819419615318) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522861) (lf 7969687071156861091852) (lf 3522861) (lf 3522861))) (node (node (lf 1026913085091496068) (lf 1008923973201428566) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728707) (lf 1135002771931103278) (lf 1728707) (lf 1728707)) (node (lf 16980484269) (lf 1022438071088152588) (lf 16980484269) (lf 16980484269)) (node (lf 3473755) (lf 720654009865863182) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 990869989521604622) (lf 1597575)) (node (lf 3825606697) (lf 1117012563281772634) (lf 3825606697) (lf 3825606697)) (node (lf 1098999269854691476) (lf 8486511175887282241582) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 15973810384) (lf 1022420479438716948) (lf 15973810384) (lf 15973810384))) (node (node (lf 7453250302387237781643) (lf 117656804573212) (lf 8560036930209727168534) (lf 7453250302387237781643)) (node (lf 1466419) (lf 963865983540641820) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 1144052852273938484) (lf 122610379350219) (lf 122610379350219)) (node (lf 8120901689) (lf 1022418281623388198) (lf 8120901689) (lf 8120901689))) (node (node (lf 14429659287) (lf 963865986829303854) (lf 8191345248612301635616) (lf 14429659287)) (node (lf 138551150198956) (lf 1135032458745249820) (lf 138551150198956) (lf 138551150198956)) (node (lf 123710025212121) (lf 1117015860944044108) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326217) (lf 1022439175163199568) (lf 3326217) (lf 3326217))) (node (node (lf 10403111055) (lf 1135009369739460666) (lf 114354578505776) (lf 10403111055)) (node (lf 5167996995) (lf 8412697176895033917484) (lf 5167996995) (lf 5167996995)) (node (lf 16712016101) (lf 9150612001129799385178) (lf 16712016101) (lf 16712016101)) (node (lf 3522871) (lf 7969732107153134878732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3252619) (lf 8191048004439824875540) (lf 1105927)) (node (lf 11745468587) (lf 1135030259721961477) (lf 11745468587) (lf 11745468587)) (node (lf 122610110882003) (lf 981886979388424244) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007267) (lf 1130512368188047382) (lf 2007267) (lf 2007267))) (node (node (lf 11745239183) (lf 138546786828293) (lf 8191075029336124031002) (lf 11745239183)) (node (lf 3825623063) (lf 136347495333916) (lf 3825623063) (lf 3825623063)) (node (lf 51133398229021) (lf 1135009369000886330) (lf 51133398229021) (lf 51133398229021)) (node (lf 1024123) (lf 124807186710576) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 1135002772669693998) (lf 7231970443788607258660) (lf 14563877015)) (node (lf 13624729795) (lf 9150368781461153497132) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 1035945568885194830) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 7969633027961332547596) (lf 3326229) (lf 3326229))) (node (node (lf 10625756950164750401552) (lf 136347495530501) (lf 999902477678002236) (lf 10625756950164750401552)) (node (lf 100344827939109294114947084) (lf 9371981911925203976236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 614443) (lf 9298276029010826690656) (lf 614443) (lf 614443)) (node (lf 3342661) (lf 8191201122429109239820) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335897) (lf 3441023) (lf 828743699055116308) (lf 335897)) (node (lf 90671650296583557193433100) (lf 1117019159478976517) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 9076798002144061472918) (lf 119852807864372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131061) (lf 1130493677161185312) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940559) (lf 963864887183458348) (lf 8117414153830718210074) (lf 14026940559)) (node (lf 16711622809) (lf 123151745384476) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701903) (lf 8486511182484352008250) (lf 69825498701903) (lf 69825498701903)) (node (lf 1139548161054572732) (lf 1022438074040942648) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550627467) (lf 125353251864628) (lf 999890383049981990) (lf 12550627467)) (node (lf 98531217821735768226848774) (lf 7896044227642150830124) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229124) (lf 1144039658134208590) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244321) (lf 6124994649384040972300) (lf 3244321) (lf 3244321))) (node (node (lf 55528894275619) (lf 136347495546885) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535523155985) (lf 837765193437495342) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941613) (lf 1022405085738827788) (lf 1941613) (lf 1941613)) (node (lf 3342673) (lf 7969660050658608447502) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384601) (lf 94567060045852) (lf 1044916484390240276) (lf 1384601)) (node (lf 34637904994319) (lf 94561490010140) (lf 34637904994319) (lf 34637904994319)) (node (lf 16711950553) (lf 1117012562409111604) (lf 16711950553) (lf 16711950553)) (node (lf 8523800663) (lf 747687706351681572) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 1135001672419213317) (lf 990879885126139936) (lf 14161207443)) (node (lf 1126002723126591642) (lf 1117010363385823260) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690051153) (lf 123151745400908) (lf 53332690051153) (lf 53332690051153)) (node (lf 211114689232992) (lf 138003608223806) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 51129505521685) (lf 963872583764852794) (lf 846777889042399280) (lf 51129505521685)) (node (lf 5973352521) (lf 1144008871808434220) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 9298167937122211463254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522863) (lf 6051252709085342334988) (lf 3522863) (lf 3522863))) (node (node (lf 6912598055) (lf 1035945568885194757) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 1008901980485697582) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 1130485979371716622) (lf 7449927727) (lf 7449927727)) (node (lf 3318163) (lf 6936714440123032567822) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3424613) (lf 7969741115451901263886) (lf 155655)) (node (lf 1035920284480454790) (lf 1135024762902249558) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832787653) (lf 8265105211006091182126) (lf 14832787653) (lf 14832787653)) (node (lf 2089199) (lf 124804099719182) (lf 2089199) (lf 2089199))) (node (node (lf 1006739467) (lf 9060122652) (lf 8117261029244364079126) (lf 1006739467)) (node (lf 130853629149350) (lf 981879282806915100) (lf 130853629149350) (lf 130853629149350)) (node (lf 9150593986187843141784) (lf 1117015860944044084) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114800375) (lf 137999715647524) (lf 17114800375) (lf 17114800375))) (node (node (lf 29139004465171) (lf 1144008871808172039) (lf 891800691847708704) (lf 29139004465171)) (node (lf 33539064438813) (lf 1035947767908483100) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338129) (lf 1008923970718318668) (lf 6510338129) (lf 6510338129)) (node (lf 3293443) (lf 1022438074846249028) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 1008908577555300357) (lf 1044936275599491120) (lf 51129237020685)) (node (lf 14564270279) (lf 1035922479140945964) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 9298194958719975735382) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 7674566187574735667212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3457387) (lf 675621312126959636) (lf 1597587)) (node (lf 15637749927) (lf 1144034161180262490) (lf 15637749927) (lf 15637749927)) (node (lf 52232775721043) (lf 9298185929530488422446) (lf 52232775721043) (lf 52232775721043)) (node (lf 958515) (lf 1044959918052671508) (lf 958515) (lf 958515))) (node (node (lf 81000833945388945089052676) (lf 123154228576284) (lf 936831191234363414) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 1116988373152940060) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 1026922976333365306) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775325369) (lf 137999849865254) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214797335) (lf 1008901980485435399) (lf 8191102056431446442020) (lf 2214797335)) (node (lf 12685090977) (lf 1135043453861691420) (lf 12685090977) (lf 12685090977)) (node (lf 123710025113761) (lf 1135032458745249868) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162383) (lf 1044959922616074328) (lf 3162383) (lf 3162383))) (node (node (lf 122056529363094) (lf 117656670355532) (lf 990900775847247920) (lf 122056529363094)) (node (lf 119860392116362) (lf 8412724198492798189612) (lf 119860392116362) (lf 119860392116362)) (node (lf 9150634525732254580904) (lf 9371981937213971415130) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391803) (lf 828739301008605196) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3219847) (lf 720657308400746516) (lf 1171591)) (node (lf 12550758563) (lf 1144037459715145824) (lf 12550758563) (lf 12550758563)) (node (lf 122610110881943) (lf 1135009369000722484) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 1044959918186889238) (lf 2023635) (lf 2023635))) (node (node (lf 2214731791) (lf 139647037456412) (lf 747682204699901978) (lf 2214731791)) (node (lf 3422871575) (lf 963872580610506780) (lf 3422871575) (lf 3422871575)) (node (lf 68725718491165) (lf 8486466146488078221370) (lf 68725718491165) (lf 68725718491165)) (node (lf 2089211) (lf 124807857881136) (lf 2089211) (lf 2089211))) (node (node (lf 14563942553) (lf 102258474123269) (lf 990882084149510180) (lf 14563942553)) (node (lf 11953832472922519257092) (lf 94563234906156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859747) (lf 1026940568519524430) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 6124985642184786214924) (lf 3293463) (lf 3293463))) (node (node (lf 15100813465) (lf 139646903238732) (lf 972886377069330494) (lf 15100813465)) (node (lf 52232238784527) (lf 95662612316206) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941707) (lf 9298276031209849946212) (lf 1941707) (lf 1941707)) (node (lf 3375437) (lf 999876089398935564) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187975) (lf 3309953) (lf 990873288056373268) (lf 1187975)) (node (lf 103915460010125) (lf 1144040757645852677) (lf 103915460010125) (lf 103915460010125)) (node (lf 12691900407449987498056) (lf 138546787237940) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712114405) (lf 1130506871300915232) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 1008900880973791237) (lf 8191345245313766752282) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 139646433067036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12913288357932669026382) (lf 9150611983537613340730) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 8523604031) (lf 1022431477239513148) (lf 8523604031) (lf 8523604031))) (node (node (lf 18143888236557) (lf 136348368306228) (lf 7969822193439333613606) (lf 18143888236557)) (node (lf 8486466154191170060422) (lf 9150422824656682041388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1144050653250650190) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 6051225687487578062860) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 139646433083397) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 9150422825756193669166) (lf 1728595) (lf 1728595)) (node (lf 8389500973) (lf 1130506869958737932) (lf 8389500973) (lf 8389500973)) (node (lf 3227993) (lf 8117243010447808053262) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 78069486714894) (lf 1138821)) (node (lf 2751782949) (lf 1008926169741606917) (lf 2751782949) (lf 2751782949)) (node (lf 16443449541) (lf 8265123225404600696878) (lf 16443449541) (lf 16443449541)) (node (lf 17114718383) (lf 1130525561790906382) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 5100503045) (lf 7969714098252183502870) (lf 9597722763)) (node (lf 1071952929991475342) (lf 1116987273641295900) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 52232909905995) (lf 1135032458745249844) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114783959) (lf 1130522264732368932) (lf 17114783959) (lf 17114783959))) (node (node (lf 10182836929063844724740) (lf 837765197128482862) (lf 999887084515213344) (lf 10182836929063844724740)) (node (lf 68723570810925) (lf 1026943867054456860) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 1008926169741606988) (lf 53332555735073) (lf 53332555735073)) (node (lf 3547567) (lf 1022438074980466758) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736230924) (lf 1026922978548154426) (lf 936852081955274800) (lf 85837127663781805736230924)) (node (lf 15638012101) (lf 8043744281021662281772) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757233557544) (lf 9372081014206750490710) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424565) (lf 8560009903114404757516) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3482023) (lf 693635709696950292) (lf 172037)) (node (lf 1400875) (lf 1035951066443415557) (lf 1400875) (lf 1400875)) (node (lf 52232641470535) (lf 9371981913024715604014) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007667) (lf 124804636475414) (lf 1007667) (lf 1007667))) (node (node (lf 94567463469188) (lf 125353386082332) (lf 6125039693076896153626) (lf 94567463469188)) (node (lf 31339638464533) (lf 5100699676) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224362949183415074970) (lf 1144016568389828666) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904835801273) (lf 1022435873809694758) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3825410069) (lf 1026916381612605486) (lf 936838887815643172) (lf 3825410069)) (node (lf 1507488) (lf 6862972516317008347180) (lf 1507488) (lf 1507488)) (node (lf 123709622460577) (lf 1144040757645852748) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293455) (lf 6051171644292049518604) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 119855827861580) (lf 972878680487870520) (lf 1318945)) (node (lf 51132727140421) (lf 9371954890327439704108) (lf 51132727140421) (lf 51132727140421)) (node (lf 893003) (lf 8486529217773582450784) (lf 893003) (lf 893003)) (node (lf 3522875) (lf 972854491231944716) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139269) (lf 3441021) (lf 8191075026037589147668) (lf 139269)) (node (lf 26941055131685) (lf 1117018060839911524) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609976631447) (lf 119852807847988) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 1022420479841370138) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 837764092583575557) (lf 84666556481562) (lf 3288473613)) (node (lf 11437512784544167936022) (lf 1035930175722176540) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 138553499295962) (lf 8265123232001670463546) (lf 138553499295962) (lf 138553499295962)) (node (lf 8389566557) (lf 124809468690480) (lf 8389566557) (lf 8389566557))) (node (node (lf 32437539397651) (lf 117656670355508) (lf 8191237164420267802660) (lf 32437539397651)) (node (lf 15369576645) (lf 1026915279751774252) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076773038304280612) (lf 1144034160575987790) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375389) (lf 666609714825691148) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 119852807864325) (lf 999917870841004094) (lf 11476967587)) (node (lf 100949364644900102929465414) (lf 1008901980485484590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958091) (lf 9372063008604333998182) (lf 1958091) (lf 1958091)) (node (lf 3490125) (lf 7969930265536739541004) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187973) (lf 117656804573189) (lf 846758097967349780) (lf 1187973)) (node (lf 1062952877763674252) (lf 1135043454465704056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103972048137830297584074776) (lf 1035945568885194804) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007269) (lf 1022431475360464928) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 1026915279751708677) (lf 747685502295261216) (lf 5570224147)) (node (lf 103916399648939) (lf 126450682937372) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101321431) (lf 9298194943326812946490) (lf 15101321431) (lf 15101321431)) (node (lf 140204511707358) (lf 138001997414462) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 33537051025429) (lf 139646432870405) (lf 882796790993633318) (lf 33537051025429)) (node (lf 4899528773) (lf 963864884029259820) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 8486484176279750525014) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 6936669403027247153164) (lf 3440941) (lf 3440941))) (node (node (lf 125905692598437) (lf 981902372551442437) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107586579) (lf 963865983540887598) (lf 6107586579) (lf 6107586579)) (node (lf 1941677) (lf 1022431474018287628) (lf 1941677) (lf 1941677)) (node (lf 3359067) (lf 8117261024846317568014) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3506535) (lf 8117396132835138928654) (lf 1138823)) (node (lf 3288670245) (lf 1026940570734198874) (lf 3288670245) (lf 3288670245)) (node (lf 16443482261) (lf 9298140893534214635566) (lf 16443482261) (lf 16443482261)) (node (lf 15973843176) (lf 1022407285298987028) (lf 15973843176) (lf 15973843176))) (node (node (lf 10403045515) (lf 9060335644) (lf 738672806421889046) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 837765192095219740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584816600607743361050) (lf 1144040757645852724) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66528306077785) (lf 1044959919126413348) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10256777027746147745798) (lf 95666571952174) (lf 8117459193125526880288) (lf 10256777027746147745798)) (node (lf 16980091067) (lf 1144037459110920220) (lf 16980091067) (lf 16980091067)) (node (lf 6510288929) (lf 1135026961187029068) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 1044959921408114758) (lf 3227913) (lf 3227913))) (node (node (lf 10805764239) (lf 1116994971095728186) (lf 1044938474622779440) (lf 10805764239)) (node (lf 8560262142083443769540) (lf 9298122878036193493036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 9298167939321234718810) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 738667308863750156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 3473779) (lf 7674539170375017906196) (lf 1220741)) (node (lf 3959775267) (lf 1117015861816655968) (lf 3959775267) (lf 3959775267)) (node (lf 103367511432038939215151174) (lf 102259682132020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 124804636590102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961593089371192508422) (lf 136347495137285) (lf 7674566195271317061658) (lf 9961593089371192508422)) (node (lf 93091568025198314593337364) (lf 123151745187868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057755) (lf 1026922976333381690) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531562716496056) (lf 1044959919260631078) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10268893333) (lf 1116988374025961518) (lf 7674674287159932289060) (lf 10268893333)) (node (lf 97322144410151951708749891) (lf 8264925065921484406828) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1013431976446263456) (lf 981902372551442510) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227925) (lf 6936615359831718608908) (lf 3227925) (lf 3227925))) (node (node (lf 1297089471455658008) (lf 125353251864652) (lf 8191345261806441168952) (lf 1297089471455658008)) (node (lf 100344827939109294114947140) (lf 9371972904725949218860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909355) (lf 9150621011627589025888) (lf 909355) (lf 909355)) (node (lf 3178821) (lf 8117396131735627300876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204817) (lf 3359103) (lf 738671706910261268) (lf 204817)) (node (lf 33538393350157) (lf 1144039658134208517) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191327264458147414166) (lf 138546787221556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 1022438072027676698) (lf 2007157) (lf 2007157))) (node (node (lf 5436219409) (lf 94566926090284) (lf 828746997992718362) (lf 5436219409)) (node (lf 8120639541) (lf 5235114012) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701915) (lf 9298140900131284402234) (lf 69825498701915) (lf 69825498701915)) (node (lf 139104127525053) (lf 1022424879901212728) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404368996933625331722) (lf 123151745187845) (lf 936839987327270950) (lf 10404368996933625331722)) (node (lf 56630687948871) (lf 1144008871808237612) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644037) (lf 1135030259721961550) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522845) (lf 8191020978444014092300) (lf 3522845) (lf 3522845))) (node (node (lf 12013887651) (lf 125351037091845) (lf 8560289158177139441734) (lf 12013887651)) (node (lf 1712209) (lf 1135002771930906670) (lf 1712209) (lf 1712209)) (node (lf 2056363) (lf 1022398488668962828) (lf 2056363) (lf 2056363)) (node (lf 3440975) (lf 6124985643284297842702) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253521) (lf 139647037456389) (lf 972858889278570516) (lf 1253521)) (node (lf 26941189349391) (lf 1144052852743716988) (lf 26941189349391) (lf 26941189349391)) (node (lf 16711885015) (lf 1008926169741606964) (lf 16711885015) (lf 16711885015)) (node (lf 8121147479) (lf 1130524463487221792) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1035922481221517356) (lf 87965091364896) (lf 14161191059)) (node (lf 1126003273486450842) (lf 981902372551442460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17114587351) (lf 9372080998813587701818) (lf 17114587351) (lf 17114587351)) (node (lf 8523817057) (lf 124809334456382) (lf 8523817057) (lf 8523817057))) (node (node (lf 51131384569883) (lf 102263507484730) (lf 1044926379994890278) (lf 51131384569883)) (node (lf 5436416069) (lf 1035922479140929580) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 8412724221582542372950) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 8117261023746805940236) (lf 3408175) (lf 3408175))) (node (node (lf 1026915284114751620) (lf 1008923973335646294) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728659) (lf 1144009971320061998) (lf 1728659) (lf 1728659)) (node (lf 1957999) (lf 1130524462145044492) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 7969714093854136991758) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 999877188910563342) (lf 1204363)) (node (lf 7046832169) (lf 1135026961187028997) (lf 7046832169) (lf 7046832169)) (node (lf 1098997070428668052) (lf 9150593962542034059310) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 15839592656) (lf 124804502372372) (lf 15839592656) (lf 15839592656))) (node (node (lf 1155085) (lf 119852807454725) (lf 846759197344661526) (lf 1155085)) (node (lf 434227) (lf 981880382318559260) (lf 434227) (lf 434227)) (node (lf 122610379350171) (lf 102259816497210) (lf 122610379350171) (lf 122610379350171)) (node (lf 66527500640313) (lf 1130504672680280102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 981880382318559237) (lf 6789149506826970382372) (lf 14429642899)) (node (lf 4228341807) (lf 1144039658134208540) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 1135030259721961548) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195149) (lf 1044959922079203408) (lf 3195149) (lf 3195149))) (node (node (lf 14966546583) (lf 1144016568860000314) (lf 118753161887792) (lf 14966546583)) (node (lf 6107537483) (lf 8486484153190006341676) (lf 6107537483) (lf 6107537483)) (node (lf 15638241481) (lf 9298185953719744233562) (lf 15638241481) (lf 15638241481)) (node (lf 3178809) (lf 8117306059743079727116) (lf 3178809) (lf 3178809)))) (node (node (node (lf 122887) (lf 3375481) (lf 8559982885914686996500) (lf 122887)) (node (lf 11611234467) (lf 1135030260326170720) (lf 11611234467) (lf 11611234467)) (node (lf 119311441748167) (lf 1008908577555300404) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007251) (lf 1022435872735952918) (lf 2007251) (lf 2007251))) (node (node (lf 11745222795) (lf 138547391594524) (lf 8560009910810986151962) (lf 11745222795)) (node (lf 4228325415) (lf 138546787024924) (lf 4228325415) (lf 4228325415)) (node (lf 68725718605853) (lf 1144016568389845050) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040507) (lf 138001326243888) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 1144009971319816197) (lf 8191201135623248773156) (lf 10805780629)) (node (lf 14161600707) (lf 9297942734051098345516) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 1117010363385823310) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 8117206980551277395980) (lf 3162391) (lf 3162391))) (node (node (lf 1319065) (lf 136348368306252) (lf 8560226102284798001212) (lf 1319065)) (node (lf 100344827939107644646129676) (lf 9298276000423524368428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 9372063005305799114848) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162439) (lf 882782497342472204) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598041) (lf 3473791) (lf 846758097833033748) (lf 598041)) (node (lf 90673421238059478307651620) (lf 1117019160351539302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798001593970114710) (lf 123151745400884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 1022408385615937568) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 963864887317676076) (lf 936833390257618970) (lf 10805715085)) (node (lf 136351858360472) (lf 125351037075484) (lf 136351858360472) (lf 136351858360472)) (node (lf 52232909938767) (lf 9150593969139103825978) (lf 52232909938767) (lf 52232909938767)) (node (lf 1139548160517701820) (lf 1130525564609478712) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14698111115) (lf 125353386082356) (lf 1044926379994775590) (lf 14698111115)) (node (lf 127008023060679) (lf 8043618180232095678508) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229092) (lf 1117019159478976590) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277089) (lf 675616913140924428) (lf 3277089) (lf 3277089))) (node (node (lf 29140078370853) (lf 136348368306254) (lf 29140078370853) (lf 29140078370853)) (node (lf 101553310987325458780586000) (lf 7896044228741662457902) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389501029) (lf 1130491476795719692) (lf 8389501029) (lf 8389501029)) (node (lf 3424599) (lf 8117234003248553295886) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646745) (lf 95666437472284) (lf 7305793440084505690132) (lf 1646745)) (node (lf 34637770711055) (lf 837764092583575580) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101272217) (lf 1135026961187029044) (lf 15101272217) (lf 15101272217)) (node (lf 1040503) (lf 1022418281489170468) (lf 1040503) (lf 1040503))) (node (node (lf 12013756563) (lf 1135001673023848492) (lf 999887084515098656) (lf 12013756563)) (node (lf 1548349) (lf 1135024762163740700) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 136347495546956) (lf 6510338141) (lf 6510338141)) (node (lf 211114555015264) (lf 127558583386174) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 33537319477261) (lf 963872583899070522) (lf 101159230963760) (lf 33537319477261)) (node (lf 7047094345) (lf 963864884029276204) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 9371954913417183887446) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178801) (lf 6125039685380314759180) (lf 3178801) (lf 3178801))) (node (node (lf 127005338443943) (lf 1117010364258517078) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698569923) (lf 1116988373153202222) (lf 14698569923) (lf 14698569923)) (node (lf 8523735119) (lf 1022405085873045518) (lf 8523735119) (lf 8523735119)) (node (lf 3375457) (lf 738668408375377934) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548875) (lf 3457381) (lf 8117315068041846112270) (lf 548875)) (node (lf 1035923583082487942) (lf 1144031962022789206) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832836805) (lf 9150548926545760272430) (lf 14832836805) (lf 14832836805)) (node (lf 1958063) (lf 137998239252494) (lf 1958063) (lf 1958063))) (node (node (lf 1812045835) (lf 102258473926661) (lf 6125039690877872898070) (lf 1812045835)) (node (lf 1071952929991475342) (lf 1008900880973791260) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1794139) (lf 1135030259721961524) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 1022424878559035428) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 1144008872412823596) (lf 936836688792502304) (lf 29139004497941)) (node (lf 68723570860077) (lf 1117012562409111580) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 1117010363385823308) (lf 53332689952801) (lf 53332689952801)) (node (lf 3416479) (lf 1022439174357893188) (lf 3416479) (lf 3416479))) (node (node (lf 51131384569869) (lf 1008908580038639674) (lf 103358254252080) (lf 51131384569869)) (node (lf 15638012103) (lf 1116987273641574444) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 9371981935014948159574) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326257) (lf 7969714092754625363980) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597603) (lf 3506539) (lf 7969669061156398088212) (lf 1597603)) (node (lf 12416524453) (lf 1026943867054456837) (lf 12416524453) (lf 12416524453)) (node (lf 52232775721031) (lf 9371972905825460846638) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 1022405086409916438) (lf 974947) (lf 974947))) (node (node (lf 774698310208405636) (lf 123154362794012) (lf 990874387568115734) (lf 774698310208405636)) (node (lf 102266595197074) (lf 1135002771930857500) (lf 102266595197074) (lf 102266595197074)) (node (lf 9224371956933029675210) (lf 1035930175722324026) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 1022424878693253158) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3825410071) (lf 1008901983103090734) (lf 828752495148138532) (lf 3825410071)) (node (lf 12617973920) (lf 1144050653250650140) (lf 12617973920) (lf 12617973920)) (node (lf 123709890961617) (lf 1144039658134208588) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211535) (lf 1130525567025397852) (lf 3211535) (lf 3211535))) (node (node (lf 122056529363086) (lf 119852807847941) (lf 882806686598283320) (lf 122056529363086)) (node (lf 51132458688581) (lf 8486511174787770613804) (lf 51132458688581) (lf 51132458688581)) (node (lf 909421) (lf 9298276025712291807322) (lf 909421) (lf 909421)) (node (lf 3440955) (lf 846753699786522636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3375485) (lf 7674566191972782178324) (lf 1237127)) (node (lf 12550758539) (lf 1035953265466703877) (lf 12550758539) (lf 12550758539)) (node (lf 135804250415303) (lf 1144016568389681204) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 1022405086678351898) (lf 2023603) (lf 2023603))) (node (node (lf 3288473615) (lf 783720902088310828) (lf 8117315074638915878938) (lf 3288473615)) (node (lf 4228177943) (lf 981886979388424220) (lf 4228177943) (lf 4228177943)) (node (lf 15101305051) (lf 9150548933142830039098) (lf 15101305051) (lf 15101305051)) (node (lf 2056411) (lf 124808529051696) (lf 2056411) (lf 2056411))) (node (node (lf 14564139161) (lf 102263507337268) (lf 999889283538468900) (lf 14564139161)) (node (lf 11953940559313576148996) (lf 963864884029063212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 1035947767908483150) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 666609713886167052) (lf 3326231) (lf 3326231))) (node (node (lf 15100813457) (lf 117653516173317) (lf 999907975236206654) (lf 15100813457)) (node (lf 52232104534087) (lf 95662746533934) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941675) (lf 9372063007504822370404) (lf 1941675) (lf 1941675)) (node (lf 3391821) (lf 1044912086343729164) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1253511) (lf 3342721) (lf 999880487445331988) (lf 1253511)) (node (lf 130303739076749) (lf 1144040758115811430) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691792317210438467608) (lf 139646433083444) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2040053) (lf 124805307678752) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 1008900883457245228) (lf 6125057710773940551712) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 117653516173340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025195735) (lf 9298185936127558189114) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457101795695841518534718) (lf 1022435875286089788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 33537319477275) (lf 138546787024901) (lf 8560118003799113007142) (lf 33537319477275)) (node (lf 1035945575462789254) (lf 9297996777246626889772) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 57731273252903) (lf 1144052852273938510) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 6125012663782550487052) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 139646903238734) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107619411) (lf 9297996778346138517550) (lf 6107619411) (lf 6107619411)) (node (lf 7315497005) (lf 124803965501452) (lf 7315497005) (lf 7315497005)) (node (lf 3277145) (lf 6125012664882062114830) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 990869989521489934) (lf 1204357)) (node (lf 3288670247) (lf 1008926172224684122) (lf 3288670247) (lf 3288670247)) (node (lf 16443449493) (lf 8412697177994545545262) (lf 16443449493) (lf 16443449493)) (node (lf 16040927441) (lf 1044959917650018318) (lf 16040927441) (lf 16040927441))) (node (node (lf 10403029131) (lf 8926101532) (lf 6125057705276382412822) (lf 10403029131)) (node (lf 26941189365777) (lf 1135001672419213340) (lf 26941189365777) (lf 26941189365777)) (node (lf 104576584825608357357961290) (lf 1144039658134208564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 1022438072698765348) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931263069331460) (lf 837765197262700590) (lf 1044923081460006944) (lf 10182836931263069331460)) (node (lf 68723570810909) (lf 1035951066443415580) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321697) (lf 1026940568519524428) (lf 6510321697) (lf 6510321697)) (node (lf 3383707) (lf 1130524466037358662) (lf 3383707) (lf 3383707))) (node (node (lf 10805797015) (lf 1026922978682372154) (lf 972880879511109680) (lf 10805797015)) (node (lf 14564335817) (lf 8265105209906579554348) (lf 14564335817) (lf 14564335817)) (node (lf 15638257893) (lf 8412724223781565628506) (lf 15638257893) (lf 15638257893)) (node (lf 3473717) (lf 6125057699778824273932) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303109) (lf 3359091) (lf 6789095454835348815892) (lf 303109)) (node (lf 3154485291) (lf 1035951068523839584) (lf 3154485291) (lf 3154485291)) (node (lf 52232641470487) (lf 9298276001523035996206) (lf 52232641470487) (lf 52232641470487)) (node (lf 811091) (lf 137998776008726) (lf 811091) (lf 811091))) (node (node (lf 94567664820356) (lf 126450682527749) (lf 720660605996105754) (lf 94567664820356)) (node (lf 33538661720085) (lf 5234917404) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 963872580610670650) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933528) (lf 1130522264866586662) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5972893717) (lf 1035923578652311557) (lf 990882084149395492) (lf 5972893717)) (node (lf 12617973920) (lf 783720898263105580) (lf 12617973920) (lf 12617973920)) (node (lf 8302034753247350751392) (lf 1135043453861691468) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326223) (lf 6124958620587021942796) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777233) (lf 123151745384453) (lf 990893079265787960) (lf 53328528777233)) (node (lf 44535388872717) (lf 8486529189186280128556) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 9150612004428334268512) (lf 892971) (lf 892971)) (node (lf 3350935) (lf 990868890009862156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204805) (lf 3473789) (lf 8560009907512451268628) (lf 204805)) (node (lf 26941055131661) (lf 1135032458745249797) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804653068487) (lf 123151745384500) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 1130506870898262042) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 837764097616855084) (lf 972862187813339162) (lf 5435957261)) (node (lf 1515577) (lf 1116994970222805020) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 8412697184591615311930) (lf 1826911) (lf 1826911)) (node (lf 8389369917) (lf 138003608223792) (lf 8389369917) (lf 8389369917))) (node (node (lf 32437539397643) (lf 119852807651333) (lf 828753594659766310) (lf 32437539397643)) (node (lf 1026930679425286276) (lf 1035922479140732972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598382910851810972958756) (lf 1026943867054456910) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440925) (lf 7674512144379207122956) (lf 3440925) (lf 3440925))) (node (node (lf 12013838499) (lf 119855693643854) (lf 999920069864292414) (lf 12013838499)) (node (lf 100949364644900102929465358) (lf 1026916379263402030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958059) (lf 9372081023002843512934) (lf 1958059) (lf 1958059)) (node (lf 3539277) (lf 8191291194421656813580) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1253509) (lf 125353386082309) (lf 882786895388983316) (lf 1253509)) (node (lf 8707709974640019669132) (lf 1135043454599921784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12691900407449987383320) (lf 1117010363385823284) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023543) (lf 1022435873407041568) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1026915281966759980) (lf 747685503234785312) (lf 10134659219)) (node (lf 103916399648923) (lf 136347495546908) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114603743) (lf 9371981919621785370682) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678942) (lf 124808529051710) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 51129237069845) (lf 139646903238708) (lf 936839987327385638) (lf 51129237069845)) (node (lf 5436416071) (lf 981879282807177260) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 9150566962934502342742) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 693631312589963276) (lf 3457325) (lf 3457325))) (node (node (lf 774711505958748292) (lf 981902375437156438) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1761491) (lf 981880382318805038) (lf 1761491) (lf 1761491)) (node (lf 16980484325) (lf 972854491970469900) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 6125039686479826386958) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 8191183109130111352846) (lf 1204359)) (node (lf 3825541157) (lf 1026940570868416602) (lf 3825541157) (lf 3825541157)) (node (lf 1098999269854691524) (lf 9371927869829187059758) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 130857723298000) (lf 1022408384810631188) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 11476885643) (lf 117653515763717) (lf 7674593214670058078230) (lf 11476885643)) (node (lf 1369121227842846736) (lf 95662612267036) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 104576584825607806998102042) (lf 1135043453861691444) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121032793) (lf 124805710217254) (lf 8121032793) (lf 8121032793))) (node (node (lf 10268893331) (lf 963865983540641797) (lf 8191246169420499304480) (lf 10268893331)) (node (lf 139100906021037) (lf 1035953265466703900) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510223393) (lf 1144034160575987788) (lf 6510223393) (lf 6510223393)) (node (lf 3260681) (lf 1022435876628267088) (lf 3260681) (lf 3260681))) (node (node (lf 14966595735) (lf 1135009369000722437) (lf 107756703432752) (lf 14966595735)) (node (lf 1663051) (lf 9371909854331165917228) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 9371954915616207143002) (lf 15638257833) (lf 15638257833)) (node (lf 3473719) (lf 7231862344203410636812) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1351813) (lf 3506547) (lf 7969687075554907602964) (lf 1351813)) (node (lf 3959775243) (lf 1117015860944044039) (lf 3959775243) (lf 3959775243)) (node (lf 103367511432038939215151126) (lf 102259816349748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 1022424877619511318) (lf 2023669) (lf 2023669))) (node (node (lf 9961593105863934074886) (lf 136348368306204) (lf 7969714100451206758426) (lf 9961593105863934074886)) (node (lf 93091568007182266614972436) (lf 125351036878876) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332555816989) (lf 1035930175722340410) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121530463204868280) (lf 124806918242352) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805780631) (lf 1135002771930857477) (lf 8117396144929766834212) (lf 10805780631)) (node (lf 13356277955) (lf 8412499018511429255212) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 1008923970718318670) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277077) (lf 639588117061419020) (lf 3277077) (lf 3277077))) (node (node (lf 1297089471455658000) (lf 126450682920965) (lf 8560280143281303289912) (lf 1297089471455658000)) (node (lf 100344237589254090412032012) (lf 9150620983040286703660) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 811083) (lf 9298194964217533874272) (lf 811083) (lf 811083)) (node (lf 3195205) (lf 846753699920838668) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335889) (lf 3383707) (lf 747678906165018644) (lf 335889)) (node (lf 33538124849165) (lf 1144039658604183652) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061571222) (lf 139646433067060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389599349) (lf 1130524463084568602) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956877) (lf 94563234840581) (lf 8117396139432208695322) (lf 9731956877)) (node (lf 11511308765289616048152) (lf 117653516156956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690001999) (lf 9371927876426256826426) (lf 53332690001999) (lf 53332690001999)) (node (lf 1139548161054703836) (lf 1022425979412856888) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550627475) (lf 123154228576308) (lf 972868784883105830) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 837764093791649836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644005) (lf 1144037459110920270) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178785) (lf 8559955859918876213260) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 125353251864654) (lf 8191345275000580702288) (lf 8338730055520019054755)) (node (lf 44535523156041) (lf 1144009971319865390) (lf 44535523156041) (lf 44535523156041)) (node (lf 1663147) (lf 1022399588180606988) (lf 1663147) (lf 1663147)) (node (lf 3457359) (lf 666610813397794830) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384593) (lf 94560953008133) (lf 990873288056487956) (lf 1384593)) (node (lf 34637904994343) (lf 1144052852877934716) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564384921) (lf 1026940568519524404) (lf 14564384921) (lf 14564384921)) (node (lf 991351) (lf 1130525562998865952) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 1035922481355735084) (lf 936836688792387616) (lf 10403111059)) (node (lf 1126003273486385306) (lf 1008923970718318620) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1144037465621479638) (lf 117653516173388) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8389599329) (lf 138003473989694) (lf 8389599329) (lf 8389599329))) (node (node (lf 18143888187405) (lf 102263507501114) (lf 8560181054193896308774) (lf 18143888187405)) (node (lf 5973286981) (lf 1116987273641558060) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 8486511197877514797142) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440943) (lf 8191048000041778364428) (lf 3440943) (lf 3440943))) (node (node (lf 1026915284316102788) (lf 1026938369496236037) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14698602707) (lf 963865983540903982) (lf 14698602707) (lf 14698602707)) (node (lf 8523735143) (lf 1022439170599796748) (lf 8523735143) (lf 8523735143)) (node (lf 3539291) (lf 8560009904213916385294) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335435) (lf 3359083) (lf 1044913185855356942) (lf 1335435)) (node (lf 7046897705) (lf 1135026961791287386) (lf 7046897705) (lf 7046897705)) (node (lf 1098999269451923604) (lf 9298167915131978907694) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974965) (lf 1022424877485293588) (lf 974965) (lf 974965))) (node (node (lf 24740957921293) (lf 119855693643804) (lf 82467533226006) (lf 24740957921293)) (node (lf 3959857203) (lf 1008901980485435420) (lf 3959857203) (lf 3959857203)) (node (lf 121510733439131) (lf 963872580610654266) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643491687329514818043960) (lf 1022420480646676518) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 963853893275631750) (lf 981880385204600878) (lf 6936723459416915230756) (lf 963853893275631750)) (node (lf 8523341883) (lf 1117019159478976540) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212065) (lf 1144037459110920268) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244301) (lf 1130524467245318232) (lf 3244301) (lf 3244301))) (node (node (lf 14966546575) (lf 1144016568994218042) (lf 120952453578800) (lf 14966546575)) (node (lf 6107553867) (lf 9150566939844758159404) (lf 6107553867) (lf 6107553867)) (node (lf 15638241449) (lf 9371972930014716657754) (lf 15638241449) (lf 15638241449)) (node (lf 3277113) (lf 8191093036038052151308) (lf 3277113) (lf 3277113)))) (node (node (node (lf 188423) (lf 3424633) (lf 6125039689778361270292) (lf 188423)) (node (lf 12550774955) (lf 1144037459110920197) (lf 12550774955) (lf 12550774955)) (node (lf 119311441748119) (lf 1026922976333217844) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 1022438071759241238) (lf 2007219) (lf 2007219))) (node (node (lf 783705509597364358) (lf 138547525812252) (lf 6125057707475405668378) (lf 783705509597364358)) (node (lf 4228325399) (lf 139646432870428) (lf 4228325399) (lf 4228325399)) (node (lf 68725987057741) (lf 8043744288718243676218) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007707) (lf 15234220080) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 1144009971790233646) (lf 8560136017098110894116) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 9371729710346070769708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 1135024762163740750) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 5682263784414951669772) (lf 3211543) (lf 3211543))) (node (node (lf 1319057) (lf 138546787221509) (lf 8560262131081817030716) (lf 1319057)) (node (lf 100344827939109294114897932) (lf 9372062976718496792620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958125) (lf 9372081019704308629600) (lf 1958125) (lf 1958125)) (node (lf 3227975) (lf 936825693676224524) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598057) (lf 3506559) (lf 81368021598228) (lf 598057)) (node (lf 90673421238059478307651596) (lf 1135033558256893957) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1777753) (lf 125351037091892) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 124805307564064) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940557) (lf 981879282806915077) (lf 990876586591371290) (lf 14026940557)) (node (lf 1531963) (lf 126450682920988) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 9298167921729048674362) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 1044959920468590648) (lf 2089087) (lf 2089087))) (node (node (lf 14698373275) (lf 126450682724357) (lf 6936804525309719674918) (lf 14698373275)) (node (lf 127008023044291) (lf 8264979109117012951084) (lf 127008023044291) (lf 127008023044291)) (node (lf 8707908163813707907236) (lf 1135033558256894030) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293473) (lf 675616914080448524) (lf 3293473) (lf 3293473))) (node (node (lf 55528894308389) (lf 138546787237893) (lf 55528894308389) (lf 55528894308389)) (node (lf 15101206729) (lf 8043618181331607306286) (lf 15101206729) (lf 15101206729)) (node (lf 7315693645) (lf 124803965386764) (lf 7315693645) (lf 7315693645)) (node (lf 3490135) (lf 8191020979543525720078) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646761) (lf 95666571690012) (lf 8560172037099036901396) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 94563100622876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16711885001) (lf 1144034160575987764) (lf 16711885001) (lf 16711885001)) (node (lf 7986798679) (lf 1022420480512458788) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 1135001673158066220) (lf 1044923081459892256) (lf 14161240211)) (node (lf 33539064504365) (lf 1144031961552699420) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051105) (lf 138546787237964) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195139) (lf 1022425980218163268) (lf 3195139) (lf 3195139))) (node (node (lf 51129505521677) (lf 981886979388424197) (lf 936849882931986480) (lf 51129505521677)) (node (lf 7047159881) (lf 981879282807193644) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 9298185951520720978006) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211569) (lf 720652909414711308) (lf 3211569) (lf 3211569))) (node (node (lf 127005338427555) (lf 1117010364392734806) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698569875) (lf 1135002771931119662) (lf 14698569875) (lf 14698569875)) (node (lf 8523735087) (lf 1022408384407977998) (lf 8523735087) (lf 8523735087)) (node (lf 3473761) (lf 8191093037137563779086) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p34685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2450b86f3145611e429685211d5e39da967c1ad14b20cb291bc5cb0c31285e50b8a1501013abe26f84e11a7128ae5148a2b010129667938e2325a208ac2d085930d5a0b6c96786c70d7217542e586c90c3229643798eaf246e4b5c1428a15131a2924495831f046607ec96c4eaf8baa172c364806507c2036c96f82891d82381c1038c1904f23a9252cc6c50baa172c52c92c907c2036c6d982890a2a081c6138e0b1de609f475752cf85b64b442d0822b1e4e388c36285d50b961b241928e690c324b3c67492c901b60c741448c26a59f39a436386c90de61b9473b92df07c214749678e75142a12e44da52df863e336296ed2bd0f1d4b6e7008e9904f63a9296cc6790bee26d44eb85e3073a1dd296bc5cb0baa0a1404092cf008a24b496acec11d4a09e470352d3a3f61e4a967c6c505b64b243649227259e263c190892c8e2f018438b87e6a5a3172c30a52cf8baa172c92280812597011414652c994ae29640404f278b963bee2cd86149ca3036c0404e239c461b1c6ce86c919ce2c6c0a986c51b920c7c7284e5788ea115a3fac67b09be0f9c24887f510021eac42f82e70b6a1b9a711ce571c461b1c6ce86c51b923bec2708d589c47395c71185cb032639a4793851d0c313c9e36386c51b6214547798ef788ea13da72bc6c919ce1b1418f8dc89c471b1c6ce86c919ce2c6c0a986c51b9217542e58e231b62135425b8f271cae3bdc1908c25033e0a22711c6c71b3a1b246738b1b02a629443628dc90baa172c69284bb1cae4b246fa8e23012a4b2c77b52cd89c234fa965c321258e3092711c6c70d9205840788e2302ee39d40c98f270dca3bda964c08f0c320f8405452c78c0e0a22210c2e7258a125a20cc4190c7a1082916c6c524594b163d687b10fed4b0e362868b0c121ba2930c6c724c1497e361925ea53f4a7c37447dd90821f728efc3f123bd4b0640087d8a4571b040a984bb24554afe3d887ac8f2f1e5c95ec82d10254aee27791eea4d316f493487a8a5730c6c19552658d820c7c93252b7a426211a95ac3e709a2123a3e8c8570fa149b629e926ca567174432684aca5630d542b452af8982179c050920ea55b0e34040474990861d22955c75d25531c5c03051e58d92175c122824723c94a9e410884b0fa51e863fd87a0886f0f9c21b52a588e214c2951c1c306554a8636486eca53f191c179529d86520cac0f6814305b91b7626586dca537181c30c46dd862a1b7293dc8250b791b7636486dd0db6171c93d52798c0e0a12424c6c90ca20a8c1529279095d0bee36484a90ca20bea383c70710914a660508fd285ef1b2412182f6a52f090c2ec52958c7e194420d47ed90ae1fb2376c6050dd94a4e335841a87eb17ac36c43f387e60fd401452918d921bba947c6c905f5116e364815f24e5115622d864508a94a3629e856ca5170894110855ca4e317ac9385289877649743e2862f0e1f1c3c40f85bca50f13b429a52858da216f44238857103d4a0e3e688010ee14a062c78614a4ff1b2417b527d8d921b6493dc63f05e51c2e38587f48fdf212c3f75279874200a2908d2110fdd49de937885aa4eb150c2a28028a4e70fdc27884ae8f9720b43e552718d9219ac18a86d8a4b3090c144477ba4b221523bac53d0b7a20843838775101e2164140856d07961b9a384c53d0f4a1ea438387090eea203c41282810ada0f242de470d8e1a1dea3bbc77724df210440851f1a3e216f2936c3550ad949ae2de87f324d320b441252678b9e172c1795209a4121b9a932c2a105c5498e11982a105d5498633584c90dad497e265866b0dad497624783bb0fda215c3e2525b8fda496642b88468ef320b43bc52578402182c10252558092080430592388e2f20ac38b5253866e0d8a928c0370442072c0f9524f8e6649364228758a4970fdc254511981ea03cc32951138876110c3295111a222444c1b79118a2230dc41bd9110a49300d409f8080a47f15d41c3923ea48f051c1c9924484cf083c10a90e6815700cc13380aaa47f012491f52458092088c040524381e20442920c0f1027e044291fc205004e0d9291ec04b070e0202053c033014d1d8e4228762a46b012491a5239844248e291dc325230d48e602481cb040948de0248223246b08140088080a467001c001800100c20d5c38887bd90861ef2918c6c50d0a48b2917c6bb0f461eac387870b108e1fd424884930c4616b4368522d8c1a1ba2902c6c1073a054c902870f0f461fb4915c2e90c661252902c74d0f8a48140c452298d8617bc33486d8a44f0b6416d8080a44b488c36888470e1e1e8c41782e30b7218d2911c5a90b5e18d41719221906621043d3521f82be483290ec4c7243711ec29852198eda1f2490bd1f90b760ef290ac15902ba00a2909c8570f4548463838858a41f0f641cc83baa3c7478c257520d8d9208fc18982f6a3f3179c8fc520b8be60c641365209a3fa0b9a8fac53b0cc217848fa52078d920c5436c85c705e5481628b83baa4071b0c2f9866b06321b62900c53f0ab547fe3a0883b0e5147f642c91fb90961e928fcc0a104c147de14f82e2a3eb07842a851f38b7a21648f8c84b104147be36286eca3db0a8417451eb854608128f4c85710a9479e385885ea3cb12b48f1c3fd07fe00a28f0c33b06d1477e26484a6a3bb135c1cc83550799476e11982311675) (ReplayFast.packedGroup 6 0xf24408c1e112d10f2633c85fd0d7a0c8c0fd8ff922460f243ba455b8a7e156a325c033006e09c417e896904d61af4116823f13320c84373829f10b247ec1714639902221043ea455b8cca166c2ad427584ea263c91b80350072192c31c884300da0f8a499c47508a524b641688069237240c37988e6922b25bc3798956908711ec20e48218bee15a238ac83b0e2a01823c9c8051082213239ec139010109d613a92368d9f120435946b98fc21906421873c8bab4af43f945cb909620c431a4275925a1e4c9688593131e09d435c88210b9601242ea8045050e1b24320899312660c7496a46418c96011c320804b08b2172c02485d5008a0a1c36286c9122a246c4a1890f063e1b3a48dc049008a07ec96d46cf9de61b3c776491580921b143648a0b12fa3a0448d48218c8218e491386b28fcb06cc96687408e671f8c38ec8450e651b3e2e580450baa0a1c023842b06aa38bc6fd8e2b04f2245235cc98f125a4b443c9827507aa164c2d1858300ca030406f80e107c2036c34986410c721acc167865d0bba151c29d864b0baa1b2435c84b10d9e106c20b810306820d3c929854b004e20144038841105a1f243c7871d1ce239846ee850b03e6396c13588208e3b040c36782cf0d921a4c287871d19461f94627471d8d8e12e42628d430e3a0e641dc472d8972347a38ec71d1d9604cc39692cf03751c7608182cf0baa1b2438e813303e609ac746882184a62d2c5af87e5853e0ad238ec02b03761d643ad884510761c743f2872d1c16021405181f304a63a32396c6c70d8a11a4237842306e21cb235cc65d0bba14ec35c864b0c72208478f84171cea37d409985150682494c2a58f0f100a0dc4420846f109a1f94368883b02fa0aea410c6c709991cb627b8a591e2512365aa830316d1120e673871285771d6c0dd42758b26168c356827501be0f8406d84750182019436386c509ee0d9c52c8df91dba3b3c7898e0d010a086c02182bb04e609e41038eb285770a5c3c287fb0e5a02ca13ac6ad0b26168c2c185d50b9609d4241852108f224ec91e8047008a012414382bb091a38bc7218dfb1c7609e41e58914891b0aec410848d05823b72246c433091920861608ed8891b1b1c36289cb141613844f842bb809201140238e011c563aac75984330796272a13ac65d0bba14ec36286b90baa172c23a84810102011c02280491d4a0a1c73b8eaf0bf61a040fd856b1c023a7474c8e2b101e204413d82750576212c42088211062216c2de863507ce12343738a0a9d5f29a43798a309d4b1b1c3628a110de6289273bc9430de6249a734c0e7022929663628a591c0f381c26884d309aa3502703ce071aae13746be4e0789be138469b4a598d8e1b1452c8d9714c7350c2718d6894b31b1c36287a5145735cc26b8d4c8f4b136426d8d348f274b442d1898f0b9618643c987a49337493438e493b890623fe1f080808f4b190431c86b30f4a17542e58ec1065a05140708081008a01241448e071d4a09e449d47a58f4a3abc040814506591e4e2e58619131e1e4c3d285d50b9623fc14480db244d23fe36286c911fe33d44b5c32317cd23fe18f831d18651e9636286c914ee0c7c4cd4793a5a21ab42e586190b26168c2c1892d0a8e263c2ea82db0f261e949139245008a298c1438a2b12751e962e586190baa037c07083e101b609ac9288ec1050a3bcc7528e691c0e145413c8c1e8f27151c0fb87a5010203843c947a591fe29644b547938a8e07dc29d86c50d72192c320808101be0f843d283671cee1e4c0898f2314b2326c7428c929e472ee47428bc09cef1b1c3628e7714b22e845e084e1171139de36386c5193631f42708c648f4b192c3208e7702261e4c26784531e4d1e4e16786c50d721b2479187a514b2326c64986790f251e963648c4519be078474685151cb51e4e15082310d8a1ae416587930f36212c3d887a510c20b8c17f8c9b0bee1b9a791cb6717722f0433e82a10bee1b9c165885b1d2721043ca4e778d8e1b14325864125c6116427b8e931d9e3c8c73b8df904a614545d552e38c96190426784571e4d4b8633092df908220cc31a478b90961e2a96cc83b0fc91c964218724a59f1f94966c83b0eb53c9e36386c51d4236ac6b384dd1b193a8675092cd1ae13a8626f84e31a953a1633c85f708b2115c26783510dce49dc2b44e81864228aa711d2bd0f51339e422871c94b307847424a53860e0c0c4654a2b83f63a92496c5cb1df6263c2e5892d0b4618524c7c6410b9618e42d0861312bb0e3c357492d9456388c52c85d50b961b2430c86150b261ab4529892d12ba037c136898f1e4e30fa4c7c303259d25764ae9227131a0c0c4ad495d931e0c0c4ae492d8baa172c67392351d423a040228a4b050e07ec4964e818c9618e4913924900721072673c0e10655294e1ea86c70d8a1ae42ea86c91b9236746738a5114a6370404085f701be0f84646826d1b6235646928bb303ee13541cf84b30bce08c417f8e812512094c75e52d781c20202515ca591c4618e432086b10b4616842e5861925ae28ac0d6832ea5af2944529808101c20cba967cc8d06122ada711ca591c453c9e1868b609c470b6c32086390d6605141974a598c8218e452c86b309024b3c52c8f271c46172c30c8a2b8c72190435885a10b461acc5158eaf81c20cb2515c6c70d8a)) (q (ReplayFast.packedGroup 6 0x197429d85e50d7625bc533829d0d0207842a68ec1100a215c42087a3105e21348f686350da2052c24583e5096212b451148078cba14ec2f286070d76251c4c8899d03c219e42fb829d0a9a3b044bb880710ae20b4406881f10aa1e3c410856b0b7a0acc1e382bd0dcd396e2f286bb0cba396c48a8df58462078414f8df51d81396e787899c906701cc038806d00de018c32585931db2160c9188e2f07921aec46588f5119e240c32f853d053e19e42fb831f1cb6213c4268847105a210442b88131066215441086350dce0d4421683e5099e246c46d84790d12114a72dc0390ab623bc2ee86bb0da2396c48d4ed98c0e090c91a8284945f231c18e88ce8adb14f42fd86811e25018e13a83c90ada3aac4c780631216251c4b78233122a1db442388570f4649923b6c0390ab6256c32e85dd0d763b62031c275131e0f242b68eab0d7600e42ad865f0eda1794031892b131a295c1908e990de61e8c76e8a2880c70f2413a856d1d561db44c78063002201c40f08201145e243449f831f1e3d28be779822f1d0207842f2865f0d7600dc89081fb14ce264437992651dda28ba78fc24b006e0c6c89c476d931e15b435d80390ab61db4495898d11de295c6ee83210bfe39ec2c18e9914921ea429e8679105a3c7a3b6c65f131e15b435d803300c6004401b80710a76177414e82011d021db4463890d127e24c46ee826b063e17dc2c1822d05c61e8c3d48857105a200c42388250a961b442de83a712211db62b6876d1de70c74191899c8edb018c038801104023a042ee865f0ada1aec01980370ed91e560e1832c8edb1db43ca8ddd04d6160c1168f231de617fc33e899112ea25dc0fd83990ee93c8e2ff867d0a761aec7878e990f521bcc4168a2f1e3f204c789c1fb0ad53c3e37989869de73a64776c7a31dbb215c4238ed99cb61b42755c033006e0bf41388a53128e0c344674e5b896220e601a80391d551e5632f86bb0072156c01a88c7119e23bc74c85dd0f46215c42387948edb00e42ad8a571206377473d85830eda299a2b6c06300e200441008e81006e00cc76780390ab6263c2b68839061a242c4b78961064607ec89082571f4120e601a8037118e240c46588f5064607ec89082af20ad15b60318071002208040198037007215b476c867d1072242c4ad89610bfe08bc191853b03f645b48908fa10a92094c2b5877704fd20e60318071002208040198037107224ac524832303f644847d0825322a520e62f281e1053a197c33e806300e20044100806f001e00dc72d832310720acc15e82bf211e1b94379811f224a13b449148398a761aec01a80390f221ec442988390da218d425883e50cce107a72dc03722421bcc76e81fb1246396c43e4edd945e396c4584ed9806a00cc01b893f12de295c53381e103f6448488f90511f1e23040b58177217e439c0c78325211e0afc88e456d8d7600d40198037118e240c46588ef11ea17fc191867d0cbe17740fd91211f42415c2b686d1030a21e272dc1c31cb537e629d88030f1215341598583059e1ac23cac6d1123612c4755456d853a14ec427884d105a210440987950ada15ac16483510b0615241568df89d0315047404ecf847e09aa765c83120613b0629d88030a9a160c30a4eb3a266424c160911e9d5f1e3c3b7c82d0edd3aae23d84189d4b05ac7234e9da15e41040b58f7e9d3308cc8fb4e8da15a3df40b5903e9d03164c34389ca9cf7164c73bc6030c2939c633386b09cb700d401980371cb538361f384df09211f5e41687d6906320447c0816b216120460b181771ed91db62ee853b0cbe1aec4ce876d127e08cc14f82e30f46215c40188470a961b441d389c48edb267449f8233053e0b8c2fd9268879300e42ad8a510a760f242c1859314c21db42e985c912d219844088e2f246223f453a85e103c219e42fb854d1006215c406856b03f20a12408c76d0792164c5308063002200dc0388939040638340fd8e788edb0f242c98a610b0600e42ad8a511062181c71788fd246229d440889690bee19e435e85e10a7619842a68803100a201c42b8841105a1e8c406876d0f1e15ac0fc8285045a090c4cc829f05fe39c2418c3c90b2629842c180390ab6294429d8063002200dc03882751272080c2fd8e0d0d0207ec73d856b101a203c42b884b100620c42c98a610d02160c01c855b14a214ec01a8033001e004401b89690cc20a742a686350bc20f9447e826b0cce107411f86a11ceb0a9c3294e7185d2098415c816b117939863608233063a0b8a72dd05521d605dc7ca4e43856638ee403882d0f1d38be0198037047609aa715c80510821db2706c9690792164c53085fb0b0600e42ad8a510a7600cc01b81e111fa09ac138822d047e0bf44cc86c1053e1a040fd831d0ad6388c1714e0b8b9e1862700c7790f5137ee910863487930f242e486148907120c0304df9806a00e482c907d0ace41fa6fac8570f460b8a6eec033006e18542e7826a8793199c1e44a59806e00e488e91670a9245824e5c6030af50f2613a83c914ea263e342897d8c0a1ba21e4c9e10792136c2718a3d14061a2423c86ae87930f24325c6070c290f262fe8939079219f432543c98072156c5288063002201c447e83c914c21a1c30182010af50f26038806300221594101807300260d8c2f08939045e003403680bf006e) (ReplayFast.packedGroup 6 0x72c2ae52d5866e0d82968c7df0c694b361128200a56b1a1437552b3861e1b42958c3450f5e018241ec80110794a9e3858634a46f17bc91b529f8d1a1baa8f3c39923cd4a2e22f869ea51311d4357525788f6495a942c28905160904102527b886a1f743f85273827e0442931c24305e549769258492a4b707846fc52578cce1aba92ad1190221494e389924d8f0a0a5a925d25b0da1490e10f8211103d49063208702a47f19b490052378cd2480291ac4b3073a20a2915c4b323ed48a630691eea44b0f6441b52238d1a48b2910c31524511b6e33586daa4131f5c3f9520587ce12e48fbc39d091d47b62c183510ad147ae26384a6a3cf1aec11983092509478e33186b0a3c30e7c24751df8e261e1414c51dd8bba1b42791c23305d53b3e3ea87dd08693b0611788269d330cdc1b24e858e16123a6fcc6611bf11dd630087749cd31af474247098c021c22706c6bf251124ee25d920488431b0421048678d7e4972432c6bb2449215e29f8ec090970f7c49d4845873a48aa3fac6c10fe9210636391e28b5716ac911483f8cfe4ac241dc6c5253d20de2fc91dc903f14f479148138d8e204a408c17b103d05e60bc8810906b1b0474c482f807e39a2410c53d104109c62f68270905b17b4767482b8d7a3832414c6bf2569206618e926285cf1b04173454b8a76152a084c02d021115a629e856883cb00bc0f241e7805e079a0f1c02f03c50d160188344868f00c41a340a38056028a052c02b0149045601f8114821b00b408640b3807a02ca05ac03d016902de01e80b6821f00b4087434980620d220f4c02f03d1042e016810a901b1b048f6435980860d621abc04306ad0d6e021835a8ad714f42b547c790961f1a3b4c8570ed1200642b880c801720ac00547b990561ee23b2c82b0ec91c8641587208f0720ac3c1472b90561caa3e0c82b0f811c0641d87008f7f20ec40c474190761d0239ac83b0e691ec641d87be8f371ec43cd47918f621e423b9c7b10ee51d563d887548fbf20043ef47cd90021f323a9c8010ea5209e416927a866b210419a4805908220fa3c6c8410f191eee42088048f5f1ebc3dd481d8f5e20723f5c7af0fd51f6e3d787da8ff71ebc43347c38f5e1f0a11cc7fb0471206e3fd881a8f0b1fec3c247678ff61d9a411c7fb10c91bfe42286fe8f6f21143db4635906e18d23d9c8350c691da641786348b7b20a42de471b904e16f238cc8230b790cd63d9833484731da411c40618e360182389c71900c11c4638980608e071c44030400b8e06002a382c70500151c06380800a8dff1bfc00551cb864217fc35e8153046648223d6c7ad0f62458643086e685c71b0417142eb8d820baa172c6c105c90ba636082e88da31aec36846e78d7a1b9a249c6bf0925125e35f8496891f1afc24744918d7e124224ac6bf0929153629d854c8a9f14ec2a745518a76154219dc04b0675263e362898e92fb1b144be49cb8a82272a13ac6c304e9449611d92c68ddb1b1437643f58d860fd2891c22124a944760249256a21714fc94551058096494a873c6c724e542fe363924aa15f00d492050ad844a48fa849c035248502ae06f80aa8403012410042038092080a102c04904090826024820886cb012c1b2436980960da21b1c04b06c50d86025836086cf012c1b3508f80964782375c6c50dd51ba636286e88ddf1b1437742078092081a0f8c03703e141fe02491ea89571b1c25544a98d8e12a2257c6c7095d129e36384a6895b1b1c256507d8d8e477a36dc6c30db502b601980ac815300cc05441d78a8a075a19fc543067d044601a8110817f011405f45818a82160208fc047023d02be01980ae8abb14fc2ae45618a7e15822bfc5410afd15f62a0857c8af715042bd45798a8215e20f7c03703dd07de01b81f683e700dc0f941f5806e07d21a7c039069d0bce36482f285eb1b2417a42f98d920be22afc53f0abd158e29f85628db31b0c36c46d78d861b5a76cc6bb1db1156e2f4855a9c5f17b471750718d8e4aca82cd2a70b79414636286850dd13fe615f91749f1f0d942a1833d0ca53df6329810101350fe61fc83fb0051026e2e985d1013649d2793d15122f60b0484e4f238bee15aa3ecc6bd0bfa0f3c37391e70fb13c7e11d80db01be0a1c91c826a86770cec1b14f138c76190c3574f0f808a01241434ef38cca3bb62cd86ae9dbb17840f0825c9db31afc35e8daa9d8315142e981f304d53aae29d853d1b81396e1cc83d9079d1b3e33386ce9beb19e433d8d8493af275c26d84d91a7d275e6aa84e31af525de34484570c7a1aca42ac6890cce11d435948438bfe17dc615483387de107235bc66710851ad635a86370d6d20967e1907702ee442a40fc16302ee3dd2409c66707e2194a403c80702f605fc7aa4807a10605dc7e947a39f0641140c2910a8edb3f6483983c320e1122e80e91cb0786471a1e4d1051fe60f0c88343c78cce11fc357406380e601c4036806f0792018c32585931db23aac13a807300e201b403780630c96164c76c858324620f2435d80390ab620cc2f2848b131a292452b8231063e1a04932853d0bee1ea43d6882d0f62204c4128861104216f437383c713ad122e036807100de192c2c98073246a181c76c858324620a1411685d7100e122c3d1831f24ca396c3d6876d0f62214a3d1c65d0bca1aec18f8df48917))) (q (q (ReplayFast.packedGroup 6 0x594710913d1ca9391e7238ddb02d205ec6ec913d1ba9391e0bf8173030a391c89e8e12a80f1c549f6540581be0f8aa01c5a10c252576321863b07222572a00c15d02b249d2790c22703e53c4633085490565298e36f8e0714c539067888f21085639029ffc0f127fb023c93a53fb8c761b5a9fcc7f7257e0b929fbc39f09254fd626f84d519814fce65f84d919991c5e38b8466a7e316fc2e38288a7df17c4900537382764dca9f6c75b03714fae11182048aef15d42bb86aea7d3072c0f7516ba2d609ec13e9150a2d745ac13b900b033e464a8b5d16b033e40029a9c3e726a52f3e32f865d179d4f9e0f99251045215ea9f1c2a3048a0bca9ecc13d02214f4e2c092cd0af14f462b18229240144f60a090929f773eec89e825323254f3e023804503554f060af88419092057c420928e9093194442448418bae0914123884090fb4f649508aa927a22a7c9e1887d27be2a9a43ed3c115364f6423d93d327862a9c30f887d10fe4f9c1f083df244e4f9454c86b5038a160c2c98531065e2a8c25882fd0bf220fc9e786d0a7834f6443e887f27822a9c9ee8aa927a21bc454f8aa508f24f8c9f3c535038a071c9f285a10c354f9691380810b461ad29f1c87d10fe0f841ef922710a94f5e2e685c50c314f069ec93c127864f5a9f0c22703ed4f7e3788aa4a7b34f7c55493d915364f442768a9ea7bf4f6454d93dd8d1a25f29ecc4cf27b22aa427784f3153e2a7454c93dd24ce2a9a9eec3e7096a47843f887dd07ce263c9618aa515460d549a953d9a7ae133c2748a9d27b24a8a9edc19306554f669e18aa70c3e0bf454b9315a40a12e498a53d7a7a22a7a30ec31507e9186e30e85bf0c354f562cd85e90c394f4e9e18aa70bc62a5a41fc53d107d4f4637a86f3154a2a9c18a84a38cc60fd224cc6510932128c8f2928ea79f20044234849895e0e8c42453cd87ee114a15dc71505754f2e88c9272a7930e641e6445b88b6057c2eb928ea78f023c93f53c5954e4f0e2f5925ea7834a7c55453bf8b1e180c30947b3904e1eca9ddc29d0ed1187e30f93baa2170e341a7461fa2162a9c2f7861f24be2a7a9dec7d70799187e30f8aa72217197c549461f8c3e2aa488585bf0bde2a8432c90511549442e8858aa50cb62a4a885ca9324c22a7454c8a970c3e2aa434286611542188c269922b0fe61f5c8858a9b08ea3bca885c61f15521a1432a86611542442c54b92251545187e30f86f51549187e30f93bb95421984549461f8de62a9c54b861f0c4619542f786d724c22a7426a922b0e16217c2ad84071de6191c3438aa30bee1b9c18f920715294ee611882e2a76f08c453c53b5839608029d9c3a1069d4ec62ac841ca75f0d4419f479b8ada07ec40b879b05994eb62d1806301014eae07c80fb27531a9c3508652a74f05cc9b353a58046007408c83f8a747047c9d0c0fb01f2194a397c7c30e5d1ec606480a50e3e1ec41e18356848309040ffc1ff273f182c142539d81ce04329cdc2a3048a0be29ccc5f10ab94e5e09c822305b94e5601580cf0e0515be2b78362a72715c422383648c23032c015803f01ce1c4438e93928c1f184430785d8a72705dc085539181d2058c085537f871a4dfa9c7c5270c310a56389878505294e361a287af0e4510062008652a71701d42425389870e0d9a9c3c6370c8a106a9c2c14509094e0e1b98714a703121433386870ca5100e201840d0ca54dfe2a9834e8e6b1cd4394537d81fa194a9bdc02506c14de6073810aa6ef08a4011911926eb155c0f953738892047a9b8c66d0c22158a9b7c6ad05b94db6074816b02151fe639587f888a311441b0536b811e02a29b4c58f06c54d9e04280b5014a339c3935365828e0cb29b1c6ad06594d860758155022a1d043a5535f81224d7606f80a8a6b7089c0f85359897212f456d52ad80724ab29abc3f708ad4d5626f91caa6a719d423084d108694d4604480b4a69f1c4c40dc81b0b190fe61fc8456a69b04040144e9987023a629a5c1c903c54d263e987c7255d4d1e050818ca68b037405747058e3a1cfa11cc2390e094d0e2ff86e6a6831e3415a533f8e0e4c3a41bc3d9255e20dc3e887c4a67b090c9168647251d4cee121928ea6730e741de53378b9e4a3a99ac5f326670c6436c533183c219842a6532f853a4b7a996c5bb05d54cae31586e6a6530c0c41a532786264bca97dc66b0db1499e18a926725f61b62339c67325bd4c962d786d0a64708ec144532183c20aca98fc39f0c020f4a980c30902a64c022bfc6650afd4c762db848ea61f197c2f2930ea637160c2b65319811a00a2971c66525c51fd60a987f4a567197c95953178bc61b4298ac5e324954c4e347857aa6231a040fd856d0f2f1e5c164530f861a1b42986c53d0d024b7a760c6011d814c2e3b48846a5574aac0d85309859e2152983c7150e514c1619b841ca6070a841725301a45e0b9297fc223040d4bf62c1855ca5f716fc2e3883aa4cf18dc31f92670dd14be61f7841aa5ef0a7c17452f584620b9a979c23f05e54bc604880a68aff1a1c2bf507da0fa171493052ef8d164bb630486eea5d70d4421a52db8b061aba885c5ef0b221b5c3578407240115fe2c885790afe16fc305910b25b60802974c3f1082d4b9e0e781eea5cb036c14452e38d0e164435786b108be0b6421a83510af215fc2df911d25b7) (ReplayFast.packedGroup 6 0x4eaca4494598896527a2abc0232951045e030909d002e003c2ab9459231a0e4408b8080a953010c020918b294e4542a2cc061213a03dc865905d01a6493c8c7813b07265162927c0d302c604ac072924e8aaf4174030909d01ee432c0b1812b068a039403c80750182155c8c69459231e493e289924ea8b34174030909d01ee432c0b1812b068a015c0728ebb1d7a4eac9519435090a010c224918a8aaf030407b90cb02c604ac02b80e501b6402c01e9434868b018484e802506d6155c8c5834523120ddc8c7939d88920d829b4c14501c251ba856c14521e6051c793c0e50226506421190ad1e4d0186030918b26d24e729d8c075289203847d383af23194da61c3802526d14e7601181f280c34174012855700c2463c9ba918927230e34a2c5377819e46329bac12301ca008c19881f30a8e0d1c3d787b4a59f039439887af8c825112030c55720ba008c1c9834523121cec03081f28e77005c00780c10be302040a38573a2f60afc8c340618a8e0cc4091803f005a015c03087af068d155e1b69189068b008c2ac81f2842f048c01f8057003a0e448c6939500b7511c7d340578aae427402b917b043e465402d838707260e348c5918f2312085c82e82d10689085e02b917b043e465410b91290422454410580231d763af42b9405b80ae45ec10f9195042e44a410891510416008c75d8ebd00b615ce9bb85730409017e0a2944880b7005c0078023003a0fcc82e805722f6087c8ca8217225208448a8820b03e64dd42ac841d040a4a8c02b917b042e44a410f91950ab246242a38017001e008c00e83f30422454402f8ebb1d7a15942ba85730b22462c329833101fa0d1c86587b50f5e1ef439d83592722108c9c290f280af015c8ca82192252008c10581ef03e617c41099151040208ec136801d040a19b402d92cf00ea02a2967c2dd0d0e1aba02dc02300ae465410c9129041607cc33693ef069a07bc2f8821322a2080411d826d002e051ca24832a80af005c0078023003a0fcc1058ebb1d7a016c82e80572316529c8a8820d22524dbc0f993752761016e09f94a90cce0b7202bc557213a082c9b7918f0856082c9b7918f002e003c011801d07e6017c02d805701ca3aec75e92cf0d26199c351846b0ca61f8c07e871d2196042c9c8949521e54b3e9b7918f05ba050c96790f28f7315642d243458662017c02d8345273a151c39b87b9068d0d16215805f00b64e7439887370e761ef43dc87eb08ce11ac3498344a95304fc88c86a305b94dbe0a3936ea94f15d410252cf8a2a4b3c0dc54a58a26528e8c6838306c10d1602f820b06620d5c1ac83450aca0f642d28391231952160b59484a9430e1c1b2549f828e0e4ca4ed2a30909525e34b846aa7df07bc9f781f2a92b05aca4d5493802e003c1c492d68aaf3af475d820b0aae45ec09c9493231e0b74349805f00b65254879949d08de140ca4b549da92a43cc077905d01ee432c02d801d0fc61c749b6949b9f4e037606e80a8a933109ca4bc1972325155e10580231d763af41088217043e45448949195040a15cc2ab93a0a92b03bc82e80f72196058c02d805703621d6438e9390a9270b7435294918d564e82a47c0dd014d52361d7948b81523e9aa44c02326ea4e823fcc20522a1139606483c509f6122405a87f909c9521e06783af0149521604380a48fcb04943f28114a90708ac040548187e212b2a3fc3b1075e4644a3ec407231151ee06180b4a8f3166c2f48614a8ef145c0d95475811a035c054547387e212a2a38c38f0a5a12129c1c043270551be0078017010151b60e782a6a8d7003400a808087bb0dbc1e083dca8d30e3c07083e2a8cf0ce41a754658b96203c94654638222199c88c54618d121a1c1b252b180860cc4958545f845616929c8c12b2721517604880930bb1516e01681bb0eb21d6c38e8715000a042aa2cc559069d515e1e280b4a8ab09f405953e984424fa2a29c3c3016950d60169434a8a300b4097837b2869513e2f686188db7132c36d544d81ae029aa25c3ef08b9512601980dd0101511e03c80a8a88b10ac08a426381d20ab4084425b84b616bc13152cfa59e119a2abc55724a1079e10681c903cd510e1f784750cce1072382c7050215501e0689406a49f06cc927810aa5ab0e0496a544180620ddc954543f811202ca0bcc1791e7e059c7a553338be618ec999543d885639129fec09524e93866a1793fc9c2b385473e8ed1055e3862a1dc64d0c7650e61a0841ca86350c478483751e3950de157934aa86b4aa439b810aa86700dc019826e9c37021c0514e15a866386c1548e14a8670aac1568e7ea8630df41bc8f00a85f005403280a8a85b023405f4e73870a39caa15c743022950a673581631ca5509e41387a905d1509608a86b908cd508609a9420a8471c94059499b933606caa10c0ef0221507e29f85451e41507629f8541161e1614586541b803a02a2a0cc1250229505e06891dea82b02a400e81109e2f190c32685410a860d8c22c4885910a3c5aa09c2e90b761252a08c53f0a8a08a40f9540f82a65036268940b87ce1242a04c5171e014ffe036807701be215a78bce6d0a2239ba739c5410a8611041b2429584f20a52442c5150a2e3c5a440c881110a020272ac389069d391e11586149c4b00d49ff4e219d2a38941568ede9be7391c7398df302ee)) (q (ReplayFast.packedGroup 6 0x4e7205bc09f21e606bc02f919520ba015c072801d00860dcc05b918d071e0e6c1c5909d0276085ca37438b816e46341c7873b013e43cc05b918d003a41741c5839b82ee4d747d340b780ae017c8ca81af20ba00b404f90f301a64e0c3ad80b7213a03dc865816328ed02de021805f232a0dcc82e802d035e015c04f90f301a61c0c32093830e52008c417843323260e2c0b190cb033e402c8c383c3016e09cc100916a8717010c02b805f232a0dcc0d7905d005a027c95590f2813f06bc02f919520ba00b402b83e9231a0e6c8c5809f2326064c0cc90cb2016032404483c327061ca405a409f8736462c04f909d00be46541f4918d06fa05140d7905d08660f041d7838b23120cc41ab87c30e8e20ba1d7c3c1086600fc02b8017001e51240408fa7018203649ca923320161c94a29439b813e427401f805f232a0fa48c6837d028a06bc82e802d00ae005c00780251d763af41c2944901023e9c06080d9272a4aa480587250e6e02149b690cb01fe03f40e09457232507061c281450882148c9c08364813f051400b800f004a3aec75e80fb01f2027c8c58385089202041b281c12701027e02f919507d246340d7809f20b9085e0609434813f03dc865802d00ae027c0ca900b01924e0c3949350835f4174090805d0256048c097812d21e642748c7917b01ee432c0d78fa702d6021c1cd9189075e462c1988217231a0fa61c79368875f3aec75e838508920964a48949c873703e475d8ebd0716100c12cc6a50896527210bc3af271a521a0d7d05d025652ac879409f87820f0c8c980618342402a02fd05d002e06bc030812b025e43cc02f918e80c306bc2ab809f20ba00b402b80e5002e003c0308217231e0e4c12c8081293a030406b80df0846402c8c68705105e427407b84492196462c044836f260e514a12cc13b028e15cc84e4217a0ba027c2ab81af2836015c07280c101be51448c640618d26027c030912920ba015c072810b0e721e8412c918f0d5a085a12cc25923120e34012859b069d096682e809f01ca042c39b81af0aae015ca2080c12835085e8bd82ad05ad06be82e809f0aae3e9c0d78217231e04bc23180e5021618dc02b802507360fa412c943506e20cd61b0918a84b351bc8c7812f0196030c879900b026e096419a918a88c7015c072836b07224ddca1a43e988463e9c04f80e520ba06bc10b918f025e042c3988641073651bc08c811521390e6e072812f02161cdc2ab8057004a0304a2091890aaa0d3a10bc55700ae039400b800f07261a9c2069189042e4274091810b0e6219041cd8081293a0304211943506ea46349b4941921e50e6e0918057028a42b4879918b06da184210bc3930aae015c0728017001e04ec04080c1042e50d41b6918b0892527210bc0f72196021c0078393002e04ec040805d025604b4879917b26d24ec406c949f231a402c211844923160cc43d841afa0ba3aec75e81af024604bc096909d231e45ec9d59459274106be7d3809f20ba039400b800f004a042c10b80c10196033c06190f3231a402c1c893690102463c09b8335231606bc12c4335a59e427212cc017001e00941b081992749085e7d3809f01ca417408587370e421cc4320855700c244a40168057003a005c0078023004a3ae475d8ebd286a0dac10b846308be51441bb837123160fcc20d84b1035e4e84329909d01fa432ca53808722a2028c0e4825900160e6c1da87c9066a0fa408a4463a0ba027c7d382170aae039402b943506d6042c38e87590e6219048c78463231251fc203918d23224da4879850f0375118e1b580e5004a3aec75e836d06ea462c8c6939326d24e84879909d1e4e50643568423293d0d0e1b5854706860d3c8c442178aae039402b943506d6042c39b8721002e003c0128ebb1d7a029404380852196402c07b80ff01fa42743298217231e4e4c8c5836f231a036c2f8421781ca015ca1a836b02160094967918b035f15c41b1405f8726017a04fd05d005a015c072801d042e522484e8123013e43cc0b1817702f6432c7d3919101fe03f4231918f035e462c95894a506f64d748c654a5824600fc016805701ca0094954875d0e86506421194a503714ac6060936a835f00fc1b8842b288a1d0c3a392a90fd606bc2334463a1e6048c01f802d00ae039400e8ebb1d7a4ea4203918908c6462c1b680a900ea030495492a30e861214211941888c73aec75e802527261024329409fa0ba085ca44909d024600b402b8ebb1d7a52a486580ff01fa52ac7d381852322027ca3780c101c24634231918f275214a4242840928fe101c3299189088e0dd4958918a88c703848c680c1024600fc016805706f6144438b84290326464a04fd05d00c2085ca44909d29563e9c0c29191024600fc894802d00ae039401181450286463c8bd82ad021a1cdc3b2809f2696454496794a72315027e02b8025013e0284954944106f646248c6852b069e313c231859b18a552ae00e80dca9530074a4a5489802e03dc865816302d643cc7d381372891085e03c8217068a427210bc393231e04bc1c3918b06d603943d78216868b007407b90cb022f05aca454061a0ba0074030909d01ee432c08b90f3292a4174030909d2912155c08b90f3026e0d1402b80e5003a005c0079435018202041c8918d019e522aa44cebb1d7a04bc096918f22f6) (q (ReplayFast.packedGroup 6 0x4d2c0f3824b068652140538fa6816f016c84e80f901f6000c03d807f1d763af405b837106da0dcc8c79189232a4ea4206949d08964e8205bc05b213a03bc82e800300ee0d1402d909d01de417400180b722a2088c8bd82212252010c06c802d01ee432c02b82630e6e4aa407e80ff2015042e2c282d6816f02dc805804301ff036402d909d01de417407b90cb00ae03940ca90f302c650d4879800300ee0074065948a816f016c84e80ff018a43cc0cb9193079602da07fc05b213a03dc865808900860364077905d005a015c38a872928aa461a05bc04301b2016c84e80ef20ba00b407b90cb000601dc02b801d01fe0d6c2b39195045208ac894917b01fa4aa438987370ece098c05b816b1f4d03f60018077003a03f207fc05b213a010c06c80ef20ba00b4001807700ae00743de870301fb030ca4540d980b64274077905d000601ec03f8ebb1d7a04bc096918f22f609649d086ab023a527202dc32900b6108c001807f00f603648c7949d00ee005c007922681eb03fc9be40d980b6108c001807f004a10ac19a405b8652016c879923b0006088c1639150816f0ab49a5824b014d016e01f8057004a049405b90cb01fe03f4078905d005a03648c680d300b6155206cc0b7219603c482e812501ca00741cd838a816f0394a0c86410eae02dc06c918d024a06d427c800300ee01fc1f140d9807e049407294190e8602dc02b80d30fca144c286918f232251f40188375255102de0018077003a0594a45409f93360292001c0030655017e044945280b70dac1be836f232a462c75d8ebd06ea0dec8c480b7231d000e00180f501e6005c0128ebb1d7a04f402d918d00be51bca248fa7013e0df41ba837b06de46548c4918f231602de20693930ca5027e07890cb01de427406c900b010e00ac060803f00ae02dc8c583c328a6027c39491910e2a04a4205918e816f03bc84e802b007e015c0728025016e463c09483ae816f03c486580f501e6009475d8ebd0382464c1e2809f0816464204fc3b1274d017e02f918f0726016c30d405f86d6016c8c6800301de427401f80f12196015c01180250252017c8c58387070246548c48031013e108c21491930aae1c0c39281992016461ca1f827304020224a2a9150813f00c4077909d025200fc02b80e5022a1d0c3a392a90fd60f048c985010691017e00180ef213a04a402d918d01ca1ebc077909d02520dac03c803f00ae00749ca948a80b7000c09e80ef213a005c00783e901c2524c8c7808123120dac1c88383232a462c215833100be1ed402d405f80461ef410b405b8046118c1a3400380ae039400e8017001e417402f9195035e027c8c7837f016e03dc865805b023204dc001918d01c202041c1918b0086045ca1a4003823202dc07b90cb20ba0074a4a80b7023204dc02d805f232a027c8c7837f035e417402b80e5003a005c00794350216010c01e80030e6e462c805872101b202041c09189290e526a08cc05b016e03dc865805f232a027c8c7837f035e417402b90f302c604648c6851328b5046682e80b701ee432c879816300b6017c8ca809f231e0dfc0d7805701ca0aec1c49435002e003c0128043007a462c80580db06c2046404042bb80b602dc07d805f232a027c8c7837f035e417402b80e5002e003c0129435008600f48c5900b083a0e0c06d8637010211449d2836080c30314030405b8ae2462c06080b700be465404f918f06fe06bc82e80e5002e003c02d8081291204e409b917b21e61a7406282bb2016109c0d0919280b702dc00e846b00b5085e10b83588ae7065c879446b8196030c23590f28ae302dc08e80b701ee432c04f918f20ba00942b890f3249e528a2b8c0b7018204dca378383231a0324235c195201502de02f9195013e463c1bf81af20ba015c0728025213a00fc05b943508d6108c214842b2326462c2abc3610706155c8c6446b86fe1a5c15dc10b0e6611aa10bc5650ace1fe205bd09d007e017c04f918f035e417405b918b08560aec8798571042e46222b8c09f231e10ac02f919506fe06bc82e833126ea44a42a483470f6e1f8ca4b421780be465404f918f06fe06bc02b8025042e4634a498389028645ec34e834f08d6151c40d87e8842f017c8ca809f231e06bc82e837f00ae085a1a4c69708d90aee8ca918f06fe0aea05bd09d00be465404f918f06fe06bc82e8057003a02dc03c8383070246348c4948d042e10a48c983490aaf034c1e090f28693027c8c7905d007e017c8ca837f035e00b402b80230e221edc1a484638a8e15240f99128842f00fc016821721e6155c8c9850108ce118c3f0421781a6085a2abc03f005a0f042aac70308c7190441743c18192066480540b7a13a00fc02f9195013e463c1bf81af20ba00b402b8017001e4dec21182bb21e602dc0d7882f20b90aee0168057003a058c0bb839b21963e9c8c692b1042f144c38b40b78e861d1c95487eb018202040a1917b0d3a11aa04fc1af00be465482e802d00ae0394012809f21e602dc8c58385042e4634069837d0576522484e803f075f1c0c320811508460d8215dc05f232a085c8c6837d013e43cc05b918b070a06bc82e802d00ae00941b080d30892110484e91930a0e00fc15d4217a0ba027c87980b7231606bc10b909d004a00741cd838501ca0d84211838b8e0a506210bc385004a) (ReplayFast.packedGroup 6 0x17a4940549387220f8aa48d239050952363788ce0a9171b041189242a91316541f152438732490aa43c225040d116e0af84f11092116aa42c4f3278151fe2f0871a81bb023c06e547d853e0ae2a3bc2cf065951c671d82b8a8d30c041828b4aa8cb1784a30c29f05fe2e140f08a94a8b702c41465459a426200aa2bc3d50c35515630083990e1d514e1ea83cea8a317a4900544d8bda09aaa22c5ed04d94d9e29e9366a87f161499854378bee4a32a16c23305d1509e056909d012612b2a11c46b0c3142fe0af90bea83717ac36b541383b20aca85fc4f1217d461e11d85ed230d4ffe0af933aa7eb07ec946538b8d8247ec9c553c78bfe4f1a908d21123c14fce0d481a5012a02fa9e3c5fd17f54efe1cf8ec0a52f181c94b4e698c0e39a29ddc63d08b94ee629e839f26cd10860a98420a76b18ec36c519589e6057c8ca538ba716172a19ec33d06c14ec62f18d18a5fb076433492fca483490408a530b812e4c2a0c1c1831ec54eb61af93d2a75719dc9dd46098c1215e29d4c039006e158a9d3c39926d941d67e0910902ee41d20e5c1cb04d54e9629e85f9073e209a339c53d0ce5002e0058736a7431e44429539da8ba02b289bd18104a644da9cac0a11f854e4e2e8865280af0dfc02b538d82a612529c5c5b90c620b8a9abc4790d124d5a9c0c16b1f114df60af927ea6f71a1c2bc53798732209a8f3c5e30c02479a2c0c049009616029bbc5d704d54dd62f19371873a0eea04fc0870196059404f536f83160ae43c6874ea24719fc29e839f09ba0d54891871a8eef14f43bb4e75804a009c73a536d8a7a17e4413536989ce4f329b3c5f90e1d4d660b28178a697023c0b0532f8fda484ca09530b81ea0582983c7ed09294c0624a85b725bd4bb611d918ba316461c2b982688eef19fc96f456b84fe1ddc2b5457b8c121a2c2bd52d78d821fc43fb92df257e16e417552cf806e00cc13852b18cee4cba4e5c68f139549f605085e704bd49761cc83bca49f417c866816b1f51490e2f38826a4770ce41d25233873e125a8cad28f0b9e175c3778645095d434683290d102d63eba8c9c39d09294646a2e80a8a31f1da440148258b221a1c2bd47a3904a1e8c0bd817f1e99435e83590d702d63ed21afc04b06be00a28c6c5cd095d462e1369189a8ea045a8c3c26d28ea4c8a255c047008a06a217dc2fb0bae12aa8b5c15f09d221028a8c6830a7a0d5441f8635058e448e3ef8438a20b158c9e881eea1e74af49464e4b9bc242747254845873a16f441392bf0fe62112856c70b0925427604780ac87fb0ff41d084a6a01717b411f82689f1f17ac4be86370db13c9e36094269d7b0e741d684929d73177c29d81e1045e0c2c387876b23f11e5e0fd87970b0a15b2734c23b0bda1762723c39d097249724cdc2ff13353866050830b1f2502460568091278d38362f9823f24f923fe1ef88fe970b0a7c17f93b8952b19843d487a7125a1e342a686990565266e14f823105c61e9c3c688678cc207841598857859e0ca23bac6bd0ee920fe29e9464905f16849d648218a824e0240fc53d1cd1206e1ce8e0c9033012c7c747f9873a219a272c08909c91fae9fa93f28f371a043cd47e7897a4c023f2c5c110ad155e1508556821f04b4087401b8712006a09bc047026d098e096826280bf032402f47e38192515a3e1c12928891ee610694368f6f00cc70c47b58bda391a3d8c0c326cd1ebe25a93588f070c4c19544658d161192225c13b08951036114840c8efb0514a38475d84564dba3a3c52d28d11cee106934a8e6717049ff456f870e15ba398c5f9107d1c5e2f493be8e2b19e492147058cf2207a355c123105d1a9e33c88208d3b1b0440c4611818e0a5ca11877c8be321f454a45c3811a5132110c2212769035e06b942c86770e0c19d42758b8609d22b9c1cb224515c61c091048aaf08c418f82e28aab054c249450d89c2124a236d2c505d111a690886e688cb13d4976444b8896047a02ec46500ba11a2235c0df015d118e1c8937128bd11461c18366881b0e343dc43e98c062e121e0c07f00fa0804011811e876b00fc0948714875f19942ae410f855a043a1cdc0df26d50e2e356832e86b716fc2e78268803700e406f808100360d3a1a4c7830eb9025e04c80970bb10d1e33680fc868b09e453c43438de22afa19ac02703e10aee06d83e28517178c1ce84b9076904de09b92d685070a8416692d305c509661cc83b4842f4acc14e930a83cf18f432286b28383150c2a0864d0c86114c0d7c38306c5046603c938a822f0a2c2e78282821b13bc27a8d3681ff164c35a40fba4ea199c19b8653054600a207cc30105c9029e04780a681b3275c6df40b78c0615e2030c4ad0326129a02dc12326f1015e95487e708d9000e19480b70846000c03f807b00ae463ca4e805b213a3aec75e82592921015e02b837101f2462a02bc0b701b2016c84e80ef20ba015c07280fb2316010c213919301fe50d4030949921e503fe02d909d01de417407b90cb02c615ca07dc0b7084603ea07ec5e90ab902de02d909d023a02dc8c580fb800601fc9bd40f980b6427407c800300f601fc0128ebb1d7a03ec8ca837f06f2463c8c48449293a518420140fb804a016c84e805901b203bc82e80f72196000c03b805701ca0074112822904564544894917b055a043439b87210eca))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3440282b325fa1a7aa70c7a91cc1201e403911b209a06147c554a9854252a473054df8d1648b2934c23324d23982a6ec3910575536627986eca9ab0e3c1f153b784664eda2dcc7f10fee4b7c95f85b905d14bae17f8bc08c1b183495d46098d164bbc30484cf25d552fe2f793a8a93f163c2af549d80ea0f8aa4cc3d904b150962c194d2a7930c745eb529f87324162730c2a11cc113ae275929ea71708cc1715379847a08029afc337069d392e8fd87ef1c954cb62f6864a82330e3c08c83e2a60717f492152d78b1e357a952c3d9279148ae2f185dd15b948460949424a317010401f82cc8d231a4432940f982a603e2725d32d092d37862f193789b1f14ec2ef86e29397196c15947678c06513a371c6c10bfe08cc41345b1a9661e9a2a6d4d109c248421add251292a48e2005c6f50ece1bc42d88b1306b636540a9800b063e1534a568de11755153637a87670de216c4589835b1b2a34740a9800b063e19dc15087ab03ca1c2c6bd89cb17560c14371435b8dea1d9c2d886f11aaa002c37a87670b621bc45898d8f295a2eac72585ed06b6076468e831f0cee0a846f094991af6533c42e885b125a4af4749854d1b6e52749768c1e8a9b180ca4a854d0c29392e2f685d70b9a0e8c136935d289d37862f682a105d61a74116918b183d363e37a87670de216c46aa92bf10c21ea437a87670de216c468e8b1300160c7c33b82a10bfa533c6bd89cb1756363c182948b014252646f085c50b9a508a4e5cd1d0bda0d6c97681d90f4e3a4c3d492bd125a307c110949d1b6e272ca4a854d8b0615346d84d8f9a3a2c4c5d5830529160284725454d8cb2177c2a648e989d2129a2d8c00b25450d6e138835b0b611d9e00587458cd60fd22d8c26926be513a005c6f5001516ae2b88458850f08ec93c4235a92a36da0f2d2bf10c21eac38583e709be1b9c2d9849680b7115c347857080171bc42d582fd0cee23a40058c8705aa196c6aa8bab0bda0c7c02d8835183e192c94d8391224a072605d83e280b70a842fe8bab0bda0c7c36087a90f4e4afc3c68e9310c20ad415982cb0592533c0ec820d039207e435587451a3a1d9c1cc81e50a76177c413822d046609ac60f94750c0e0a1a005c6f10b560bf418f86770542363c91585b110b621643c68e9323f64c0c932822d046e08d411992a505aa196c15a82cb05924e2c01680e7007e07e496b815307d6002c02d52d7a4f23052952cc7d02a62af22d8d22b0de216ac17e831f0cee1a4c95282d50cb616c43d3930324ca20d40a5822d0b6a1b9c26792d729a2054c57852d7982a181c0e1949e8b6317b418f82a10d821e3474982b505960b241598103022607e40ec85b128c2133c37385f525ae53022d8cea10dce16c42fe92df1a960f9c69f546187de11c49c6c45508ae18dc347857108394a9663294d118f948ae17e831f098e48ac981814b0dfd48ae37885ab05fa0c7c33b82a10f4e4afc3c6886124560b5432d82b303b213a495252d784760a1ca3a826aa54b131c1f885ed28e6129c04c85d70b9a09aca2783e1015148ae2638c65299e31c40e184e92549363e2d594cc91d316ac16f824b06351cfe26a922a8dff13a4a3946e38976054c1ce938d0c5e12522d5c6f505fa0c642d586550c42196ca0d84c909964b5a2d5c2fd0dea0c64a6b93c30b5618bc96b82d5063e19dc15086c10bd619ac36b84b11b1e2e6454388e911ca2dc41f683eb07ce054c1ce82e50f4e1eac3c68e930e160ad415982cb0592124c0e4820d0dc61aac3a2873f0ece1bfc0f282370bbe21126c7c4b105aa18bc37a831f0cee0a8436082310aae1ea43d387ab257e53543c6870b10c20acc0ec8d8f29a233ec1ce85e7271a209c58685f70aba163c587538d82a608c4360839d0bce4e326c7c5570f522c046c78d0d297e17d4a458d42a5af0a8455a8b4b18ea054c1188557189e1eac25d839d0bce1c2c96b8f26a71b211496bc6e3092516ae1508677063e1bd49e194d90bd619ac36b84b10b562e645438b7102a64b5a2d5c67705fa0a8418f85ab0dea1b042ab94610f4e1eac96f86730e1616dca6e94951b224e3458754dd9b1e4e3458654d9956a31d40a994d9189d4b5e1ce92d70929536e0a99192a9b34b5c8c9c4bb2325535e2f59260a603054c9804293841e0a4aa6ac1e10bc22a52a69c5eb0c9553462fe84e10dcd527e3ca949f0349533e2fe84e30dcd533616f831aa98317fca6054cb84622e52a64c5c50b9a1852a63c30117a9531603b807505b90d76347835d08a54a2e2c1928aa9873edc1299138a98317f45ff457d8c0615f22bcc5950d1e180c1ae8578a75f0e841a093ae826b04d408f54bfa95a08c405085e70f521f2c3b791f903b218642b183d506820efaa5ec233256d52ee301868f0b1e15e21e8c3d507a152e62f68614a96f09b4a2786150722501295bc2e3256e1b42a4ac60329291ece29d87b2a96b173414354b38f1a0acaa58c5fb24d552be98e83e2a6834d0442654ad860a155aa55c14305ba1ed6113835b0f6952a60fd87a71d260b22a53c5830c954c7603b80bb250906de426884725be1fb498e41b5836a01540db54a58bd2192a8a8c5f922a1528e0ec8260a93f4e5c142548da91a337aa4ec67703f615b434c82c8a64b47ec383932505c5526e34e8e230ad952660a590e6a92f045c1129284a92b) (ReplayFast.packedGroup 6 0x364ca688d52848b0a8c122928eaa2318fc1fa5485898a346a232c46502be364a9d7c2532129119668d84651b7a499c6dd848709724eba9dfc1fb1f414ebe04891b917522c4484e84cd2729119623284e11aa511962328b10a5db0d2c20f4df183c23a0a232c14b08ca49c46dd4465812246e45d484bd08ca211c9878c8488cb1fb48f48493092216cc31486e6849b17e49364091990a02446dd865f25da0a6c1268dbd1aa6119451c8a35290a364c32f91b917520c342f295090da1119651c8a35290a364c8dc8ba91b76179435d884f109a211c9df930d0fda36d42328d792a1253ca126d2ed01220c8c60e8d531b764ebc2fe82432372364c1cf860705120a149f48d9323722ea46dd85e50d76346c26687af28ea2c4498780a1109e37c47d78f9d049a209a9d7c5fd04860a94151865123722ea42f28a39146a057c42484cf1a360e6458884c5253a0284303884f05121f2c3eb80b1017a0ef41e993af00514bb60488dbb23722ea42f286bb147228d458892ed1b2652140af93ff1b7a4a3c60e822d1a3617fc6a9929d07323ae442393671b5e543ea4a8db4a5db02446dd91b917522c4425e930f108e1fb442785e50d764bb49df8dbd0646307499d814b27c7354c286c39f0a194efe1f38d790c5e488c60e93bf1aa54bb614e80911b7646e45d48b11097a4c3c426865f0d764c346da92ed0cfa1a0c6de84651af14bb635d91b9175212f4987884d0cbe0a749868db5108e1fb42f281b7042e133c2db92ef092a36f40a5832326763072048d2671b7a02441918c1c81230c549f191b9175228e451a926305ee321431f82a502b62c44014830b1a36024405092ed0bde0d2c88252ed990a2ea46d781f503c23e4a41dc60510754a7626285e3256546e68dc8daf06264a7480551b98626543c6de921f25da46e460e52eda43e364ca878dbd25da17cc6a98dbb09c254428dccd931a362c4425d8c85064638346dd84cd061e46e2a88c23f24fe052c68d85df190a1984723830f1621543e993864712f954360478028aa1312f45885123970a32123d6c6330c520c843d68f228e331b0496195091b6a133c27993dd1b2635e46a983e70542454432a87191b76197c64247198bf20d5433f83e7073e14f43609335175208c4a868719224649bc163928caa1b4cd45d485e71a355426914831d183928ae7038a2aa31b463437755058612130c95b529f8a76177c94f8e5aaa070e1c1b1532b8a764caa3b3cb230ece2a42a41c00b19a94ece13080cd04b94cae2f08ec0a3d717f42ff8bdaa3cf08cc8e94be5863e2f928ecc5a50c35475e27091caa3a71af42fe8399104e1ea442e932b05c53f963e587509bf71af41508dfb24c933be26291e699d70e442d2446989be11a44154cdb89de1baa668c47b0cce1aca662d1e926ad32de14e878d0571329e302947898830e141b2481b845e206a5b1c39129052b3625d87f8869b2b3466d834d196e497a566c34d196e2b349308cd0959b32dc1a69505198a0f9c2688cef188211842888ceb0cc6329c5668b630ff3179c05087f899df12c4671c66b0dad32de2f5834c9883541466283e70d7e0d347f28ceb0dea19d46778f8f18820bf414e82d50cb632dca7987f125624bf429d8ce29fcb329ca828cc5246a1fb43fe87f10fba1fcc3eb839d09a2121c27c8fe50bea18146778cb709ee19ec1ec83cf086e14640588113035a06a27f2c34d0cc633b47f2947919c53f96a828cc509a20f9c1a685df0ff22b340508b63a66a2d8a676c3d50c310d36676834d19b6540c676834d19b61bdc4c78cea932312f4a79452f87e247aa1a6c34d19de12a630292ba869b329ca848991069a5414662866708f6543466883f109d2129c2548417196e2b3484793b309c613148e9838923b2475c297842b078606440c78fe4aa1b0d34671865d2a0a331426f950ba62a541e17e92a293270c8c2a64991869a338c32e9505198a131c6688ca7159a137c98a830f18810d36a828cc5069a12c42638cd1194e2b3426f85e3240a1c2c42892b318810d364c889930de233ac0e1847b0ab6166c29b834d0d6a0f849135505a7ba33bca828ced2a0e199ca84c6f119d5541ea839505aa0a4f0c66d550799da4f7467786f12a0e1a246755507aa0a336c67693dd19de13b44c889930de233ac0e184790d5e1acc29a85a305b623faa82d50519da4f7467786f519d6198c1fa933505fa2d8c6208eed19c61984344847510aa1abc1678583053a390aa82c6f327ba33ba2aec66d0ab93bb6336868908ea3bb2a81c6f319dd395e1f78e56aa03007c0118160a9ff0214059449f8ca603d424f8160a9fb17aca7dc6630dad0dd61ce85e701420eec1ba93388dff057c37f54f9827a424a90cc0a10bce4862a7bc7171b9d4a9e35f923507ce4a9aa7ac30b1c8552ce987830d03c252cc42654f387ce13748f053b9a772211aa78c14b267553be26386fea9db1ea43d587cb0e161d4c283c4c102a60e74a7384930a0e0622a75c15327ef12dc26993f6a67312ec99c54e98682040c20f54cf89ba4c52a1fc39d104d50de2f0943ea7731afc9dc52978d924a5a9abc67b299d4cc633c943689cf139c9ab4f218bc24cc2706c3171c19073e0e78f20842f197c10b40fb809603eaa73c39d09660eea721c5e12662078472154e5981230ac1aa8bfea9c70c041828b54a5fb)) (q (ReplayFast.packedGroup 6 0xd3c2e0861907c208ac32692490d6d09a613487338a821514115820505e717242e9828484d3549c35685410a8a08ac10285c10c760b6ca088e8b110a0e441348733105e3bc475f851504f2399c1798e048e6714fc613893f12861ccc04080e11cb120be16d86ad0b8218ec13e82771d12380c179c32501c2011436c882e84d314fc2a0952728221ab42a2822b040a174c32785c10c76397473c83250db20bcc13495031d3d3a2e327853f0a8236e46d98c21191207ec7518e79063a0784670932717593a2672f85151d91397675685151cb92216a9394110d5a174c327853f0b8218ec44283250db20bcc1348ee52a063a242888e8a9dcb3b9c2888ee49cb33a2c28a8e588e672f5c4a181e127ca1ccc59f55278456516ca8c55258ee60982a2ccf2128b22e12709ce131c2305dc0b28e10aa4708aca2d55218b821724309551f9bd20ec47805503891a540c64d448d891a0c341838c46aa3b537c6df551b9c5e240a752c2791cb9384e7528e1280f301e403b91689c3b3a0c76982ad1c3954662e485c10c31545e321863b0d6554562a0854308920d92a89c5832a1f17242e08614aa1312cc6d553b58b824ed2a81cdc903c22f02a6fd4df096a1cb2a6fcd97097e345aa5bcdb9096a3692a42c29f06060acaa3fc5410a86540a76ec29f0cc208c40f08edd1d5e0aca747ce8f0a923c129fec0f727f91f7e30387dea8bb29c453a86f71481516e1c89168a8a7326464785851929501e5938b1d0b0a2c8a2e7c5c70b9e18529f3c60724b14f8e6d8839d1d7139461c78e50a7370c341888880a72723041888a74a6f74cac3f9529387de4a4a9b8c0bf03454d069a086d0a653036ca4b52f7a44a18e439845a38b42168c04052f58bd61862919c59326f51f7e2f691250c3202c4a29450b87ce203c40a87ef0fbe53cc2858434a32b011c025845ca31b057c8ca86470ca24632905c0a9015e17b4a2e51b987620f143d85123853e03e2860c30525e9392e0fc945a9b7b0e7c41485d58baa09326ddc85923f608c417f92649b6b0a741f3877684ff17ec13f486590821c2c25e8153073a21926d7c231060a1afca6d85e70c5e21126c9c5e506221b426c7c22f23f1354e1cf94f324120f4a68dc6f30121079626f83e703ca392c175885919d716d43734cdd87ce48ca60ec31d1861041e3e68718812302446dd85eb020e49846c94ba987060d92048c1071b2653640484b1187e212ba0e4c29f0cbe4ada048cba9218252546d7865d012233746de81c9183a0c841198b1106120a8468d4ba99aa636f40e48c1d0bfe024466e832104662c441848db50cf22ea473081fb0f524afc946877910c20a041e586e69753024466e880f23f649920e4c607175217a4a4a864b0392525a5d4cdbd0c0e36bc6c78ba9265a4494143944f044a02eca448cea9b1f19742ee809119ba0c7c1508b11061208c468dd123256d32160ca832c839317a4325859d03924a6a126c67f049928de3639393095d28ce1cc8d8f10b916c633c86e688cb1a04a544375970a07768fe9356820f024466e84651b7646e418c8ba904620bf45888153190a0a7c17487a90ede19ac2d887cd0ea628dc51985eb0dae346c258927d014247e41ba818b031207740839406a37311943a28dba8e27054c97b44658e26024466e82a108ca2c443f384cf0dd911962328713aa1236f42d8870b0e264f8a432c5e5060e08c424a84930c4618cc37292b6877f18bc31086270c6221921dbc3bf0b5a0eda8b4c5410a7e169289cc5e309724dc2891d485162143062ee94951b5d38064278d79925a3c8251cc3070aad210618385e504621eac42884bd02a61b4431282e88e3314ec360823128fd16c668d85b11aa628e40488cdd10822ea411886c10bce0e6438c871b1b5e14f4a874a398bfa17e46de94df1b6921062d88607289e4cb41c8823b10a2346ca02920b1b76321494e8b108b6320543d5809119ba307418e9123175217b42d88dbd0c0a18542c1856d258636d22d8c09119ba307418e87ab22462ea434e814b1cc20bf442f85ff0cfa1b9c26785b11b2621042f683f7147116c60488cdd0f5616c434e4a39895e175c2e694b6908335e49ab8d528e3314ec2ef83990e351c4e0488cdd0b63054c588427f863a39840fd8e0104fd1196048871919b9091e14f93290606197c2d84091848e3214232871305ee30746da81fb2736082404891b9175221048b44a3584560b720f8c22903e1091e1238daf08ca1c4c9cd809123722ea417a927f0c8e173c9f38c8503c244e4420c30b1621091e232871305ee46e451c8a3527360bd493f863f0c8e0a942e385cf048e44149e9833700511c4e232809123722ea417e8315162236ec642865f2a2a21343c6871304864a3c14d860705120a142e193e9108252546d781e121823e540b582b890831c4c232933d1b7a090c947829b012254544268e930cfa181c14281f905920b3c19682cd02260a243288647108e47a442792bd1b6a17dc998884106a2066422e8d788e27545442391e9109a3a4c42792bd0ef2321404891b9175228dc5198c1d045e544c6de92c31b6a0a740fd85fb0ada1a0413f82c9251a08741b986fb051e0b4c4118712aa2b321418a8dbb16224a7468d484188ca024451c8a350cf61b9c26784df1082364aa89c465183a17fc0488a39146a19f437384cf1082) (q (ReplayFast.packedGroup 6 0x424157941f1d0d04de0a1951901be00cc3bf8763025e048c7818e37071e491409b8ea7044e3a1c1928ee304a21ee2722cec3005a39ac09580d128524aaa71ac3251dc538ce29f85450496094c9ad8e86876b0ed4394477f9cb23a9c3bf8e37058e3baa70ec5410a860dac70e88191c623c241b98a689c6308ac356945a90330dac321864f0c92150431d8f0306e23c5c40c4e1d8a7e150470e8f008eff1dfc7754e1d86f650c478186ad28bd1dfe7538e1d0efd38a632185c90dd11dfe7538ec3041e17243bf86430dd205343728f070342382406382969c433c1c77586430b9214e270ec2771d85385e06a8ec29883108c2a08543085210cc7818c411dfd37fe02082130e211cd6704878129fe1cd40844df186d6399c1b98c85aa2a3bfa4a0c40b1d51221604285410a861f8ca3d8f01079606bc77f481990323bfa3c0c5c90ba60a2477585410a8a08247538781058e38da3c0c0e5013a011c3c08e53013603a401a8e1e8f033bac32185c9033a1c0678385398dde1b940a6448d8a821514139827d04123a9a199c6610cbe2eca193c0c501a2380a149c5c90b823b5a134c22528b508de321863b1cb24b2a0a7c53f0a8201cc70e85a4829b15042a2814f064e0534149820527d601c450594e8829b0c9c0a7814d046e09a42e485d30c9e07e416382bd051a3ab4718819b251d0c9e770814d05be09a411b848d0b92053c2e9828906660c9c7688195057e38ca199c14d1dc25332149c14f1c6a37c475a414f8a8a14fc0a681f5046e150410482931cf2053c16f831d1da61cca149c5450a7e05340fa823704d20af473e94910a82221411b85d30c9e3b940fd928f14ce20ba0a7c5410a8a082429f814d03ea08dc13485d30c9e3a6c73c82bf1c52011c0a7928f284220bc70b82ad12dd053e3998e2103c22da20a6c23704d2193c2a08545264e37fc104814d17d23afc74d82bf190a38a20a6c2370c9e4c9c6ff87330a7e3884134831d2a2615042a2820924da504474a81db1dc230cc18185dd185a1a044a0893d0d82198412585d30a721704135809d15520cb40d681c31842130c3688217109e214449687530a9606240c68333029a053c15687011d363adc3c082929c4333a418e8c269bff08dc13485c90ba617042a085450a8637fc74b9323050a09ac05e820527d600cc014807f06c6388411b82690a8232546338df11dbe3c5415f83551c8a047463954e9846e37fc1348c471c4337c471054919da62f5a74bc5c90ba63c3a6ffc5c90ba61504a484c859d2e08dc134827b190a37fa60ecc1d19e54b2e9f586b09dc308dca7492cb063a4ccc134853f0a8215140fa8ee104121ccc7698e7d057a39e2710cedf1c420afca108e449c6b17242e98e34a9d318ec2e083150db14b2e999823704d214fc2a0854519d22da496582bd03ea311c0f08e951cf237c410452cba6663ab65b4853f19d209a42a281f51d5a311a936cedf057a3ad274ace7d1d2a0af49f58e789dfb190c31d86b10d6605042d14ee18b92174c2e082851daf4fac30a4a0b941601242e485d32596282a751c0890c21282e3278a0a812b00d42a28543012a03c40144237846e3b5c2e485d31d453b5e6f882369c3b17040314df18b82529a11bce1d1dc237c46198efd06262f5c5f48aa9046e308476b92bf10a64a745fa4ed7853a3b8417e8df10c861934327863b01f20b9460b814b09d228da11bcdf11dc23bf45eb829d15520c4c5f48e1d186614fc61385dd0cba1504616868105fa09a432185d10c9a193c2a1863b0986541436893250b6a16ec11b88470fa6203c90980f905ca305c0a590e7146e30041b48c0b099e0d549368ed71d8a0f4c1088610a96f0a84a29c231256d3bf677e8df10a7e2f5c7698e829dfb14fc2a281f49de3168ca874ed3984e078459f4e1d84d23b4c6f88e1d17ae09a432185c90ba63bc471a91e29de317242e9853f0a82514c751cefd1c6b4fac1424e1d8a8a4ccc29f81f504d2150470e94211c6a0b0475182091de24fae2a08545276b08941024ef18b82192a770cee11be2193c9da8ef124c64f269758c9b188e0c2455f52eba5d60c3c1808cf4a5d72ca41818ad29de330cc5eb830f155112362468cf525d6326a756c1e11cf937c675682731de207ec6f84ef18a8215147784ead9d5a15042a2827304123afc7514df18a8214fc6e1864f0a8a4c9c64a8bbb03ea37c2756d513054215042a2827304123ab49f582fd27161ea495e856d2792373ca5b8ea2a7934ccc9e454b78a8214fc6e1826904660a842e8864d0cba177495b84b1296e129c838819d1c6a0b0476954b784d2190c2a08cd1296d4fae1348328a79314fc2a094e91b853ab613483290a824f241398ead0a7e07ec6e1951305420bf49c587a90f4e4afc496878d10a64faca74cbbb28b232529f5c2fd0a8214fc6e186590c9a18ec9998dcf192a177436882d5056a152c25894e8a79315042a282731de308247514ee5863a3afe1a681fb17d13ab66e681fb18613aa628a8f0284d309a4a874e8b8a7e150c72a4e6786f20dfc7814e598a8215149f54e058a82150c1b14a6986c63bfa505c82f2675221653481fb128520be0ab815b24e91cce9e48c4684d3549c2d086ad0a821514115820528fe1ccc1348541008e29a44a18f1703f6282c7568e2908563aa2134d5270a7e150c2d082690b92) (ReplayFast.packedGroup 6 0x6cc04ec09d0962098c280471f8dea1bc4589471d8e22027429f85411e121c7c78287210e3a507425a8b1b0b0a2c8238ec53f0a8212dc25e8db70b0a36c2280c7af0e3a1402390c2630e3f001470f840b1e121c4434b8f028e2317242e087110e3e18540028e1f08163c0c00487210122144428a8f011cd60e440cb8f168e43001470f840b0b42508478b471f89ee0022388c09d001219342e0863b1e0a1b5c20b8ef70e211c7625b84bb1a391c4604884b5096e2c92280c7af162612cc57141b3899a3c1204ec09d1e0a133428093330365140604e8f05000a387c28087011cd6102c7819333268a37a400486430b92174c327863b0326394c0cc81711dd64a3c7048ee3064a1ba476182891daa1acc0a6827b0d362f92380c0051282387a280d333173213f46f484ff8142343227ed3330b921704a11409d813a13f45808d95098a343227ec09d06de13ee58484bf15b10dbe26084c31a29098e2e093fa83672a1429f8b030a8a2acc0fa81e11d0d02762e084b127f500262e8864d1e0e002478284a7013a394c24481b31bd205cc27e8b00836751d40028e1f284206ac04ec5d10c9a00242538f07000a387c32185c901e202746f48e25011e011c8ca81611c6e4a446208e0713e102760028e1f091a02740d980091c123c147838f012a3e13ec1e28cfa8367001470f848d1c12030c0048f051e0e098c0708e6b1d8613fc0bf88850e4e1c9467387571be206cc0988ed484c7535400481c18c9a18ec20b4009800a387c20580091e0e140c78140099e0e002404d8f0306de001470f86430c9a193c31d8263146e12340e08e08891b011404a436f8846109c0a78efe83833c1c2a08543038234dc1b483cb1dfd098e04d8f070012070413142958d2e3c22131cf03029e3bfc21384cd15ee4ccc235810f1bd1053e2a085431751043e5c780a11a09026e002840b1c3d00260048f011e0e001470f8501026d00260028e1f029e39ac78086430c9a026c72980f108163c0c1bd8009031e38dc22b921113ea0dbc04a87811bd1026e0028e1f1e023c1c01a814b08163c0c131810f0fc21c9432082951c6e011c077809b24ea023404187e31c110a560758c410229026e01a804701de065404d4263800a387c09481e9a84238da0a7c0051c3e053c0f1c133026d053e78080d3000a387c0dc875b25b2043c09bc40b1e05043e780837b08ce002678385410a86108c21383691dfd00160028137065900160028de90066040c2e4864d0ba6193c2a085450a860024024814f04120a2404681952699002609b810f1da90016004800502d6394c0bb87011cd5053e2e485d30a8215140c882890411042e2a085450409042673585c90b8214ac30c4009826e1c7476a400582163c0409b8ed5025a001471b80e7029e37a40f181091c2e00220f1c1371daa14fc2a282ad05563a1c771826503e9053e0028e3701ce00fc0858f01026e3b54096802d0a7e1514067800902120ab4743941103ea3b0ca18824b23bd002601f81371daa04b40168737255250c416093eb1d4d00160858f01026e3b54096802d008e053c0f487371c2e0014704803d0e221d8c14a8e87055a098c0848e5301ca00240f1836f1bd2094c761436f8a8a150c019950c852b042c7808e17029e001470481371d8600f476a812d005a14fc2a2925103ea3a9c1258294800b042c7808e1703d21cdc0a78047026e3b54096802d0a7e151476180051d0e00dc9fe8e5301d204241559251282207d47718ea71e12092c1328dff1bd2339c051400583d21cdc761810b1e02385c0a78047026e3b54096802d055a098c0848e53000a00249fe871100661d8c6f4825303c507a60858f011c2e00b40858f01029e04dc76a812d03d24aa20f9d4751bd107a60208ea7026e3b5429f92511d0e0ab4441414f86d60dec1b78c851e05043e75382bd1dd5042e0f98e87021e394c07481371daa04b40a781090e6e1c84761810b1bd2094c051410b88d607cc743810f1ca603a409b8ed5025a053c08487390f421cdc3b2871d0a82092c0f4873b1d4e2ae408593eb1e11042e09b8ed5025a042a0f9c10f1ca603a409b8ed5025a053c08487390f421c74a088f090d320b5a051c087019a028a0a7c10f1ca604dc76a871d025a00b429f85410a8a150c15682ab1d0e3b8c0f9941103ea0994761807f1e12092c6f480cd1c36053c38f410f826e3b5408782ad1d0e5044a8741b184a629ea087c39b1bd206c409b8ed5025a043c7048eeb091a1cd2087c10f032239aa0d8c0cd1d85043e08780d11d85043e09b8ed5025a043c0d8471d84363b0a087c1371daa1d6c0878e87026e3b54761821b025a00b429f85410a8a150ca0881f31e1201fc0a7d38314d1043e3ac871d021d04de3bf8ce72a323b0c40c8e6b0f7203446f881370b8218eca87822b28b60e440a782db0db20c5436b946b28de058424e8e20829f17242e985410456516c1c8814f244e396478788b31d4e07ec43f4df181be036c6f48e091c6602140514819826e1c0632185c91dd6064c38047b9826e54640bb839b1bd104de3bf8ce71ca604dc6f4816b1d8603347198e1a826f394c3dc8137283e3a1c40c8e45042a3b0a40cd519103238c47848df11c39206606f80331e06399c40c83711e1204e477f822b24791ee60208e591d4d04de76181371c6a03a43bf871d02da)))) (q (q (ReplayFast.packedGroup 6 0x42c17980be88cf190c326938503321172214c009019a0c9c72f43dd8012033419383dd085214b472f4429819e0c9c32185c91cda148c78d86ef029a1b9477743dd8012070406683271cbe00141a0864d0c7614ac20b41c1801203340678ec680b300141a081c0801300246f583271bb6016473981991ba603246f6814f026f0e0c78b40599bee190c2e485391bcd00266eb86430c9a0d440048dd501ce0164267845d07ba10cc267800506620d441938ddb0c861724326864f0c76015409b8dd30322109e3778a37036605321eec3271bb600141a0864d0c760dec294841e86f750ec00240099bae002421980599bee016419381991bb500260048ded01aa377a004c00900b3374c0638dde80130c9c6ed800506620d446eb86430b921934327863b091a37640758055033237dc22e8a3700b214ac0d9800880b300141a0864d0c761d1c20b405580aa01641bd41af8a82150c0d7437b86f604521e2c33106ad0dee3a187c106ad0c9e1bd9475064d0e561b992a881d303a4a1a429184564ab2101c5c90ba615042a2822304064b9492241bb83760d24148437b81a2032c6ef436b8266049471e43699e4a50f478a4295845649220f9c6f515ed07a678e83c31e29078e00588b8836b021430841b389b6298a09bcdeb079637da09ac6f115dd042618386d081df03bc6a184bd1aa903c68ff86aa81df130c25b8d4a814b029467f84bd19f1029625d84c51a95027e3d28a62812b3a2ca8c408d9c82020e0418427085238e2041cf0b086638f2002c0050a7e150c72a80050a7e150c1a7838d2a410026377814c800b190c2e485d10c9a17040028e1f0012042478281350106382404a8e5301e2023478384a7013e39ac296847124be3c0437783c50f6e0534a8f8ea119f212f456a409f8c86172404681350012027c377814d012a394c0848f050e02174432684a71e0e020c7048471029e3bfc1e58ae909be2b9a04fc0951ca604247828701010638240468f07000a387c0788f0123721ae2046c0051c3e025472980f1026a042478280090a4639ac38087b7011902560418e09026a0424782800909f2025429185211ce639ac7808eff02d2029402f40958212020c70481351e0a002427c85410a863c1c04a8e6b02d2027c1c780ef079629a2077c0c526a2029639281b2813f042404a8533001102560848f051e0e122432685d1029612b40418e09026a00242e0863b0a5a3c0436b847b078a13946a486f11a9502366f480831c1204d40848f05001214847398f012a3e3bfc1e187b0810704d40848f05001213e40028e1f008a02547298137010638dc0468f070a4639ac09294751bd2547c04f408d811a042402280051c3e02547298f0502e607ca046c1091e0a01140028e1f012a394c24485d1026e193425694752a3e2b62041c1371e0201140028e1f012a394c09a81091e0a002427c803501de068493a8f07010602346f4951f02e6033c05287230fb60f7477f83852a2904de09a80090c861724290813683671d5c0da4135838204260048109026a002427c80051c3e388428e851b1e023c0c1bd80d30366078c76a813f03d238dc07784670846047a0f4c1b3001213e423784670d2e0a5478441e39e063c041bd800909f21a6c23741b3801213e496c93ec826f3c1c377814d0dca3baa09ac00503c6387a04ec6430c9a011c0258458810f011498c40098012001470f85410a86027424381e90a1e127472980871cd604d40cc819706d2382471b8eff011203ac0aa81370e9504d600484f10139021e004809d09e2001470f80871c6e026e0778134810f026c781813300120274287849d1ca607a424384f10366381477f842b15ee4d842898083010e3c049ae8de8836706cc4ae836b01363c0c004809d0a1e127472985410a863c04289861306d20e5204dc09b0a1f3c143888e6b0a1e001470f809d0c9a174425681e9006a15142a188a724291c4604e864d0ba201820f4c09d0ba219340f48f05095a1c040308e6a8e0300143808e1e83d306cc0028e1f0c8618ec0f4840b24e61aca0f4c009013a127472981e90366001470f8035002e00749ae8de902ca05c47358ee301c20c9477e41e9813a00240028e1f0a82150c78081e91cd61c4424e8e53032e06642788e3706d238240758eff00be1ca409bc7410f8604da388c0051c3e07a4735813d013a17443269093095907a604e80051c3e174432681e91e0a12b4380c17f01e21ae63db8de883d33c0404e8009000a387c24e8e53281204dc0d980051c3e117c1bd8f1303d2184e09980eb052a119c35c9418852b15042a184230856528477f41b38e0239ac14a81b30121118e13d8610852b027400480051c3e17242e084f10e223c0c0e082950d363b54a0f87210c250a560028e1f013a002427887111e060a5434d8ed4852b001470f809d001213c43888f030a82507c23182948e2300d42e8864d02821214035840b280212b2380ce29013a1c040048eeb033238240a685c90ba63b0c14486f50de209eca6b8c1e8e0338a40a6809d001217242e9864f0b8215042a18199032613c41b48e091ca64a3c7758eff01121c0419086151d861864a2d820b0c211c061a68cc706aa32e20d9c50f0e023c1204ece29013a3c1438e8711036614fc2a2933303e21c8634980051c3e15042058f030d363b5423195188367) (ReplayFast.packedGroup 6 0x19a43dd84668cd3143c3d387f1295a1c8433483e7029625ec18a82f68e4300cc01b89a913020c5470c4523853a143c33e800d00720ec401a94430e3a1ee4330853b0d7a1da44018467a84a3c8207cc00d1c5e00e41d880352886143c47e88e711b610a4393867d11de235447088cb0a76198414e92a6801b109c1d88667007200d4a21850f107211ec35b87b10eb612c41f286450d5e160c0068a0312d2287c4e0829d073a137c24787f30fee24b495f846711fa4b3c1898999063e03e2233c3b112d23c843d2400d876211ec3338039006a1adc32286af0b0619441f2883909621d6c21394430a1e00341219263251e0bf40a584670a461c844a6894b0f4225443a5c65d26291c862f280392566213c423892d0fda3c84248855b1429148e717850f0d7a148c465867d0a76177410b400d884e0ec471786670eb61ec4007800d02c21d2c18d8427038600d401987211062410c01a803326b11d2e18887b6884f0ec43338039006a510c28786bd00de01b403880731132109c452883908f61adc3d8875b09620f9432288bd113e223c357839d09be2204247829d0cbe164c3f8930d1161109e01c83b1006a510c44c86670a1e1bcc26c88bd0e4e1ee41fa84270e96223c44f831510f222c491a839d111217dc38587188fc324544b447db9382280c3d28a3d143e14ec33092a68f873e5415f8f588f730ec43d88727085200e401a944300de01b4038807313f226d450b8a290a460f9c25986070bd622ac30c83d50ff11ede17e92cf14a6233a3d8c4cb10711e9601c855b14a1148e1d880390ab6148a3d0c3b10072156c4ad47818d0e164c35747658bd64a6a3a5c59329a51c7638e89f309aa27ba38ec4d909be283a291ce2f11dd11be33e8dfa87631d941d887a10e7619b43a58a5103c211bc45e80a100de00cc01b807105ba148c7c843b18f021c743bf875b0eca1d2c28783b10d7a1e8450f8a0307ce25a432d875714a214ec79093ab10051e861d886f10a1d1e062c1871d0efe1d6c3b2874b076211bc28786f1143e280c26f83e70c360f5456688bc8eff00d401c83ef08e210723b2c74b0a1e0ec471786f111f91d6e01a803907e2131c20f475987e2131c474474ba7861c721d8c71d278611bc38e850f14da38bc3ab88f90eb60ec44fe842b0eb2131c50d43b1949a197435e8763143627742fe84e3098e293432e853b0bc600d401b8039083225940f0874b07621b44897884f049e37823b1c4df26291d6e18888b68eb311bc53684b90a1e1d5c526865d1c5e23e438e8035006600dc01c83ef08e2107431f88b712ca21940508d9303c2265442788471f2e090c3e587ed1f2a4a3c9ba86e502963af2237c9bd0eb21c72233c6df08ce11ba3acc50f0de24f0c4e0473b8cd625a239bcf1123e91c7638e850f0cb219ac3938737012226f450d88b70bbe0fd499a82fd062a23e44ca80a1046224ea39bc50f0066003c00680370dea26c450788a51c5e0fd4473831512ae02844c3816103c2054c7b2471d8a1e19642148a290dea293232cc6590de21bd451e465981221bcc536450f8e3a271438e951b0e6e29c403780710cb229d44b782dd05aa143a32cc71d0eae295c39d8a23097225bc38e873714e21d5c52b86592a360a7416a94b28eaf00dc01c87418cda158e2f485628e771c743938a752a361cec263896f03c21d0446043b1806e00e41d983b1229a14848a5474b806600dc01c8f9d1f2e3e7c1d685211f311d060198037098a02847ce472787e200d401c866b0e4d1cee38e8a410e6e1bdc53847378e3a00d401c86670e6e0fc435b841f148212c42648a75118227142f1951b0ab602849c98a570cba1b4442787cb241e279a39bc71d138a1c745118039006a510c5038737148248d438588510fe21a0c1f386bf118225bc14e929d14ea10a452b87398a764b8239bc71d007200d4a218a0707ce20e435b84b10996194446089c514ea178c39b871d29b6464ca78899c8e6f1c2c42892b312dd1cd612a91308e3b48c438e922d0e0301bc01a803900e618dc38047278992107a391d0491f0e05ac85b4721806a00cc765471d806a00e491692290c6e1914388c69b0a361072380c6450d1a121420e46b98bc6391a34dc035007218dc322841e8cd3124424983e7073a2692309d3f9092118468259381217117ce7a5904302ca40c229cc98d08522662291c96905aa29b2289c5e528a5143e01980370852295c46081e109cb02847c844a7a7e24a6a246c9e109c2287a244c9b109aa26a2237c9ef09c6273a233c46709be13744f34467940e13844e4442b806a00e42388418885319a4a5f4427863208ec2f9943281e3030c07894fe87bb012402285d729690e061c0935e86fb055c152933a83830df4929414fa23a4c8c100410b80162c92043c637010e25f45694087810e199c56740878cd61bc456840558a5a5462004d51900aa002406080050682193431d80a9003a1d1c9ec841c80ab0024193808700aa37f40638e5e810f007406080a90011015601985450a86021a004c009019a0f7408581c1026e053c7628e2d019a3b2421580050662030c70183271cbe190c2e4864d0c9e18ec1bd848d1c9203ac0cc8055084e3b3209bc6430c9a04dc22c410b8012033c08580cd1d8d042e1ee8009019a030c060838f085205147018045035e119c7788071001a)) (q (ReplayFast.packedGroup 6 0x1cc538890311824b2416a81e109ca2712009c013001e148c17e842b001a24d44ca8a4d1cc2388c2af442b87520034037806d00e201cc16a86770eae24ac4c6831d2952292496192c88027003c33085470a460bf41d4800d002201c4039829d0402004c49f893505aa10ac7218659118d10ae1d4800d127e160c2c2857b1261004e007852305fa10a41d4801314e219a418d401388520ea40068011002601cc16a86770a1e29d44ce85dd04660c74a5481c914ce12c4a2e86030d3610ac1b093d28a1f19dc16a84290a1e266418e94a925862982287c2d500e200340088201053a19842ee86690a1e078472185830b0a2a542bd8e610699143e2ee867705aa01c4006801104020a743308035007228bc46787970a1e39840e488f50f4e12c42bd880525161062334c54700e201cc32cc5ed1bba4b0c2d2400f80e201bc1d4896f0cd20b744b2800d00220804485800f0cb24b0c9ee8961023e07ec387895b0bd24ea2387c07100e6151c2c285a521363fe452c466987521c3a291c3a90a4619a4387c98f12dd19a621480630b7e00cc01b8271075219a4387905114e91c3e1d4830d0e1d1c7635d822f0bf60e9a334c42900c616fc019803704e20ea4334870fa0a2240a334c0710852018c2df80390ab60ea4037806d00e619a482892c88cd301c4006801104023a041d4803703c2447c4c7893f03f6299a291c033006e09c421483a9001a01bc007801100e2148c538896511f229b4186820105ba1d5c52681e11d664f7408f452388520ea4291896f12d2181437b92bb12ad148e29186690e0225f2334c4a90a4700cc01b82710752240c21483a914ea0c34006893f00de01b4008803700e201cc10082dd05aa44cc8af81e103f64b242918a668cb318dc1d4897d12dd18760bb81631ed109fe119827e8a73198499044298a72263c2144401854e100229cc42927861c044be84288a1f00341198231118d123633a92a688530ea44b7850f1206271446084290752295c0f085e1001a24fc11793c3148200cc01b80a10616386413083150ed61dc4393899d0fda1d4c3e68507144512260fd824c884f1afc42243a9884e0ea43ab8a510912196403185ed11fa25a40068939138217fc35e88bd0a723ae2244c3a9084e003449c8035006600dc01c84891406510c215861d14da131c47e8671117a287c2468271105a0bf48e589988913109c1d489e113821d5c52885df0912003449c8033006e138c33488fd04e220b419182fd23ce2662334c427075227844e08489001a24e42ff86bd045e490c42e832326ad18761d48427138214e43ab8a51001a24e42ff86bd0efe1cec75c88bc8a730e644f044898a7614f4528852314c1108619082330841109e24485390cd2143c43c842711f21bd49e188e6884f0ea428784270bbe14ec2ff86bd09460bf418a88cf0466211439388e08a7319a41178429075219ac39384890bce18744558a1527860fd40508a2905fa0c5449d853889131c9c33586690bfe26a444785eb27860fd436b894b09120bf418a84b112ea0c8414f81530f5a184a30ec5e10a761c9c3358669045e17fc35e806f00da01c4039861d113e0fd41ce888105fa0c5441388890f521c3a30ec5e10a761c9c3358669045e17fc35e871d12a20e7441387f31b5e18744a3471d8e4e08bc2ff86bd03c23ae418591f9073a1dac39092130e1f0c8441a46698852003401a8039125614ec48586612786248c37a893509460c54486829f0f421c9ca21891f12324a9c48845bda0be3ea40bb90f48a1f0c6496744a1894205821d5c66326690ea637986f10a1e003401a80390e3a1d5c1d583a91216231c49a8923061a199ca21875b0ed10eae37885e30d9617b403189650cd2131445b43a98de61bc4037806d006a00e403880730752232c4b289570cce510c3ad894d27361d8c4a843a98de61bc42f186bd006a00e41d488ef11f2239c29d944310721adc46d84b110f20f9433d8216875317fc37986f10d7a01bc0368035007201c4039822f061a0e9c5268a290cce510c3ad89f90ec6285a1d3c30d0bc614ec0f083ab23ea0e9c987884f0ede0ea441343a7874e0ecca9285bc87570c342f1880310161eec3878773109a09841d5930e87530ea4130471d8cba197c38e47a1801a00d401c86710cf624d4a2189188ed324643b1891e8ecb180c919450f8eca1b2c378850f00c626f23b2c071001a0044100803700721d94740855b1222252c4da89b9064607840fd91208ecb1bc44de471d8eae256a334c00d126a00cc01b8271105a09ac17e8995045a0c840e445238bd2148a2afc037007217a42af85230b0615b452e4523806e00e4a4f450f8bda2352233c29d0e71109e47e842911dd0ec618f8307296d03e6987879323e90036037800f00720ec401a9443023e143c36f8033006e109c0068e2f01f2246c36586f30ab628a432e89b1014213143f0829d03c21f0ca5940f9801a109c01c83b1006a510c28780f908ce148c393894b0e3a25444a683e7159a0f543b2452392d2119e07c800d084e00e41d880352886199c2878033006e119c1f88727083e280c51e806309b227043d280a103c23d0c7cf849d1eca4fc40b181991ef5119e07c800d00720ec401a94430a1e119c33e829d0fb5119e006850f00720ec401a94430e3a1ee40f084270cce148c1f2841f0962) (q (ReplayFast.packedGroup 6 0x9841888892856f0d5c42a404f8aa20e5c18b8031000a00b4027886f056e138c27089f7142611e434488a509ce20e436385710236518c4c5831f20dd0ade3b085f70cf20adc50987cd10b611ec3ba865f12b11f3643786e7063e20e44c547758bee19e4017802d0f1a49bc2b485830d6a0b3c4348958856f1d8435d89590cbe0a7415b89f707ce4c348a8885b26ad0ade2fb8679005e00b442a80e9059e160c15b92dd0ad11d861a8835513ee1c3e27684e4809f15442cd804e8d9b0b3c35a404f8aa20c5c38784e306aa1e441cb84f9009a013c02980510072156c2f4864b24723a640e187cd0f5a247416286cd21e21d848bb46cd87ce1aec16191510cbe2422162c3e709c60d5433c86bb26ae1dd42a6885b0d9a1f7498682c508711eb619187ac8f9b13e4026804f00a601440e184e923aa445c3b0c58d037220743b0470f8f2221b40f6859b0bd2236432585e5122e0c8c0fd822f0e1e0e644d1479188f21a24779455193b626ec9e18a6b0aa21f2c42788b5253a258a2a8c5e30aa10e5e3ed83970bbe4f0c535888f10121f344ed855190e2131445a43978fb6177c2a383170aa21974447880910161f343c886a7072e11ec333889f098e4ba41c088a5138e21c42628896914b1a249b4489f805e00b44f68855129e0b3c43443978bbe223c40487cd1006200418b802b00620e5c1cc87310772160ca2b43978bbe223c40487cd0d4e00ac01889cd0eb20e5c1de84c511251a9e0158031073a12e41de4551a786154433089668aa311ec2ef8031005e15444058791113e200c40086b50b0615b449b923114e621543538a0106aa277a44fc02f005a0b3c43489668fb74f0c4dd87db137d21a614e82b687170e2c30d47db8bba223c3dd884d10d2227c4d392a305fa1dfc25884e903861e54298853305b21f6a44fd5070bba223c3dd884d0efe12f4446445b805e00b4181947c862f0c5c50c845b29ae297a18bc317115e12ec4db4317862e22ba3c9c02f006219842a84317862e1e4c479830b12bd1e4e22d8a5f062e1e4c706834c8f270c044af4317805600b43c985af0b5a0c5c1a6815303161d343f69213092a226631982e8862f1e4c18b88f308b6297c2f09221148d0c5e3c985db08b6297c18b92fa8c4b1894311802b005a054c0c5932f0e991e4e3c9862308b6297c0158031136e0e741de87c50fda123c4af8661148e17bc92f8a2d09a627623c9c02b006200b43c9818b0ea21f2c99c89b68f27052c0a9834d08b6297c015802f005a0c5417a920d24fe0a6c4af88f3045a0ae4757826089071e4c447445b88b628b437b86f314b6263c532445b8906116a438c02b0062497222dc87108b626dc26288ae83db00e42cd81ed0c361f6c41682db0d6921c62f189b688b722644278847125a47a4909888f148e116c52d86f10952299222dc5e913b221c4653859b14ca192c4978e610cfa0c8c1a6935729a227ec22d8a1891331b4432f895e8907120c457488f805e00c4444c65d0aa1120e187895e81470334107848301452216103820900fe009c1b148818cfe0d542fc84dd073e0f9c76783cc840714041b78d94801b00341014879801a3bc2432c00d1ca1212e0068a0a905f003441745a3801a168a424c00d2759211600693c088b7003422d435f801a0d7a41cc00d22d520b600688fe81f7003407d4819801a4f923fcc00d2801126600684988fcb003442443f9801a0fe23f1c00d0fc91f860068f7c8fb7003442547c3801a47921f9c00d07e51f0600692448f73003492347b7801a48f2014c00d0051020600680808f63191c35947ad83f61dd23d2c20f0436458a12ac25504a23cb23d0c32317c91e5e04c83a48eff19748ee4775849a49dc9ab43b18bca0ec21d3c6bb074d004614f80108ed313746a941c9860607220f2c67b03c91d6e27c8a2a88d319ec23447578cbe52ca39ec66129e91cee17f8edc8e57197ca4241098bca04221b7c4b706dd1c9e2ff87ac88cb0c7423243c586da0f1201ac38500691c863428cda8dff131c37f457b87de15ea38ec13f02821ad2388c3132015085e35d82168e1f19e43ba41b78d7e06da380c6810f2d1a6e35d8de08cd31af498146598cc2390a073c65b2561001e09180e70866001ca15463986220c3455f45bf87de11d421541e383c6222a2bdc04b008e11d434484588abf16fc2e382848a4748d490492248a1f165c73b4357801a489a05ac00d16c500ce0198b251b4e12ec69740338066131425c8b06800f1cac3e080b5000e0d5a272c3ef0d1224ca25fc35526a511262b48639079910ae333841a885300b40158f40875309ec13c917086cb403c80382772035097612e8dbf09822ca212ec4bf098a2c52074c6890cce4a22039c2ff04620a7c0f086610bc2213c4268847125a1dbc3c6921323ea09749d98261290a0ae41748379043605ac09680e880e310c4946406f853a0b5429c406d804200940b040638252045201cc5e90b360eba01bc00d008e1cf201ac44926e600941b2403395c212f468940138ada388c73040118cbe0c0ca5e400f87ce1252006c0130852018c2f685bf0072156c00783a9001a01bc036801100e201cc1008e8120a224fc53a89032592271438e8a668027003c291806f00e2004c18982dd006a00e401992a112fa18dc32287110e0100ce3ab83a900de01b4019803700e2) (ReplayFast.packedGroup 6 0x71c0e288190b4620761ef861a866711ec5d988f1101614dc29a84c7099e2e6c5b98b4d06664c542768b9090170f841ef880986ae0cb2175c5eb29f6128c18a8b6115124f0c5d282eb09922e6a3edc1d50bb10bae3e68bb5063e135417547cd8f9a2cdc9118b910dda1f6c2798b9a8fb71f3459b87db0c1a2e923edcb830f9a2cdc916868b175e148c5b947cd8dda133c27784f509e62e945c88b9b17061f34285c68303f60d54285824c8f9b4b0c5d746db84660c8417342eb82a62dcc1ce84bb09261c2c17583af174a0bf436d4417873a155204ac653012a105a3ccc30b16d11e4e152815705e91e3e2fd93f48eeb080411182250d611dc626893148ed71bdc6c54761863a00423a7c60726391cce14f87388e530d443b247218b1e5142370c47508e20242353c733063e0c8c5e1462b84764de22aac4b70aa905560758154838308740e04625858e10e2309c321268516ce1ce84bb091d16661f38738859719f4344847510aa0fbc07482cf0b060b2c089881e85d71bcc1754561845e1c6a175c5610b32217c26a82eb0b6653042d845b38b261d9427c84b38c96186c9f883b987060aea175c5b305d615842cc83b909aa217c1db8c2b069a090c303828528f2324c9288dc10e222ee40f09145096634aa2d9c4d510be16ca220c44109ed0bae26a885f05d616ce2ff85b085d7217c26a82eb0b6319f437342eb8bfa0bac2cc8bff0dc2158474081fd0b6a1d942c9861b07063a040fc86030d0e16043cc87ab05420b2493282cf05fa03fc197814501c20202175c59909aa217c1db87ab0cfa1b9c2da82eb1641158642f86f50b321582175c2a102a60baa2ccc5eb0772338a1d7c153075d15460a990c089cf1a1c2cc83c687730ee426a84b1090615421d7c85f0f560eba241c3ab10be0edc3d584a305fa0c54236834d09060ebe1728633075d11b62f58e7a8773154426a885f0dea0edc3d588090bd619ac1fa933505fa0c54273846d0b6216cca4a83b91ced16ce8ed815305cd16c6614834d106a3242236c3f5062a0bf499a85eb09620edc139864b0b0611b4a4a85b1069a120c31982e488db0fd418a933509ce0bf42d9846d0c66054c17245b387ea4cd417e831508da139c0a983ae8b6317ac614866b25364cd46948b1f07aa2b345db455190be1bd42a885618de619f4a688d628aa3154425884d510be19f437394d10b6615841f388290fe21f74333858d8d0e1d942c983510d5e117c21a45618de6164c0748d3e8aa3135442f83b70cfa53443798d5e89cf2a3455d8b85159d120e1a6815315722e14545446d99ca310c7908b648773310c5b285831e4233921dbc5f70b610ebe30982e70c5633aa1cbc66b08390cfe91a815308d90c5e0df81bd01010ac62f380a102a653b4174418d8bce1dbc3e580a1242d062e35f943e80a3044401181ee809f0fcc19f404d862e000402682fd005e00b40288313009e28ec45d896711f6062c14e818d149e1e4c3309470831b23ec015802f005a329c2cd85e914e61a0432585f7126e08bc19182610ed61dc48f487530dce14240c6418b8bce26fa027c04f0316179447288ed194e1bcc480418b805e00c4016818b0562255447288a3135e197c65b9218856300bc01682b10cbe1b4465b884c8563329c379896c831700ac017802d11da22a44ac930f0cbe213c42688510ede1e343a982610572062c117829b02964cec4944051862e013417e802b00620e5c1d78051132e259c14f82b1076e0f644ef42b1805e00b43e487c50f1a1f4415882cf10aa280491289de80a3178c028877f0da20ee4379865f194e25b2028c02b0062213c49687cb00a20edc1dc83d527a9116e32f845a875f28ec4aa8985075e228a1dcc8a90772262a028c0510bbe1e4c4b343b9949e25641d7c65f253a4e8422d4397935e26fc4a489730cbe116c379878f138624b46538051136501361d58315009a53f2055c03112aa47d4513404d8cc61b0c17e8031000a00ac017802d099201344bf8973110e25144668985073a48642f3878d26721f143f6882912f21a241f788550ca60b3c14d82b0809b00ac018802d015601344a789491192054c2f3818b1fca4ce2055c02b005e00c444e888d10ee0e742f3823104c24a0c1de404d853e00ac017802d0156013446f40ab805600bc018802d01561d3c90c818b02a6269a055c231053e00bc016878d05720ac431282cf141a269c42a91f913da1dac3e892251399014e2d6848e80a300bc01885dd1111013e2ee84830efd01360a9862526dd00069e18551009e00043908a728003154423d8551062e4f0c0278397149e166c35a82d90cca1e4450085f710e6070c1dc89df06aa1eb449b800106ae02ec9f8811724720eba000ca4f000201340298051015614d429b84e9096228743b480b30e521efc2c640ab805600c41c483830ac23f2490093ef003e02aa1dcc59b0d6a1e4450082cf12ce0a74017802d13be1cc4407878b2a0e0ac2027c551072e013c18b853d0e421aec015803114aa21d42cd85e903da192c48089e5127a270c2f2822f073251543e294570771013e2a8804f09ce133c18b85f70cf226842f18761139a137c35389c70f921394074926f23d91d8626781c32439139e18b83970aa2013c4ea85f70cf22684435802b005e178c2cd85e903da192c46b8913064608bc373885d0ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b425182fd29fa12c402682bb082e17ac2cd864b131e1ea495e8507257e21843d3878d0072076411c829f04b2187c9e18aa305662a7c1db82cf09b2478c3448a9a84b308e43d38e930d2611b425182fd29fa12c402682bb082e17ac2cd864b131e1ea495e85070cfa0a7c8c587cb246e120c1a084b127aa0f5456f8aed0bce0962241c1fb08ca09fc2b693310e2a0b4c14784828a0f2c8c4618aa9157e1a042fd81fb08ca09fc147856d251a0b44169848386e64d3a20bc4170906263c58e4483931e0eac0e382bb0472535c24185510f561d4c38587a90f96105c25182fd0bd6141c92f8db28a0f349c05085e70a0d120e20b898f1b3d105e1d581c7057608e42368483082e16eca6b8d0e8b7711b411c82bb0756071c241841729ae366463b853d0bee2e143d4948b1a89105e2a887ab0e1616ec9e18dad1a42135420b45bb8aa24afc43084a305fa14f42fb83b709aa16649e18d188b3308c42f38426890708c458b8ab70a7a17dca6b8b8516062b743d485e703150f1ea6a861a84334484877917522da415c80182190a920de4095803d269d0aee1e382bb0b36263c1d5803927d248dc251831508da0d3411c93c329ae03a43f58e9909ee47448b98567238d0f1e15d859b131e17ac32584a3062a11b41a6853d07562fa45b493c329ae03a42fd822f19c2335c6568ccb0bce062c3f992348577128c18a846d069a14f415d898f078e120c6748c472786535c07486810cc2338466b8cad254e332a241c2bb078e128c18a846d069a17dc33c86bd0bd6192c11c94fd09620bf41d593c329ae03a43f583b710ba216c42c876f0fde120c61d8ac717be2d746678ca103c2363a241c483194a30d42cc8c9e89070e7424783e716b6330c61c8ac51d722f721e3c98f047253f425884a3062a18cc9e194d701d21cfc1e3839d086e1fac7428482878f0a7461a42bb89460c54236834d047253f425885eb0756160c15d8633078e181c94d9231086e4f0ca6b85bb076e217442c892d0fde18b439f848f073a32947908c348e7f0a7461d462d94fa2d5c2d98b5c8b77133c3f584e50772525a21bc29d188d0f1e15d84a3062a0eac1e3829d16810f1e15d862d0b06128c18a846d069a14f414e8bc3187e17ec2b6822f29ae178440791f118760e7461a42bb8b06128c18a846d069a08e417e83ab0cc60f1c15d84370d660b3c2dd9311178619645f145bba6222cb221bc46d0576160c2518315069a08e417e83ab0d0a1a249e194d70e7e10da15dc5eb2536181c2d0846d292e011406d8357065a071415d43c7901253f42f58607271e128c18a858308da0d3411c83ab29ae11d42dd87eb076e217449692bd078e1cc45ad8cc31e4230e2404c4a3062a11d4a6b93c30b0611b41a68239075616ec39fc7eb076e217449692bd078e1cc42b68bdc8b77128c18a86a108da0d3417e83ab2786535c4be84378a7a2da46238ce119ae32b43408808878f2d6461b8f2119690b0e2d18357037a0cb211cc98f09460c542f583ab058608e432583c716d20fae18e8b3e878f0b0c11c80e929ae4f0c4c784a30cc60fac03e847f078e1ad432284f7064a186c1c4841d21260fb6a1081a4858716ec18f85bb29ae128c18a846d0586260c191873f17bd0b0e2dd84a3062a11b41a686790a7a1af49e194fd09620bf42f58323103e160c2cd83ed07ce0b0c6528c350cc23c8414e918e85870f9c26f86790d7a0e74161848f187a336423387f087db166c2c1898f07da2f743538be310aa0a741678658858713542f383230bee19e429e83e7246a1fcc3f892bd03161f74382822d03f20b1c1618437254e144456692790c3d207e251831508da0d349e185eb01d2192c5f08bdd17b2148c5ed45bba9ae4f0c4c784a3062a0bf42f5846d0b7632b4670834d188e335c1ce85e70a7a1a0414e86bf101203a43258ccb17d248d411794b09013160c2cd8ce90cb2198416792a710aa332a2ddd4d7131e11b42dd8a25063a305c39fc60729a616843e6931d101116ee9e184a3062a0bf42f5846d0462263c150831d0b7603a43258c0b18422aa419f8bf48b770c74118898f0b06166c1f686a715522fd461381e11e4238ac8fc43ed8b42181c94d82bb292d08e6a6b93c30b42166c4c784a3062a11b41d581c70a760fac4838bad17762dec5aa8b6917460a7c3308681063a4a9c59f8239172d0faea6b84a3062a0eac1f683eb063e2d721f6d4d709460c5423683ab063e2d7446983e706462d6c596823990aa181c11c43eb863e4f0c251831516be2d5c39f87f109460c54236834d0cf22d0435e829d06461ce459681c70b36534a11cd31d06ad076e2f5860729a64a6c2d082bb0511054626a88590fde217495e91e9038e14ec40f94fd0cc6128c23684b105fa013418a88290aaa23445ab834d16821cfc1ce92350bee18cc1f583ed09262d6c0c5815101d21a242c18df903b615b411c4555a3f61fbc0a98555092216ec44c482989aa21643f7885b1d26217453d8a8b14fa29fc2fb829f073a48d40c5849315060b84165481f89aa21643f78a8d16ee0e742aa927116c91f360de81bf0b450cce06b81a285d713b429841c78f9a2ed40e38bb100161bc437a8b6117661b745d241c78f9a2ed41758bb30de60ccc5d241c5838e071440f85a30a5a186a199c2eb176623c423d881f15120ccc1878b4c903f) (ReplayFast.packedGroup 6 0xc7c1d745478a8e3f4c7aa816f1eed151e2a390e5030a40ea2a3c16b02e6420a19fc231067d141e23a83ef0d125084a3184a3a8fe1162124c3412216001473a41d583aa0924241c01d054d11b6024822501010ebe0a98301215a0eba235c3e7159910ce26f8b8e84af064419542519f7610cc12882571f6110ce39a8f9e882f137c2708ae688032c2c57a8ab3150a2ba41ba8ac684330bfc10c43eb864617c21e3c683254d0eae585831f158d0b9e29c8e3b23e90b8e1918b2a859b1a2472b425584aa3fec1298f3485930c142cc42bb84624a7a14cc323165908e618f83ea83ef00c4017802b1f2d077e0ef8ce1063a30820efc31f06462f820edd3e9050906ce33e82c882a3178492d40c182a61432026c3ab08da128c17e8239057606cc02693c30182263c0a8821916ea2dc45bd81db076e136c5b541db88da03041d584a305fa08e415d81b3009a4f0c0a88219053e21648fd883505c62cbc11681da82a3263c17e8b4318a2313c62b855723fa0edc26d8c4881830aec0fb823102a24f0c02681b3047253f425182fd08da198c4c781df0d661a2416680c11572320c63682a1067e535c63c40c18bee08c42ef853b05fa155c3d4818b01820bf42ab87a90bee14eca458299076e136462c42cd8462322455f8c7305420cfca6b8c7e83bf263c0fb81510366177c9e1853b0576128c17e85eb08da0b3c0ef82e7059a192c1e3846517ad0f1e11886c108ca155c5e393a70f510b9e17e8c890aae17dc3d4948b18b9077e11886c105fa32542ab8c6103be1ea2166c4a3064a0b6c167898f03ee054402682bb04720bf423682cd12e211942d1874f17ad0b3614c83b70a12140c884429990b247ec2ab41f782a24f0c15d823909460bf423683ab169e2d2c34081f7059e11944c78b4516562d541cc83d909b6181ca69949701621f620fbc3ab02a201342368b4f0d024f0c5a584a314f60aec11c94fd09620bf433186b30d0a1a245aa8b470bee136437388590aaa535c5a4415189460bf411c82bb0366013410c85df2786151c23683ab0d2607dc5438a8b0d02535c542898f15022a440a894d083ef128c17e8239057606cc02682190cc20a7c9e1853b29fa12c42f5846d0756535c20081f701d221542d082cf06ae263c14c82e7059a181c994929a85cf0e7489181530f561c2c24994eb05ce2e2a14cc29f17322e9c5d6912325a60b2a0fbd4d709460bf411c82bb0366013410c93c30a8e0eac34986cb078e0b6419281f7131e13dc04f910d2342451c8e6821501a20a6428a87870ff61bf21e3c3ab08da06cc29d804d27860aec14f866109460bf411c821929ae0f1c200c8eb11ee238c2bd8681254e23721e3c04d0d6a1f3419643458b061b3210cc29f28b22e142c187a90f4e1ad4496878d059e1cda0efc5e10a760e64334936d265632549188bd08183132463a404d8182128c2f594fd062a198c361804d0e8e18642e486a10f9a006400b8400809b0eac23684a30bd653f411c81b3009a0cb20d8c52729a903061d5846d094617aca7e82390366013430d87470659027e703809e809b151c203840b0d2612c402682d90eba0c940fb864b0c364bfc2358527078e030406d8219082e10cc24181df068a15248cb8fbd02ee06c21a2cfc72346094c1a24483a21e15248814433a0f6152483741df83c2077c020812b068a15248cb8fbd282e05dc2c38a8a868b3f1c8d1901f02ee0d1220bc041229243ac82a912b22823ff41bc821d025609e492943e987d2145428b91c887d34424288910685cf13542708b80859b2e742328b32851f51aca37816084b317f42d8409f813e1d6c6cb41b3894617aca7e84170b3648dc15d82a1036608e412c846d0d2612c4026864b131e535c1478551257e21843d5870b0f4e1e340a9803903b20bf433193c31dda101c30a8e070d5e1ad42fa84910cde0b3c31183e70dce0acc639428f8462166c91b834100720764a7e84b109460bf434982a105c61ea495e818d189a2fbc68b89ab090634420d9d4d7057608e425182fd07560a3c1668b49036620d2166c2bb051e08cc12c823909460bf40a981b305cd0a3e20b94d704b217ac2cd864b057608e41d58b2b1666448c0d9c2bb082e166c4c785eb0c9608e41d592bf10c206cc2da8233167e19f416686e683671ea495e8779082e166c4c785eb0c960aec11c8693094611b4a7e84b1009a0bf41d581b316aa2eec4828b3f0d0217ec0fd846504fe15b4140928d05a20b4c14741b3a57e21842f584170b36192c11c846d075606cc59c83b7059b4f0ca6b8b3509aa2cca0d9c2390f4e3a4c15d82a10cfa462c95f88610f52105c34984a308da53f4258804d05fa0eac30982cd11ee10cc16c82db27aa51e441694d71dda06cc1f444338b3648dca7e84070d690b362ff867d257a1de40fd846504fe15b414182812662087c093828f818e0dcc8ef4259882e166c4c785eb0c960aec11c84a305fa11b41d593b704b229e45488a8b0cfa39842ff81fb08ca1ea495f8283059e1de495e886123c60a0499883b70d120f2c2198b7c84b30eac2f584170b36192c25182bb276e08e417e825905420b8a12cc4170b36263c2f5864b057608e434984a308da53f4258804d05fa1ea43d392bd1d26141c12c8a931572220c150867d03f6119413f856d26620b3438a828f06e6049c9a742598d26)) (q (ReplayFast.packedGroup 6 0x239e0bb81631eed2396a2c8ace91c70b54643471f8e3e2c52470c8e10dee1bd459448e1964a1bcc59343b391aa47621d6c00507660eb46f642a787021c5c2b8423d854e51b411e48df8c0e525c30a487b84764cb4303887a91bb0e4c1c7861691b733846448bad28ca36ca46ccda7290636aa46bd03f04ee411246ac393071e186a469c00506f20db478a48d199ea326c6198dcf119f0b5423248cd8ba21fe487348cb87323ae2464c5cd0c31231e1a0855a9183181c05d9322917b4c9442c41b584f606d245dd1fd0c2522c628988b1256d22de37988a6916b0a84190938b257e218433e86128cf30a7c33c83210c2647f49c548b18bba071a457c5af256522ae42780731af122a62fe85e704622e148e992bf0c4e4582452c2d90659228e305930a874b0a641d2489f90e22fea078cfbf203241cc07890a4913b43747df816b20e50d7e1af944a91332bcc577800b158510f621e85428547055c15140d189de0342250c6bf274910de15084368133026425041258256049219ac229066917be279918c889317bc97e41c18bf2112206ac0d50381225e32f934090931a3c42440fb8d9203ea449cb3518322f3407c8c1e911f4ebc7af401980324412445ca8d001629f2222c1a3088a069a442c637277521ee236828490ef15d444248758d920bbc417865290e321c426d84d517f121c660b84d3180105560aa887115e61354574487189a6136c5854155962a2bac2708b00800f428c80a906b236e46cc00391b4811302240aa42bd857e0af484c400786e6001a3d0c2791f410fce6db84bd1b210cde025802907e60cdc20f473f8f4230722ccc1e31189105e2cc841715d2138c57a459995fe2c2c26e8af28aaf347c68684df1a090f162ab8b15078a2bfa2abc599078a1cfa0c3c00b158d05ee0c3817b217605bc826417b8aae05ec81d4187a1ca420c0b1911a82ff061c0bf88711ec60614814487182e605bc7a0486b8636091443547938f260442437cfdd1e7a05ac7f6486d803e02a2418c1fb107d204666f8301190d034666d91ef0c8e4cda061c0d1018513ee408903509f642d2408c81109f605947a7481190ee411a062c0c510d907ae43781eb10e1187659e81fb17710a8e0ad82a3005105f60be91068553187474e40c5818a416c15490528fc318ec327864d0fc11c567528dfc82ff20440c3816902fe3cfa068c0d1106108f611e826a8c5718ac110826a858f0b04163917c82e3059c0b891008c23114c1b0436f84060dba242c06b00ce12121d4c203030d0d969b28484855f197c98a41e984524b9a0c3c1e90c2106061d48365055e467a0becfbf02ee41ca0b3c16711163ee40b290da82eb05d40c38f6282cf059c0c0817c879721d41e5817f02f63d1a280c88f0a0240f230ec8930c3a05947a3450182ee3de227dc16302ee3dc21e5cfaf02ee41921b7c50109f62c02157c27d22b10aae38a887a84070dbc10184c5097a3432062c86d055e0aac893403f807e031209dc13b01ed07a6408903902ca3d4a0c1c14705b905e60f48e0e82db05e41e5816d030640a2449c61d2059223e0b181651ead22367098ddb1c2237540b18dd8911705fc0b48f6c82fb05f47ba41719f1205c485c4889956a2c4c1818ac8910f2c94567830315750ea61d4836490eb43ec43a904084df17042e9826e90e30fcc4384883a09e3e340b590bc90ef05ac7c241418282495243ac1851efd21ce29d853d1b8507360e681f490e319b4976802890df19b49cc486da25245ec156905c90d70a9401448398b8a4dda027c04f005104b60969434805f41848bf82ad225900b6017802c818b010c41c402f81a20312016c0c501aa03347c2402b805a00bc0158f4290d321a48d590a5058245ba434c86921420af484b4869857e0b1c8b1454386c6114e2a18e7481a700fc06941bb81a206ea069c041007a3f82067c45308b1032e0248080818b031406580d31f5503167bf80cf21ed030e0628ff101863dfa062c0cb018a3cc2432c393090916461c68337070216441b141238256048a41cc03d1fc520c606380cd1e55048e0978123211904960928133204d0e5602183949057031c0668f3281ef03dc08f482984ee09ec7ea472fa7e2192a1e2c4d909a22c2a1e1c27b1d450946128823880bf0f0c02f872f07892096020803d1fdd207e40f8825043a083c8b34825903e453c1099184903f084410f821b22b9042e0858ad088a706742294179879605f40bc480981424ce22f9c29f05fe51dc32c416d82da05c47a043cb906217ca003c3cb000d1fee7b08fa3058e3f023c3cd51196611945fd47539e623f5c0b58fe88e9f3e9482d816b21911cfe26a8af48e6f1d941a64735823e068a38ac88b060e22fa37ec3e724f653ca36fc14301c202d2366c3ef08e610722acc04510c90cd62ac833527210a560258387052919a606d8045028e02d2331c60b1049075632981d50bb118b68a291af055a41da0f2c15303c917860a982e9258a20aa241d033216605dc7b74299803e120a11cc239053116ee572831f1581155e0b48163210510ce36f8557086516d629e8601291653822d8c1fb1b7910ce2198b988b332bdc26f8b008b0f301426f8c0c8aaf155c26a84d91719155e5d184d1172d154626492610b8a520228bcfcd0a2e3e1a14cc29916d115260b58165208905260de8148875f) (q (ReplayFast.packedGroup 6 0x23ce2ee85c51192200c42386d10962247c49883410a96160c35a90af24e652040128960919347a490993571cc22fea45dc60728f101ce42792bd00e61cc46ab40739486160c039932d175922d60fc824c8fcf12c42679473013d173627383568b8b197c32e8c808aa34b0c3768b0f099e260c575454989e641f224dcd9509ba3552086c10d1ad235ec4d18c05171e35dc32b8d93045e17949dc448b877e33ba23fc671129d0ec646d88f286cb1f9c6cb401b8036122c130c8d506c905ee90688888037263c026893f09ee05ec333847f00360fc483894810a9217142e6841f1df6519a0bdc48b02f62c5413084b100362c4c203855b161a19741d888a70903243445d43b1950e2c4c1d88ac884c324fc27b817b07e22bac23f848102f62c5457b887b0eea265a0bdc04d02f6053400d893f091609842a8849b04c224e449f449b84c205ec0a6801b127e122c24d855182fe13dc2a4c481290226744bf449b84c2006c49f84f70bda11fca409405119109860bd84b1080e126c2ad8261029a006c24588ba84c336fc5d6831119c223d46d9877f109e1dbc5d685e5046209840f08c888937006c906840702f636fc0a6893f19c2347c26686c70936156c6ab8e69134236ca0bdc8b50cce12042a8817b003624fc245893902fe1b240888df30a92446249cc93909ed24463648140916b15440bd801b0816120424588b5111a22ee33384810d920cb42a486ad2746186c48881a2916b122c2e180ad003a1cd22a8c17b003648320bdc93f02f613da1c5c607289d05ee00d84810cce0fc40bd9071290217142e683a10c2a1a842cd910b12fe107a0bdc01b0aa211fc205817b09160c6c0b69405071505ee203855b127e12c400d855108fe1204267887b02f64f1c0ef867d0dce21643838957116920d619088bb106924f66608ca312be33320fec1fd273d006e49f801b127a2b240af84f6927b24fc00d8b1515ee19ec0cf814b099e122c19686ad0e5e0a8449e8a9e893b0cb446a83568037013449f801b09ed07ae17e832a8037057c24592b9127e067c89285ed07e205740ac815f093a199c240848b065a39ec89e81df0d5a0b644c281eb0f46107c00d861a934735a425e8d7a927b184c8fe893c8a931a941964483890615247c181631e9904ee09d93f2934314ec32e8cef18411d1e32686430e8d241648290fc933b1a84a64417b809a204204dc09f02f6026c0d247758cce120413a8e810d0e20840e9c1d30ee922d66df8c1f19be036445a495792ae1dfc9598c80933347a490982e5198233849ab8cb2932f2a7c3d68b0e927f122c9b1848b132e051c16c893f0ab2186a49fc1a7127e06a24cbc48b06591fe641481770f41024e9b580a901262c423a3c64f0ff228da245c747091526268d890a9058245ca4b7c27b04fa456a4b4c21b078521968698fb102d6419a245c9690dda06fc4b48145091626240c893e70c3621942c9896f0b4526260a293cf0c361f34432448b92ce25a44cb81910c361f3402589f5148a274c4c4831f09c6122a4cbc1bf12d205149e789958b46186a4c6c32308d1262e3238e70930f0a7432f81b7261d2616024811712dd191631e86450d61260e1aa86fc93034364836816b1f6d25fe363946292f70c7c3fa49698e8e0664253896892f3365c0a98ce092eb28445228927239626224b4c96712d2186c2c9896f0f9925ce947831a92df28c44fa8a4513a61eb44934969931e259e46a9384895b04940919048825b086c063812c8933126425640958c76193c326809492cb089c0f7494b92962f0437b8bbe92971bd43798bbc8b3f167c2ce80808f4b085410d87a527d244d24a4d0cf042a430a1c6c38d08d91aa606680c71e6d1a8e35486a30ca522264a4888912951036301840d0c35258e4b18b148e5b1cb404845878b0e30824b1caf709c62baa0ddc21b037525862e685c5123e519c72a940292bf0f9c2d9488992920c3c1888b4a90232224408895b91120c241878c3c92b31bc460f49578bba4ec2396c8f111ee1cb425e800b199925567c0817321612546651800b1a3d253e33a8d7c929b097468f494b956a0c34543494997562c4c1858c86928f2a342308a82928b09ec13b900492831bcc37a8d88927f04e407b493d86423c8a49cc3f1284d24de5688abd05fe2a3a49acb290c722a42499d2eb188e0c2464d493187e210aa497d2eb157d24ae1888b4092530c1c1868aaa91fb2b4447e8b2492472a9ca638be68e671b04399491f8cce4ba248dc6f1012124662d186ae922f01f4a4e472d8e5a365a48ac76f294600e23f5c7eb19c123de47b8cde922741e48d882ad228d244606d94d4921b174c327882f251d236625b84c311b1242e619831d19e92426870907902d63f12483cb5d01423282482d06702ee3ec20c3c187160d240e92894bb2471234637a88d0920341dc86f816b1f8523fe6d9800b19b123f60058b2891f7523437888f691f333846448db9119e308243dc8c110f523de0058dbe91a31bdc46848f59a3e02845d648db8016236a479cc3d16be336414e873d85aa1cf2473c8e7209a3e2c0b590ba91e32c54477c00b159123b67e7908102d6438a475c8eb0f431e8413b827b1e5d1e863d08f3691d720a40b588eb04ee09ec7f348eb9fd609e486248299052415c13c8fd891d32fd418e8cac91cf239c81d81651ea9) (ReplayFast.packedGroup 6 0x4af43f6921305ce26446c8842d085d16de4be8070893712f41f380530935155e961807089ff0f9c33a84dd06aa4784259c6fd0fe64af434b873089370f9c24794f30b6e035462e446985ca1caa217ce6118190b9e6a180ef02a6502a172c49b1af508d62178c3c80e308d49388071046a01344788090846b01c45898b1515ee2ad432f823505ca05ec173807116262ad411a82e5241a2c5400d824515d617f4378809110060a745868a87156a2c4c56d84b3074e1d5c11682cf0cce1ec494742e580e22ad456482e5150e01c458a8af715d60c7c1ba42e796021d8c56d4237846e0a1a172c071162a2bdc5898ab51592256c33d8963106a2a7c30388c1289e524ca5c4235829601c45898ab50cbe006c56d823502be0f1458086b9040a222211ac14b00e22c4c55a895b15920a7c38f809100e22c5457b867b0036199c3c08b0f063e17dc17292bf10c2258c37340d58d06085a039c65f061e1b4410b88470b6e4c1a038c07124e201cc6df8235175a347c6be8071003603546cb8c890622197c04f931481ab36fc5d6831111ea347c2f186bb129a290c51f815f048a355c6448399253a213c426892d0f961dbc3c683bb077a0d0417388031b660a740f087571e424cac06a42e782be09140a6809105ce30841be83dd252e01bc2f48db285cf0e6411786011d7247e46d981d90e8108d6038810f8bda08fc90683130e1209b2039c07124e201ca04dc39f24d653ca039c071021e09140bd801b040a01cc1b784cd013e08d41be93e728ea13dc04d93d90a8d08d635e823501221bc44ac8d7b190e36545d58d1d0bfe08bc1f385e7073a16cc5668eb90fe60f546d8818b0e2e14f46db42358cfa200c11a82e7180a303460f8bf1179e1d8a173c6bd0bfe0b9c6438d9527c63472173c5ff0fce255a11acbab17322e3c5b885c50ec5043e00d8071040a22240ab814b00e60dbc266909d046a043c9f3819f03220cb49398806821f19f417385ff021e1faa173cc0d179a307c2198bf0821f17fc1918fc305ce043a219c65f0d710b9e7e1846909fd08d63728557272a10ca102c71106264c9c19583290c8e06f43da81cf1de60b72039c07102be01cc055c3152a220bd2039c07102be1ccc0bd801b243e0fd425982450cfa02ac425824306fa181c9f393ff07ba0664142863f0536194494b832d044608142f482cf24e601cc20e809106821bc46438bab05ce36c2055d3c70d7a1fac0558c871a3a355460f85e701420e641178eb91b6217a4336910506820ef43e29367046902ae9e386f10122200c4ab884723d21b9c1918957109e24b4055876f0f9617945e6892517e22fec60c829d01420e643ab81e11e420eec06ac25b05a60352401c59b0072259435a47eb97562d2c5b88b35253a1f9e42391e90f130c8c3734733899e0fd2395cd7b1b2a33746aa470981ba0caa2dcd3b50d5d12ce0af84b12902175c1d183a1251e0a9494a811100ce21ac9be43dd87460e841ee802887eb057c9e7884484330d540e04071843201c467085b90fd60fd20b4c48f02d2125a1faccc1199a0f9c35e866b0bd6506c99a83f509622d7c61e82fd194624f42f380a1159a0e743f983d50f961dbc94d83bd17c20d042ff822f1d7247e466c81d90ac511fe335941a84330864048847f0e1235f42dc89791b2e0f9c2598c888e13086400580908b73535c038458787aa4bd22a5c29f0cb611ba259c301053e196c23794db1a3d11be36085b887e7054c66e4219809a01c6408807080e71d942c984b280e3006c038948d1982337c04886670f020d340398c3d196610b44078707253a328a039cce10cce1e041a68cc117c21eb4659407180e2024447b80710432024415086f11afa32241f98db91aae10b4407870700e50fcea4a88ff0de2322416a8345175a25343ab43458c0e4cb44609489289d08660388091043223da123c6970d3246b210cc07101221bc432b8c211cc24afc429894d262e347a06cc193065901ce94e895080e3006c333807100e636fc00d86670f020c7c6df8d7b1b6e03646aa83b724ee10b2039c7811b6e307c2328e61059e1ea435a92bd263501c600d86670f0208646be8c891b72197c038860728f236cc039894d0efd01c634184370d8230840ef82331cc217ec0fd87a90f4e0a0c95e80710eed086600d86670f02091c303931d28f20d144fa8c6b1aea0c7c10c83f3171d0d1618f801b0cce1e04123860728f24c7413a8345013e13dc77c91bb06360a1c7349251241620e2216c24d0e6207e42c184258abe192a1a2c2470c0e51e41a28c81084a211c94e8d18812b190c04a4425a3d24d5c6a74345848e181ca3c85c50036199c3c0931d0bba11bc212877f0962131448f89310682040c627829f085a200c3c4854b068a0ad2216d1e913320edc0a587e6884b19f4426884723d2484c9ab83b718ba133c14f873305ca1094216814b238a423c588446f9462320c10c8ba707e74cb4161c5a10585091e00d86670f02077c1f980390b36076435a82cf085e1cac123878911923012217cbcd08ca320a1f9c01b0cfa199c3c086c107e630146bb8d751cc208cc0fd85dd0e1234da1f9c5c5003619f4333878107e630646408dad046620d429e81fb08de10bc14143f38b8a006c33387810bba23cc2c388470da212f41f98c0d0f5a03ba2c3d1e9242639842c383b71835)))) (q (q (ReplayFast.packedGroup 6 0x3e00d93c3001d0fce14f8b9f038e0f9c1f9866108dd0cce33a8332885f353463f8ba31196367a213c6751a02345c1998c5688431b94473428d863e242a0b4c301060a2d4a07bc1a901ee069a09cc1392745003e00d84a9003605a4007409b86aa14f41f391e10ed2026c3f980b1045a4af445a828c86b736ec5ca4169a5460306303831b0bda08ec143932328ea0d6c135407390f60c6a007c01b0baa003c0398cf519aa33241f3867b17ce32ec191854d097632aa038c39f07ce19ec9ab854d10b21fbc24b8169029605bc0b9904500e23e0a039c00f003617540398c331b1a359c6d584b302a61fdc95f869c80e7006c0608072877f539461584350d2e15a2060c1531d42030469f8c09073e1c9c210830118e1030633d80c109661c2c42f831f26ad03065ff9507239501ce6b8867b08d1003e00d85d500e6003c0608cd7199632f467995070cae533c65640c18182175c25e867b07ce1bc465c873f0a990c86126827d263d03063788cd2801f0c240608321097a054c0078c0b1a82362c1cf8657077e33bc68543bf8c5e189c318846f0929003e1f38153097a0c2400794f309ba48bc1df86750cae0a8423743bf986250b414f8c98801f0f9c0a984bd0612359433a8657077e1b442d6800f0a96319a1dfc3e702a6211c3f691931a010c8606085d50642131468b43219b52195c18483210da2178c68b43219ae636a432b842e81830c242ea8ed9064212f40a983bf09c20304378922f0fe21c2c36d8851180e1dfc1f38c23292a2f4c614865f053e1dda1dfc5cb061219ec26f86f123962ff2190c5d506420efc3788d6e877f16dc3788c1286431bc46a4407380361754039832119ae332c65e84bd13221fcc3858851077e0c3c62343bf933e1dfc67481ed0ab600e45b4834103b20634656432180e617541908cbf195e2f7433e832329a221643838c9f253a30e2190c0730baa19ec0e18321077e0f9c25e89910a9a1fcc38587cb10a20c8c2138be303d61dfa213c90f03da156c596834117b2179440443bf97be1eb41a683af8b261a1c92b43218cf647ac6588bdb09be0c8c37388590fde481464e40738baa0c240398321181635046b984bd0c0208cc730831d0f520efc34d8d0a86430c8418483af097a054c26e84b3245e1c2c42888410efe39844a18b3f03da309a1d7c309182e3984333847b0f521e0495e84891b490c866a68c0107ce054c34e87ab0e16536c68040738baa19f403984270642300c5e484bd073e13841d7432186120c848eb8d0318d2197c245442786122fdc69a80a519ee08cc19085ff077e178c213407380e616dc1848673097a25ea339c31f17962fbc9ab877b253901ce18480a50ce6178c33b8bf900e62f1a33bc309064200443fa8c5a8ce719ec67c935517d517562ea81c309d253bc26385330a620f8409d4669998a211a312c26b0635175e3788cc68bab1e540e184e9098e1d6429985310bae532433492c68b971bc469e45c58a1e02022dbc3090aaf0c849ab885923f63982245c309098a122a0f2cc7d05420c7c0f245518c4a0932259c4dd07e510be15086830612211c21792130937398460b44699d4231f40738c14885f211c3f6884d0d760f9c25e930086670f9c0a984dd0a960fca039c68307ce12f40a9807282f7325c61780e7860220d2038d4210665006e0868af700e22bac0bd85ef16021afc1f3898f01224b0c587853d003617ac33586d701ce2ad200dc07102f6006c0868af7131e0244589865715d617bc58084dd25862c3c2fc853d0d7e081454385e515b60dbc98a809b05fa08b441d417b821a2bac57b807115921b042ab8b0f0cfe263c048817b0cd61524a0d8b0109620a841f394f30aa21fcc3f892bd0ce61a54398417b931e0244589865706aa17e433f853d0d82536458083e7054220fc2e581fb101e10b454f410d80e204349338071021a05ec6608cb329b2263c4be92c3199a024431b8c3d069a1afc1f3941b0a7a039e07384b10fe253ca172d125050e39a4a3a9239107105ee038810d258653644c780910cee17ac4be86ed240618dca3484cf283612c417382e51aee34dc6b4853d0bf205ea173c6050c964a6c1c894ae85cb10bc1f3815309221fdc2a592bf0d3a2f320bdc66b266a2e3c1648d04821b155c0868db702f601c46bd8d550bde4a8417284b3183d0b966ca81fb049a203c3f7836f29e505ee408810d19be155c6db807129b236540a982a1131e02446bd8d9507ce19fc1728d5508d20d543f987f108de4af43ee87310d2a10d2086c55700e216dc323810d05fa0c4440885ef02f6498c979814b171e2e645d38b35254212f41f381fb099e12442ea8b80821b01c417385ef0b6e1a14048855700361bb424d82050219126e03882e70dda133c2db8685012217bc2ab801b0cae08142e284bd262a126c38588511b262dc22e2c6571b22350c5cc85e50b8a203c383836f0da11716126842d03f63032086c10d09674f9c0cf933c85cf01c42ab85b70d0a0244a6c866f0dda133c1738cc1199a32cc1a684bd13220d5425942e78cae0b9c6b489a31a6e054c150839f245e0ba424985af24950b9e32b82e70e12171432b8d911a8617e4216881525820dbc36881090b5a1f7c5cc4709885e171625e81530da248bc2d7880c885f36446a1842f181a0d542fc81fb21e61ea2173c84f108e) (ReplayFast.packedGroup 6 0xae40568487001e006c75094c1007234fc60480a509763422052c3db172a0c8c03885e71a1101c6117839f0d7e01c4314862f23e65342038c39f0d7e47842a687f30c4e3b0201cc2b9015a121c750801b007212ec5f981c3090e029419180708073006c00780ad05720f6c33d83e72982121c75086bf031653cc3f987f1257a1f741888bd5167a00e461783bf17e60c2c3c68acd07aa1c5c0378c2480730c2c14e8739184a00e42ad81d9068206345f943118cf60b8e1f3899283170f9ca608c6517fe2e24171848f0fe633fc11786bf0bce3ae4566818b1ab20f5429e92d70c350b8e1ce8cfe8573003c17180ad00360ae4188441da8ea494441c4311897a0f6c188841d18e62e5c987884f125a1f2c68580a122720f5494d861b0bd2160c7908d80883b0f6c25e89910e162144168842f16aa107464c442fa61e4a745bd431187b6070c12184bd0d7e319c6a08b8b0cbe0f9c987884d108e1fb418886070f2a3404142920523264e5c267814b03490c466338683053a4c3439c8d611ab615fc331866508f615da15cc0ad05c614cc007837d097a006c15c839f0bfa138421783110de20b446378b9313fe179498793e7109e341c05880bd0f961f5c0508433079e0f4c99c814b07aa0d441a0824527ae013a188c30f06222d1a168c1c305a110be27084bd07ce19ec37889910fe61fc438592bd0fba2144a83877f085e10b42a88c91292a322a217c8512a0e1dfc1218851038610bc6c986550c0e1e542c6931d1e1e11a2217c8bb038d0f9614e84c48573006c05682e30a6610bc2e584bd18b22df4987884f0f961794245867d053a0ae469c8cf70142231c99c42b9a61e21343c6865f0d7e078407c873905720d041f281030d6d10be26f86f1085e16dc631865f262a33f2217c4bd0a7210bc188930f0efe22ec62f442f89be19ec1f384bd168a4a74217453989be19ec1f388470fda48142174533801e0f6c00d450d8fa61c1c94e441d8cae364a171c0ad001e006c17184bd0d7e070c3c1841d18e635046058b97073e1794987822f109e12849958d87292a360220ec4bd0d7e10745eb8c6716aa0e7c4c885e50fe61c2c4288538883b12f4187865f083a2644a67870b10a24c3c5bd441d838630045c5822f097a4c3c42387ed109e1dbc3e585e5061e340490280a123f2133c89c933903b207841ea83411ab614cc29a84090ac50b8e056800f0036070c17185a90f0612f42868bc9168e1bc4637841d1b2619f419186230a99143627085fd097a1bc4286884f108e1fb48f0862f083a341c5c98c07045e1a6a286d29d261e2db220ec4e10bfa12f442788470f961fb48f4850d23c2052c1f286290c5e1b9c1918bed1662178c050869b08f6199c99c822d06824a3c20e8647054a49cc66845a9838631645fb85ff0f062df467b84bd261e213c3e5822f0bca1afc1ce80a11d72062c89c8d390a7a0f5438b8d3a86430d5419044c590a2197c95985a90c690b8e25e86f109be19ec1f381c30d7e13141cf89910a9a1fcc3f8870b0fba21443c182e30aa22d445e985e50a7314e46c94551a53a4c3c5bb42e3a57a19ec30582e30bca364c32a86210b1a3b045e883550aa1182e94e930f06462cba29cc6211d8113160e1878309be19ec1f384bd085e16cc385885110be4a745e385ff0f1110be624898716d502b6007801b015a1bfc21781c30f062e8468a80a118fa0a7418582431442243430393e70f2a0a142e180bd01760b3c11193e908d2369c0c184971b3a0e9e33685e9074e158a24bc1e10cb21a5c7cd446990160b6c4ca442f8dfe35c46a58d150732305463e8dab0bfa3b643d68da307b62e8475c94951b390f6e0e18782874f48ec94b425b8bf20d543eb92bd07a6392c12640ad801e006c05686ff1ae6353463f8d17074e345c94e884d0f1a213c3e583990bc613140e1830f182e1e0c5d180a107760f6c1ea825a874f31fc35d929d109e0a74426878d257a197c1878d4d0c0212246d283af1b520b5415981d90e225254217425ba53601bc2f48d9e815b003c00d81c30dfe02b41d386f10f06125c23486ff04b60f6c6b744698dfe070c4a98bcb08d231ea1edc6ff04b600cc6898c13173e178c1cc929d0142213c49687cb257a0eec21683d51b42186c38b85831e42366a12dc6ff038619a412d82d18486181c3ca93e71e1e0b6c05d880b1329096e5998921123a2fbc2f2930f053a0e64050884f109a1f2c3b7878d077a0eec1a083d707b6156c60781e10a72096c16982d124a50e9e2fe86ff03861aec37887830c1631a45c689f11a0635bc2f2822f10160e6494e83a7109e35ac9b687171ad9182e37886ff038618c43398c7b0066182a339c6bb0cd2182c4a98c4d10160e643d6832318f24d5c38b885d265631da334c4b1098a26b423d880b0a6d182e305930e8c632d245b7929d0c170c8c33440ad8036003c37f80ad17f21bfc4e881c30de23524234c80b0f2a4f9c16d80bb132902b600d800f03861e0c37f8b7f045e17fc2f280ad18b611a40528cf925660e9c378884f1a8a24546a445d789ba1afc2fc809a8b6f0c445c386f1171515a664d830b178112ce3f68990892f0c441878b48815b352c1888b7e80eb02b405785c3003a01d439a449598e20c2c5ca448b9a7e0c445be42898c160a22234ccf901422dfa21acc990cbe3742199c3010665)) (q (ReplayFast.packedGroup 6 0xbb40a8c29f0cbe130c0a8842f109e1f2c3eb92bd05ee34b45bd8513085a23a20a8c29f09ae197c261814d077a054494e92b30efe34b45fa85a70b5a349c1aa93d507aa0c741e693250fa50ef63039125050e39a4a3c841c82a3213c3e5829f09ae197c1de850d02a22fd21dec4c31a5a30b42f1949919de0d042ad887285db00b41a6850d1959093633386870eca139c30841518bf20d5442788470fae4af49098731049a4e2c2c1827d07a2186a090c65f005a130c0108933197a27a409082ed171617946c988ab02a222ec6ad42ed8d8e053468085e305ca054665e8761180104864f484c30c06164ca3c94b91ab62e2c03ac8ab0efd008601684f900421af403a812113ae34fc50285fd047e2e540a88d85039f34241cc92af0bce1f143e89367254a396c11782ec82a31d941a88d0926924a92090c043004101d601684f9008604840a884f700ea073a1b0c4b729e501d62fe802d09b219ec27c84cd06de043c03a8fd306c20ef4240c3550a9d073e01684f902a213dc02181ce847f08fc1898783040a511419481bd11aa0b64a2441cf9a960f9c01684f901de136433d86bd19fe133491a91cf0fe20c8c2338bff117635620a8c1210086073c90f802d09b219ec333836107ba2de4185829d0f5a2fcc9ff8607085a191ca3c880102a234921eed2250faa1f4c93787c7049a10b4957861c86c317f469582b90f8a47a43e886e7254a396c19182ed81624f9ca7242b997724abc69541cf8242010c90f8cff00ea487c5c480a102be091415c837d27fe181c1ee81ce8573357c5ff820906464efa0e7d21f171202844f1890d02be09141fa86c928f235640fa81e11f2a386419182ed17fe17649f3855f0332229483f4121808600b426c867b09f20ae427b81210bfa180c2c9876529720d4403a84cd06de3f4c2a783bc824300b427c82b909ee010c26c80ef0c06164ca5c8cff00ea133494c8b8880871bcc0164021805a13e42a880211b1a04846a084c30cbe0d8427b81cf00850d8632f84c3243e010e5cb8d93109e1f2c9578d0a8043008401685510086373c6b3867f06aa17e41b0812b0a9e36aa1b0d21f178220dc6994043805a154427c84c3061e12041b084f7039e01d4266842f1fa6211c2598042839f0c4c9798711040a0ca48e084070ab6073a1b0c4c3243e10bc42787cb0fae4af41b04481805a0c3c32f85510902353498a8d008903358433f853d13d60c3c32f84c3243e0fd40af8b8b048a17946c9884f0ede4af43338d0100ea085c240824327fe4f9c303864701760664142849d0b7112060508d610cfe300410481fb045e17ec946927d08621e840d08f5a86c3487c17b8d2d091210b45fa42f7a44a4abc5dd40218d0e00b40a686c909f20ae433384e70eca1e041b08141099a00840128027066d0ae6016868709f2057c33384e707e2180c2c98781057216047388481064a0bda2a8c4cf07ea1d6a2a7c39f29e61bf43f985112779143628692248a970c040ff41b787ce13440db45399b6a334a182c305046202842f3893a8a672d4437a8b54892b2e4c37a8b96892332a42488cd283ff12dc0ff4421a4e212545d18bbf16d212dc21044c592821dac6c6448b89161bcc37a8c96886b36a46e884350ee234c2158c30b1a16332c6b9829f04620ac225ec4c3096e31f225dc3091255126e02181ff16d2028465641ff87ce07fa24bc77d25e907fe14f815303fd0d4e6988c991b5233cc5df8353092b538c3cc449187ce33b4566417b8de61bd46c48cf10cf613640bd448b99361bdc64c4469896e11a2237c1530a950ea6a3a83a888d30f9c0a9854b281910861f384d102a619d42a5849087b7460c89882ad20cd0efe62680a116910ef668a80a1174101d684e934500e905a61d3816918890e9e1858301061e2d9a1a9c29f067d0c461188b308087010c5d142d18ad218e41878b548573199c3ba878083ff11bca06418d8936335a0c5d22f0e160ba442888ae8257130c25b8daa824336341878c72815b04ac0dc4007a30220ac003400f805a1b7400740a58842120a021c0a11a2d00e616a8d88805b006c254800f003602b415c8039005a359c6c6860709ba0e7c1f38a7706fa090c1ed93e700862f046998285017a12c42d980a10bce2b343f985d707aa1f2c6e7861b27ae0ef40ff85750682013a016c2b9015a121c750800f0072212c364801b005a34fc1cf80a5172a125463886070486212c24393e70f2a0b440218d09050a170c05e82cf1b1202849f481210c66062c1d38d7e8317078424b851b1f3d048668485b3159a1fcc1ea892d2536186c2f485831e4235fa052c5fd050e4cb48928e690fbe07e42c1947510721f54928926f292a1c146c2402d805a12c4021c37d03860f6c9f387950b8649cc403819f02fd00b61f3860706fa090c13981c307b64f9c3ca82d12a0e3c3c14280b10b8602f405d82cf24e64fa4111802b014a0e7c2fe94f30ed21fcc3f8804306a20d4c49687d70f1a0f3c1ea929b27ae186c01685db0bd2160c3dc8535033e4cec12282a905360b7402781210682494c10a854f191a272c6e240a598ca2e2467f85b3159a1fcc1ea892d2536186c2f485831e42356201cc2b9015a003c00d80391b1a30cc05284bb1a6502966b394f30fe613741cf83e70d7e0f6c5e0822f2656372469985e7159a12841ea94f68073) (q (ReplayFast.packedGroup 6 0x14f42619327172617949878217109e211c0ec87ed00dd07662fc862f073e1aec906928f045a4d9c34d85e516d905eea6c86f71add03564c7802080eb00b469f898f0dee34f2021c021005a010c03a92c302f60d843f987f10f964af43ee8805131e18144be866f01aa196c23084bf05aa1a7c2c194b9057105ee961802d131e07640f2865b08c253646d18cd506020b540bd84650b06161460a94a51b390796a6c8da683b34b0c2f78da312fa191c99383dd1a2905ee33a8731107a1a7a06acdcb085a12246174075804200b402184d70d76130c32f830f0dee536496180d5131e18144be866f00ea26440ff87f10a720d3203acda100ea05ec1aa85f9101e2054a27870725820f5495985ad0799035696194d90dee130c4c7897d0c8e4c9c0bd83e713221c2c06a417b80ea2e7c99f880e81ab1aec34183e480eb368421684891825010e010802d00864b0c6af867f00ea32ec180898f29b2358c2348d4a80eb4b0c6af853d005a17bc6a5898f1ac6196c14e83c719fd010e010802d0cbe0c3c37b804329b2263c4be8d49197219bc0ff4043a5861bdc26185ef131e35246ae897d07ce14f432380d5264e17945c34021805a00840218c710de631ca021c0210086319464d802d00ea3114245827502f632340ec81e482f73114632855b0b3617a40bd92d50c9615fc49187ad192507660168c6500ea311462a8c9b09b219ec1f8824d051a28cc309417b8b3617a4325855717a901d662a8c9b0bfa1364245810f16a64abc3e287d1244a4a943948c92808700b4010848b005a1bcc02186bb005a05344b88c570732178c13a8075047e0ef42f68c4717ae39ec3008233192a14f482c922480eb130c5aa82d1255e1f143e587d1109e48943bf8c95191e164c03a4043805a1bcc6334021805a008402184c480df052c9fb4043804200b4021806f0d7a136437a8d630bfa076411b817a80e70cb419481bd00e508de6788a6f1a5e08dc2c192f71b96165c2ca831704bf030419542378c964cb439785e9177a02c415d8dc483b300b437a84d90cf6358c2fe802d021e34bc5de830b255e179c05087c50f9e47a43e887730dce396c05893e7185e08bc13d825e80eb17a433687210aba4b549f4857c80df010c010802d1ace01bc03a8d330982374434c8cf5053e24cc26b84610cb60f640ec894b04624abc3e487c50f961e3490987ff056a0ba40b1851883b3160c67a829f1266196c2f694b90c06373c91285850faa37243c694130ab901d60168075098234ca03ac06f1ba233d414f802d08c201d46998cf51266359c26b8a7709f24bdc6e7858f0b2e16546e483170a76177c0908c3306560d1418d412187320f6436086010466515479387c50ffa483c0b2851880eb24cc6e884611ace13e469983d925ee373c30194b9063646f408c91be80df359c01680750256374423086751b560d843f888050f1a196c27f8dcf0c060b5434f858329720b44037894a80eb00b46b38dd1243e0b444a580750b061a646998dd1255e1f243c6806f8cb60a7403782b31b9207641a34075805a359c699894b25ee4abc6e787c90f763c84a4a8dc8808700b4379802d00420484021802d0dee01d46188d310dee13e494e850d109e37343e58345255e252a03ac6f71a6201d494e8583046e213203acd31253a14344278dcd0f96180ca5c8074846f49bc37b8cf3046609cc187865f09861cc46e68603046e163c6e385dd0e7e072211bccf329720c6c7748cef1a610486187802d0042010c37b84350dee197c261921f1296364c42787cb00eb2efc9578d3080871bdc6b24021805a13e401080750242010c4eb8d3f199208dc6fa80e71812181c502931d063e0b0c12c94b906b508de66485930c0652e4a3c8b95063635fc18f899a8087010c03a412180ea008401686f3024208dc13a83d1067a0de220ec4b70aa90f462fe84d90cf6335425b854f06a20d5439b42ed8cc207fa11bc4f91976352c077830112f50486016802100ea1bcc363823705da04841bcc02d09b219ec0738301053e1bcc1468d2b17e610b4303818b101e51e418d8b790f16219c692428d8bfa0e641468607031651e41ee82b91772041c6e0428d89b230ac91287d710ba0a341db42ed805a04841a68cab09b248943ea87d724de2174216896b076d04863638120846f1b1c016802100ea1bcc26c867b1976039c5ff860728f2356465d830119fe062c18d8b8906520cac05081e127c24d147c9418b846e0ef2090c3f1049901d6010802d09f224cc0908d8d19963504261829f00ea027c6b9815182a6062ca754075805a04846c68d410042332c49986c700ea361c29e85f90cbe0534685929d19de213c605948b077a2e5a03ac4c31412180c2c994792972360403a8b9682430084499802d024204ac0a88cf51ace36ac14f815329d61fdc95f942d05d230cc2d782ed1b9e181c2eb4151805a048409584f9013e0084499865f067a0de413a8151069a335c33f83550bf2153a1bcccbd1a9a358433f81fe867b1d9413a84e7067a093217bccbd281e3532090c021126600b436381211ace0bb46e7814d1a6648943ea87d324de1f1c9578bc109120ef461942ed99ea1a4c2b286031d02164c3b2947924a252e496a8dc906362f040f0913b227e1be41bc88630f7e162c10f821d0e7504863638021126600b409083f1049a) (ReplayFast.packedGroup 6 0x18642fa860311f219c4373885b0f1a0b5415a426786321b4c20983910bd61b0c48b83e304ce044403b868f004644142d24305967e07ec5dd4301812204f447b829d11f60d94a4641d191f623e2083c3ef020d072e0e881ca85ef42ac160917885db0fbc20f414188860502095c13d03be18b2077c0ef02560244a8e84e105aa31d2174c89f10e230342708c2085cf061497c414988ee0522168c7f91fdd06d67c681b5221d053e111814e8577037c8c842b9a8420b32159c8d90e5904ae26d812a85632404868886f04360f0c23180851ee905ce48090d110de25a40b9428da24a4bc49634267922e04dc92a426187de0e5c1538458849b1a3c9da42378d1e15e42c08597062d046613b8118845b04fc51a420d888a0a1c06b402fa33600bc3534125841e086c8b24123824a048a0e7c26721da08348744165885244443818641039e05949294217a0c605dc7d641e583ca3a320ecd1371f6904061fd82a50201061631b863d08ad05ce84282c1218d05be86b818502e605bc7a441859ed606148174175847607641354171a35e429c160917082cf05c40b3817512a9048e09184ad02524082108c1a9034e04749a541ff8f4a4554108917e839f073c820416582ca235c13b86ab2115059684386ab207d058e0b18f5102ca40da0b1c17702c63dca0f2c1e51e8a059481541e582ee058c7b341d9a64615cc08b416982d20e9c25d41618d1e0d7a047c08f02c1054679d81511fe9073e3558f5d02ee422202bc21d00ad0586a8083f9023a05820bdc541114505460bb8fda827b0244644800b187904867278e6502ca3792033c06900ce0b7208cc27b200104363db845881eb08a40f7409988ea0fbc34480cf02b603ea04bc541012e03d424f884901321f6a083d4210816115a06ad4430ae2139203ac3f1083501be20a8043827a495201cd05d1f4e05ac86540218c0e461a007c021001e4f0c086400f804200e427c85eb001e013493392c329b225f43768f8f240618dc26782fd283612c417380431a7a331c6b78c071cc24b14a754043a4ce010c62c8c4b18722d1c5e485b518d9010e0218caf17ee233c69d40438086327c5ad8bdd197e0f642f380a10c02206a021c29f0086054ca7587f7257e1c4ca1683108087300c4678d6c8073003c010804d0cd6535c9389335008635bc66380391a0d010ea6b866b266a49c402680430dea31ca021c6f50562125201cc3051725003e010800f0072135c026804300ea035463d83e7009a19ac99a8c5300de2d4203ac02100860134007866b29ae49c499a80750c0a161c010866b266a003c01c804d008617aca6b927100ea25f432186c30c0a4e749618461020e0464228812111020d346288305169d04861df8c7906aa3f2a03ac6f50a66311c63f830518ad010e010804d001e13e401c807524ce4b0c09094d90bd63e3c90182fd05ce135c0a88cd31952010c5b24151a3b605441b092c50e2505466d08d13173e16d4609412180ea00843028587004201d4007803925861524901860512fa190c2f586c3273a13e431b941b05ce12c47c782fd08c2499c083811908a204841a683551102241c7e541218cb619d423084d7053e0ccc0a8812106aa489497b85851f961f5434c80a10892071a090cb9d182202842f38def024105465f788cf1a21046630292f4820f0084302804d001e13e424b826080eb00849388021001e00e406a85eb009a135c33592fb266a0bf40bd860300ea04641a985fd0cf60544083849116c9041e1ec84d7020e0f9c0a98acd07e5041e1cc8b9f1b36041c95741519a2632a41768d22823319ac99a817b0a8217ac3618603273a506c25892fb05fa13e427b804d09ae118433a865b02a21bd41ec849b1fa204647e7417b8cd6506c25885eb266a013426b817b06a619ec0e783d903ca148c0ec80e719a507966d0846b176d076629192f7294e304a0e7c67b0bfa135c68984811a5105ee3359335009a054437a8421255e1f143f687d106c248946d241518bd64bec17e86f5084e32b206ad4d7004101d630185eb250101be1ec8acc80870f642354039801e008401c9267258619ac2a493350086316c61b8c6118922d141f384d10a7a0b2456685f50b0d010e01080390cd64cd42a492c324ce013400780430cea196c037854b0cb60d3464e853d053a1232037c0212586499c27c8d4719620c042f582e705aa11945fc40439a9232e467e8b87053e0c0419f4039804201340078039001e010c010806f24e21bd433a83e7096e121c65e82f7060211ba037c66b096e01346b2927119720a7c18085e104624cd45c340438042003c02194d70dea3532021c04d29ae352201ccc670dea318a007c00f0035008601680210072010c638898f0dee31ba021c039004200b40218c6509ae4b0c649867f06aa536425e8c7d06c21bf43f9845f08c24af464b86670e621a1496d4043807200840168043258601bc4c887f3257a263c37b8c91085a12245e9406f931e536437b8c7a808700b401c8021131e1bdc6314039804200b4021807500de263ca6c8d7109a60e7c9618d850bf200e406a8cc906021074a7584650fa61fdc60492bf0fbe532c38940d5805a53646b884d31b0a25f432385f90d7e4c9c0e78b9480df00840218075005a130c18780d502f6134c37b92c31b0625f4323866f053a01bc0a88cc680df))))) (q (q (q (ReplayFast.packedGroup 6 0x6f40e180ab03320654028832906a617ac33586d707de01bc2cf85830962170c17e804d035a4f7494d80f103be1cfc11c86f5086e23a406983d90732017a078c909113a141418740efa5360cca028c5eb022219ac00e86d7081611541dc929b017d006600f847f001e0cb400f8329038606fc0de86d307de0064028806f00e711b41c686cc80df186c031d4d507c60e241cb4051852617ac36181bd27b205cc0378023049a534a00cc32d038606fc02894930031017e47485e701420eec3e487c50f9e1eec9098755031a06240a9834d188e50dc674401980a2003c196801f022e08dc19486d3038606fc1a99203268a0bf405581bd27ba017c031820b03fe00642038335255a011c9e78261099e19bc4ba8511024a25243fd816b20c500661f7804d0bd60e5c36683b300320c5a031c32d001e070c0df8353003e02ac901934500a2017c2c18117009a06f49ee8063080e0cd40778047032e167c03981df0e7e08e413e86f511d610dc47480d305d20f6447640ef822e03c40ef873f04721bd447480a101de14443fd40f1822e493c0fb833d11d62f4c37a8bd680c70cb400781c3037e0d4c00f86c30156480c9a283290da608dc028805f25ea17242c1811707de01340de93dd072e1b341888063008e04740cb844b0b3e01cc32981df0e7e08e414d80f080c70cb400781c3003e1b0c0559203268a4bd42e48583022e01349ee81ab22260a6c0f4856300c6077c39f823901e31bd447480a101a60f64077cf711e720f0c7d540d398ce1cf46ad4063822e003c211924f11d603c41ad833d178a0f645e3405f801e0cb400f81170386480c9a280ab009a4f74205806303fe017c0ef873f0472144437a812511d202847d6405f801e0cb400f92030652070c209806303fe50840d584cf25ea1724361806f089e102c028811701560134211805f027a14440924063801e0cb400f920327b2008c19486d30bd6070c0df8353082644140fa94210356133c97a85c90d8601bc22780e5020617d40288117046e12c49a282fd015601340d693dd00c6077c39f82390dea23a443993470ea21d343e59213255e06341648cbc80c70ca4209840b2842003c08b804d27ba108c031813d038e14cc14e80d3170e2ddc073c3d910d1034e37a8b3f17760b543804051801e0cb400f8117046e070c0df835307de12c49019345015601342f586c3037a06b49ee84230c36207c30a83d50b9253541f1807f07060e241cb923f020650849ec806f00a206ac072866f099e034c04881df11b6018c5af40d3801e045c19482fd27ba034c39f82390dea23a49a385e701421d443a687cb2426539c0c640d3903e003c08b93dd0846018c29980d316762efc0738b6481a71bd4123830522e901ce08b8909068a493a00fc32d037e06f40e1800f06ca0ca400f8199032a034c133947500e60c6c122810101ae4cec05e863f0c8e194419b845c81af0824966857906f101ce2f6920d039603bc32580732535034e007832d038606fc00f8045077a0654194836506a606f49ee8237040651d406b831b01a605bc15e890081a7091408880f3251e173c07a81d9012204ac06941d9929604ae0b882bd03b1035e19482fd241a0a1c06b88d103a1035e39f81708087462406b401f86520bf41b2800f065a070c0df8353037a4f740218049077a099c0f7828d015e17b49068265056603bc00f94470b8a04aa0f7c00f065a06f4021826706ca070c0df8353040607ba133c3290222099c07985c70bda25ca133c11102e6192c94d837d00e70e4403941ef856205ba095c12b11a2122c39f862c82e7044401180ef84ce0802021c11706ca003c19681c3037e0d4c9ee833f00864f3c0d583bd2842151c0b782e901de0602021c33f06ca003c19681c3037e0d4c9ee84cf032e079c1b886c903de080ca4982bf251e18fc323864f008605cc0b742bf8b8e382a07cc1170302224c4a5848b058230bc07c8c2283df0cb40e181bf06ca0cfc00793dd06a6133c0cb81e706e248340f786c9022e06f42e7881f251e18fc323864f24aa05bc0b982bf0122547437888e283df09140f780f5074f01fc1bcc3e30c350cfe007832d046e0ca41b281c3037e0d4c9ee83a7279e06aca1083bd06f20bf418d8265067d0ef623a82c30d690cfe08b82b3030204ac174833e846f180c11b9312874f0d94007832d038606fc1a993dd099e065c0f3837106f348349a241e78d1211d40f384590d6a012c3e64371822e0acc0c0817106020b0439f4365801e0cb40e181bf06c30d4c266427da49e21943a982e90a0609f48ab405fa332466c866900d00be465a19ed24f03ee23ac5e642bf801e4f7424581f7057e23ac163c2c1067a30ba160c6f50dee30ca15fc74f057e408c156909083ef493c47582c120263a8c86a40d3975a1bc45d5406380c63f048ce82532285018e06981f7058e1aa4447806302521d0c954944106e2470a163d153058e427a1afcda909a635921adc2c12352404c8d390d500be46aa1a9d0e7068f4f5ca4994c8868b23ac174433f8916234439f8912867b1bcc61842c1867a0ab484a82c122410cf681282c120ad0c060ef830086670ccc30c42b58bda0ad2199c61b0c06521a188c44708790c3e1d88090861714242818722856b072c31582678a1e082209ec091001e4f7409e865b053a17ac17e810304ce) (ReplayFast.packedGroup 6 0xaa42418003014a069400793dd272e079413b84251861007e00b801d008a003c9ee8003000e007c34482b905b6239c18583ef059a03a4a2184e50906047414880b9017603ec0ef401f802e000c003800f003e239c039830b0122069434b811b146a006200fc00307d9005ea3a8017213a007600181a6802f1e0c00e8003001e1a2400b81a7059a011c0478689279a03a42c89442803b003c0038003298a1e0c0498210802f000c0039421215e0692001c00f002e000c00390af0132000c00b815b02ae003c3648193000e13b427884f500ce20bc00e844308821d740c18223044e0cac17782f10806075ca64804e803b000c003800f215e0fbc00e92f9270e10643368381019d00760018007001e42bc0ce8017003a13b427884cc803b0fbc910866b072e481c1c0864708b1005e00b80030326025c02692b8802f003c00b843b0006064c00390af012e13b4a62875d065601bc18d4017800e531404b8017063617ac00784f509e213b40018193033e427406190af033a048ca80896508460fbc1cb92930cd6018c153801f094e03bc01f801d03be08e439f86f511d2028428b8515039e059200ec00f09ea025c0038003215e064c0cf84ed213a005c17e819d059e108c1f4817d012208d43c3895107921db41eb8177020a1fec9088f5e802f4f6c001c00f000611d400780070006005c364801d015e13b42788023009a0c94266817e8047003c0038003002e1b2400e8689015e05b40a1819705ea0b640df863f0ca20434357401d827e141c07440178006003c23a8017000602bc04b800f000e013418d816d032e06fc07a4017801e000c34480af012e001ca109273027e0fbc00b80e908b208ac28383870d860c6c0b483170241000e0078007003a000c033875d0156110c486802309da13c401c832501e2111201cc5cf24fd008e20789108007001c01183250e8a02bc00e80230006003c2768007037e0c940cc8147012e13d40b48981007223543e081170232035a011c01d015e025c007802302da05fc446831b0da61b0c2229113000e53143ae829929a602fa011c0af012e003c02f840b0636059a00ec007003a050c192802305ba49fc11585ce8047003c27a8097015e007400384ed064a008c0cc814305ba088c08b84cf09e21d140b4830102022602011c01d000e0c940a180af0f26000e04b800724e6008c4b2800f09da0c940cc814309e213d426782dd0446045c3a281690602000c07394c312950076057800f09da13c400e816d02fe03cc07cc315099903ce00e80af00e6001ca62800f09ea02bc04b816d090605fc18d86d509da03cc031c3ef00c503ce27d929b01e50076003942124e6007407c837d298a4dc207cc00724e60074a1080f9034617aca62822d0c9602fa07cc097257102be04b9345015d039e08081de815f003c0578475015e013400780af01ce025c2e184ed09e2068c22684cd085502be04b8007298a02ba073c0970b86001ca109273003a523c0d1409982ae0264a214097812e039c00390af001e13b4278804d01f9025e90180f901ce067c0c98007215e003c27684f109ea133c1958313012e5404180814f058e04042de87f921de09e47f941018e7e1bd437b890a81f3001ca62936b01cf003c00380e7032e06fc08080f901eb15ec2e680f481f3001c07c80e68203001c00781bf032e0fbc080868908ea03a414a84588203001c07cc3252955039e901800f01ce508427684f101f203f626685be81f3483400780e7034213b427884f5099e001c1599397022e0c04266811703020b1a07ac68907de510c23a85aa81e714440ef40e78346003c27684f1000e039c078c4cd0751039e939813f01ce007403f807710f602fa073c13f05ba03a413a850680b711541f7805b072d03761f78185260a1152069c4db09aa352204bd3f102e901ce0b1872280db1c5472f405f8d86103c2058263028100662808882800f0064003818f065900be02581bf037a1edc18b83830c35007e2f586c30d1e180c0bd8096800f001c00793dd00e601343ca832d037e0064a7c819124060ca418a94d701e217ac036866b0dae101c9e8950103ea0fbc0378583044a045c01794d5003d00be37081df0761007e08b801f04721cfc37a843711d2039c069401f822e2624174850522de00bc13c9018800f03cc0038385001e012c0398019065a0ca418b80dd003e1b1c1fa815902ba233418d85ed0a1e017c1fe836280bf17b42238409047a127a00fc019065a01cc0798007001e0ca43ca8385032206fc9ee84cd0406007c18d93e700bd035e1638c1f18421bc4370405fa9aa186c43b818105d20bdc8da401f865a0ca402583170bda0c4c287801e800f003c0398885003203cc89e93dd065a1e5419488d5037a06fc0c881e701ba017c0af810f27ce133410182ed0682035c0b8818101f20b1c15e89270b3e001a06bc22101ae11b401380fd069d017e46a800f28961a3c17e831b0182017c07a81d10dc103d6468873f131214141f1886881e701cc00c800f01b203c61f7938c81b353e4196407381b20062036c14908e60a3a02fc5ed06660e6c15a405188ea25da00fc06d06c50066007832d038606f40df801f003206640ca80510cd60fbc0378073001e0cb400f8019037e06f40e18199032a01441f7806f2926003c196801f046e480c00c8045037e)) (q (ReplayFast.packedGroup 6 0x159c52583591d1e1ef4a0f8703024e3b6a00bc01500ae005c00385d10c9a098c030836e803b23bc0484017aa1e001c00a800f00ae05143218037072611b4131890d12fa0bcc003800d01ce3bd200ac00f00aa015a007c059000f001c0328015002e000ca6a800e802f001c0018016803322e437b88a6802f0274006805d0096011c29f8541113622e445688b30b0a0da2007c0450096003402e853f0a8222e445688b3112a16140bc4007aa1e005c00784c92666001c00a800d0c8614fc2a281f109fa1bac0a6890d020e007403783c511163b341298df6802f001c00a863b0e8e1332007c5c10c76003c36c950f001e174c2e0801704da151429f81f1001a001c00a86430b921bbc02d80410299003e2e485c10c2a005401785c9000e190c377814d266600342c1951904d20c5400182f30032003c0ef402faa1e005c006951928b608a4486802e802f005ca8c40419c2a122c04886f1190d005e06f8016806f003403c40198a7e006437a8b0d150e2ad4a328ac88033003429f8b19151a239455d4017800e005400c4007aa1e001c00b8015266614fc00685830c8617242e9864f0b82000c30c840b04d2015c0c9819712fa0a1494780770036053444586f5159e2c6455d873f28b1005e00b800d00b60ca200bd50f000e015c00685c90ba6193c2e0941103264a3c30c945b0636174c2e0801704d5001e00a837b000e015c006951912ce0384031400780820dec02b8015001a17242e088dd270a001c30b8193280a00da003c00d0a7e15048b4945f0452385400384f509162ad2020c05706f617242e9864f0b8223740c9928f2a1e00348b482292a32010418d4057801a015a020c0150ba61704a02826a805f174c2e08624802b0034a8c852b00ad0036033800d002a14b4020401580d200bc0338065002a000c23d80a9114e225444883d9075a3c62034c00d00ce14a40204067805e02740258047001a000c324889b011a010428f8094808300bc00186430b92229c02686e9008222fa017c067005e0ca2033c00d2a320384033838f06ad019e00681432a32038405a8f1280831bcc0a6402f805e5464006814501c221e201bc6430c9206640cb87e0805f190c31d86b3064a0036196800d0d5a543a006d51706f604fc849803706f604fca8c895d001a3974020941f0c763a24034800300e601f403d80670b821b6413785d30c9e0be40028031055621e4a1080db035e01ac01792ab00da494a03ec073283e174c2e0826b009a174c327897280f700140188ee71c9a01ec6f18e7f1d763a7c1bb82530082028a01bc03706f65464a1081370035019e1938e5f019a376a01bc6430c761acc03382db07aa000c32185410c761abc4ae858304560f8441681af006e22cc04e889b112a224433f808306aa0e640e040739e2604fc039402f805e001203dce6302663b9a035c36b00d501de321864d094501ce06f942f016901be74886e51d05019e033853480d739bc0948e2680cf019c28e951880d308541078e7880cf192423d809480bf095411c405d80d601a48b4405baa32548ca8740578b92170430a832d2a461862027c6072509010e9f888de807f17a49bf8e550c3500e603e807f05b900be1b683771e15005e03b807b2829003e37a873e8007003c001801d000e005c0df82d900570b3407484e5070e00da00fc8d5005e115200ec007002e050c16e822b00fe06fc0e183788033024c2664017801e005c2388019002e001c0268147298a1d741d382dc803300640078475002d006600b800f08e2003c00380192842531400f801d03360d840bf401d803e005c003800f00324e5ca1093dd003a045c01583cb0f46035c13d827705a100ae00c832b003e005c007843f023a112c0238409007e21d418d401f802e001c0078019298a4e5c08e80030126007c015820d0b8500ae00c800f023a001ca6280030126069c00fd34b0f06029a00cc007002e051c015804311aa37cc00f8003298a1d7416e87c12992089c01c801904ae0c6c9f9855f252d010e00f8007002e051c16e8223008500ae00f801904ae00ac001803f06360fd4266403f800e005c0a3875d05ba089c01c402b80320e6c00380170eba186a00cc0030349005e0078003002e001c00c90af0046003c07480168047510c2c884e4802f005c00c80230006001c857819b28c2003a00bc007001e000ca628067004614d400f811b272e0b7405a820b044e001c00c90af002e00ac0618003004613e40078423007e013c02f882500b61a5c02b805d025e1fa4414924c80bf1fe409981b906920a5a02dc1b51fed013e0a89075128a118c14b80850f0a3d447c3875f015900fe2de803f009e1a5c02e87e910461bec3728904809f085c87c403f9f6641a40bb90fe8073173ca2640238032008c0cd8007215e003c00182e700060064011825700720fd407c4039800e003c0018019215e008c0cd805b000e003c0018019215e008c12b819b08aa0c6c1dc944f0c3603742b74023800e0064857800f004616fc0118007003242bc0078099000e0cac0078003002e00648578023059a047416c804d0d120c6c3f184cd0d8e0fdc40980e90cce510c12485530479008e003800f298a007c08d82dd00fe08ac1bc401f800606a200cc00f002e000c003801d008a007c29a80db07da01cc0d2811b016a006434b80e9000e) (q (ReplayFast.packedGroup 6 0x4f7454d85f10542002c54f861f256a13cc54e8ca7154214ec1e38a9680e31814362866b266a17ac02e8453074a01e2005d3c500162a6c43f93dd00e24f7c5544071838613b4038400b801612a4554400b8cf617c4360861f00aa0a840058aa500f6133c2748a9d15320f9ca68885b0fba4b7c3bb853b15464b8c550407b90fe070c2f8800b154a016490d407188f20164298406f805e2bfc33a8b2680c7018c49b406b8a3600aa033c05515520c74569400786aa001a02cc47b0055015e17f88a88093044c2c1879a806f14f42fd871a8057132c000851d0dda00dc0158003098e2c22016c67f043100ae0168001006e000c024851d07c2131c01580448093000c02b402d898e012401b84f9005a01145854057806e131c585402b81d22154115802a806f000c01b8b29000214742588ae307c20f7c5788057056e042c1028a8f0bce0164121837d0f2a181c1429273272e518202cc5fd09c22a9c02a807080af2bc42fe84e115c60e74243851d07aa12c457e94f30fe61f5c00a83cf0162069c0a5810b27ce01bc55340378006000428e84b100ae00dc0118067113213842fe80590de219f4018888715761b9c150865f1179019e57285e315a62afc3b0825f155100de02b8003000212c401b86f1002a00bc0354037890e105c01b40598de22b3a02bc003000214741ea84b100ae008c03d820500b2138409a40598de22b845778abb151a019c1ce85fd0cbe4c3c35c884f02961f5c02c81a680f70fbc5728abf053a2c9c16a820500f5008e07482b90045015e243807d040a005420b805680fb121c5728aff002a105c59386572a1501ee2f18abf152200fc49a8757109e225c58e87cb020619b4a1c828a800b001415d4079800a075203bc005027101ce0028e6880db0014a314069800a183a030c00510250176002865280b302c41e74049802a0002022c6f1160d00fe548930f157d00ee9878a8c800300ec9438001007e011429a84c709620124034810a809301a45944001a50e00fc2638045096201240008ae316122bf456884df07ce47dc385885f098e2c2433d831f29a22bc2000c535000201142638411007e0124258805880b70c7c162405984ea1e04267806100ba2164383805b15b22b1c55984010bc60c0c0f6805880b7016c56b8ad5058a2b7a030c055000a0b9495c405b873a017442c87ef091e48143118633158a01849924055863e0faa024c535099e00da01fc001008a012429a84b1098e133c2768ed900aa01b45718b0915fa0e741f391f70fe61c2c496834100b62a3c55e85e723ea2c6c1a58717007e2c8443e88430a7a1582036c05500b6015e3788b0715c22bec55d8067055d015657f8b2915ca2c2c5938657262a016c49a40498a6a01542638045096213b42678ed9241a015c122804916122bf455e8af10cf60f9c14e94f30fe21ce44018b1a809313b4195880305fa012202bced915fe2ca45728b0b157e1a0c1f392050cbe0a743f887770fba1ce459192e31639015629a80010822101426380450962133c276819f00da08149f3887d000a052c364805506961c5c151869080ab015c02a806f8bfe2c244c68afc80ab1bc45838aef073e0152036c0050d920cac17787950d46186a02bc0571651016ea27840d0e2100fe01f929a80ab1aec02d8a8d26f62c62000c03b098e14d427684b1008a000402a8ae316120e742588b09099e2bf41f3848f0fe22ca40178b251db22bc455e84ff16421c5c2338b1a80ab12c4022800100aa01a626780690de200bc583806b95f62bbc1f380310a9901a65938ae516162bfc5798ad30cae4c5418384ff0ecd01962f285e314fd015625880450002133c102805500d201ac915806480d717a43369105048a052c3788ae1160e10cc55d4055964e2b945858aff1522195c02a40698de2019e546830d1575019602c88470fda1bc402dcae1160e481457d40018cce09d400086892886010442a40018002199c3c0855b099e016c5948eab15c62c2458d8b2115fa2b441f3839d0bbe17dc24787f30e161b8c38c8aa707162a3a02dc001099e3b640f5805a80c724a453e830314f5018656283031561016e2ad922b0cce1e0402d8059108e1fb48f4805d0b760eac902839d09262b9c57c8ac505c24d9a000c00504ea199c000868928864f2c42a40018d26199c3c080010ab6133c76c8061165237d47558ae316122c6c5908afd073a177c2fb83e7091e1fcc3f8870b0fae4af441387dd10be0edc578835507a61cc41908007079a10e4064808b016616241bf83b480c3156c0f58049a456133c02d86670f02133c02c884723d20174024832310f901269f3819f0091017612c83b715d9016e5728b0b163a1d2c57f40598efe1b4432f8ab680af2b945858b1d15fe2a4432e80558c724c52022c4f90089012612186070c360a1412293b4808f19746474045a50e00b2020c005279500ee2778534806f2ca45728aff161624bc1578abe80630c7c567402f8ce219ec57d402b8056215200bc49905f500560e2880a801f07340ed400d89ae142a004c1310375001e26e86fc800b0014003800d002e0054007864d0c8612148ca80570ba2174c32784f504c601840c9814d251e0acc0f14005800e003400b8015001e1214211805d0096234c0238009009200ec0028031068214fc2a08e3f1d623c3479482130662) (ReplayFast.packedGroup 6 0x5548b94035832e1bb40df81bd0386065c0c78195064a048c0019421019602bc08e82750c8a1ad44c58475071e208404f811f006a40748d091b120f2471c8e880e506e600f2091c12306a60ffc08f4125813e048e1a384ae824325bc804827720210476055861a8237040c668411980060002089c201223a4962086d51d29be5424699402389e2008a081c0b300b60f841ef809a8153005425894fd0151016e015853680931bdc4c78a8c800f1bdc5834001821a2af4081804915562abc0008ab3000e2afc378809901160ebc558805b157104369e181028093012404c8007157e1bc4089404980922ac4045810280932ab40898049003a00045598007157e0434005860704862abc270839f240a1fcc06a825b0b262ae2086caaf00022acc0038abf24e22af408c86f30de2007404c810d01160b8c5584119a4e22af40008ab309722ab2089d27115790436003867d157d040e024801c815302cc0784049800e2afc37986f502062af2000c001157a040c0038abf009201d637a801c809300049e18abc800300045588007157e012404c806d81160412024c007068500060038abf020a2abc5568399098e001c55f84e30d961bc404c80b30cce11ec036807500022ae41ea83df07c200b405485830e39001e0248ab10d0604345578113001648b491486370d0a1a2c279809915722acc2308007096212d4a0d8abc822704340248ab1155e4b0c55c8489102a4b049128aac821b181495d801c809313ac00e803700922af2085c6f527860072083c6f700390416379801c8207013404c401395a6004c5914101a2e6468413c901c81ff026c36740fd8c7e074a07dc605297101ee277807a81c3149c070403d807a04b2065c003012b238400e405d88ea03fa024c6f7131e026200ec01b009201ec58a801d0d12025456483ef0cce017418f80ca812b006c00e8ab5012a4f9c05d80bf01d1032e024807b162a006c57585fd099e19f4373885b1d26007405e82cb161d025614e804900f62c5433e801d00362bac2fe84cf0016015407d86e710b63a4c98481b2803b012403d801d1629012600d86ed162a0fbc04a800b00aa032c587801d0d12199c16680e900ba012200ec91b0039032e00d86ed162a007448d80bd8b2603a204ac0fd00361bb458a860727ce090c1be80bd01760a1404a8579048205840fe811b0195025600e86f1012a024207ec01b01fa024434482750cce0fbc37084e501d21e042d0854281fb1bb458a86f1003903ee0fc81fb1d022c3a07ac6870b2639c2079c4f1038601f6238807c81df13b40e1807c80db1a1c03640a782be029a00ec01d162501b63638cd108f6131c16d806d1261014e07980e72586024407c80f505422c7c07786bb09a20f9c25a930d0da21fc402940f98cbe026207ac2a10d06027407740f38dee006a077d4d9160d039e07780f315ee039c57d40ef81de263c57f40f381de12a457f40ef81de2bf43788afb0de62bdc059847b002a0002078c47b000103be0268afb278607ca073c6f50dee2bfc01b8afc81c314ac01540df8476513206bce01261d035600a861a819b0afc06685ce819f13bc03e408d95c600dc572406b811a1e7a020c6890cce215402085be80330064035407d803201f2000c0190001016600c80588057006401540cd80321b7a064c019062d030e00c823e817f006416140b98032171200bc019002d02d600c8918802b006400a40b380320712057c0190f9902b600c81ec815700642d140a980322062053c0190fc9029600c87c28053006401440818032020204dc01906ad012e03084cc8033000c0258019117e00dc02685988097006493888be8033006446288b7038612ac26780a709da13a444d889511420064462804b01360294459409b803223143d6887f0c0e22442fe86bb0bc612e404d40a7914e006437988c4814b1d9437888b8803318144c792bb0031028e340878e8143000c005409d896a06da04cc003157501ae28f806a803b013401b8b1524e2007204bd07d02a9025615c80d4811f0e44236408d843e0e52045c7910d1209d4668808b07021c3a045c6670d1211e4020883281071a04041408596522bf457887ad164100060008536810717ec0fd856a80c705a4031407d805614c203dc4f50035017614d805d0d920a741508c3c80e31b049344037a4ce01c4961834d00e2535c9618b0527862c3c03e800b0cd64cd401b407180e215942f59267009a4bec9e1807d05fa2b240488ab5119e002a038c53d0aca17ac933804d09f219aca6b92fb266a01f417e800b00e2020c03d8085119e2ac203dc04d160e2b8454685e700f502162328e6105aa1eac55980851559020e5678aab158e2b04562829d0cb61232038d4d724ce1a341f7807080fb17aca69929b29ba010a01bd2c327ba00dc56a897d0c6e506c2588ad70b622b7a01bd3dd2586013411986bf073a01f42f3808315da2b9c01b80858e1648d2041d3dd258608cc0418af91f1e128417e94e0810748d43fb92bf1f1e0bf4730407d928e2a045458a8307b2220203dc04d00f648d49ee8afa80f70e7402682330d7e1c2c01b8079a5862c7a005c0791552002c54f86f30dea2a9c0268aa480f301e4a6c8a9c80f301e4552800b153e4f7454d84610d0617c4150861f07ce2a5c95392350a7614f43f88aa115461f742c7860880f3)))) (q (q (ReplayFast.packedGroup 6 0xdc01d804d131e013c58e801d001a002c30382a10b0616842c9806b0bda0e2c78f80ff015501ae04980011522017442b8658809f263c01b86651176166ca4a800b0d622c8c167809308c90136082803b88f6046a01bc03b009a00ec01b801d0132013c3528102809f0264027803b0d0e0d3401b801d109e4af423d8086809f00ec01b801d01522b0c04c808b01ce1a1c1a687ad0016020c03588bb065e013c5654099806e007401d809908f6040a04cc03b006e334400e408b806e0074045803a810f2b0c01d80870d661ad434485830e62039a041c03b006e02cc00e403b959e00dc00e806b0de212a4569403780762b3c01b804d931e2b4a01dc6f700d500de379806a8037000c57d400792fa001c068801b000e1a14346803b09de00dc0e194c5027500ee3ca800680371834003d4d90d0a000c051801b000e006c001807c80371a1400180a3007601fc051800300761afc00d868b0106018432d829d009a009201dc01b0c8e4c9c342866f0dee12d404c829d0cbe027401d40a38006007200dc0a30d1a12a400d40a38d0a000c051868d0dee2bea051c68d000601c2002c6070bda0e2c00280de81030e4c0a3808080ef1b1c2788076806b00d40784095806a0252025c0350095027e01a88e0810b00d40424097806a23f2031c03500c5024e01a93c8812300d4060408f806a0dba046c035110d00ce01a8032811300d412e4083806a2af203fc035164901f601a8b0880f300d45474071806a2bf2035c03515a1018601a8b2080bf00d4571405d806a0c6a02bc035163500a601a84cc802f02941228017251e0e841d182a50051014e06d8559016901461118182809f0bf43bf404995e62c8c1aa8afe801b13e4023804f001a4f740018052801b1bdc027804706120c1c02480fb0b060c0c0068078809f263c023c6f70de6011c0018b26808f1bcc119827305be10dc028804f0c063a042c986871cf65254a5c80fd0bb6015c18e88b10392011a02bc4f90d960184086404f80060b7c13980670de6014402b865f05be10dc35d938b0f521e9c3bc92bd0f1a116c02786f300062c8a02bc6f70de608cc13982df0d4e25b464a8e610bf607ec340800d08ca09fc3d48283043a1de495e81270502028c16b80c700d5014616f86cb2791003618e82a10dee08cc2fd879b2622526c04181fb0ada049c10d82d701d6203c40b879d23f61c3439286410e92398414081150612031c9a8800d0111013e749829f0bf608cc0fd868108ca09fc986856d01460a0c140918b04360b4c07680c708620dcc920404d87ce19d429e92d1097d010e5778af30de200960128af0806300c4594403da71220741b3403989da01f201bc1c3019d00d60018025804a042c018c003006a00c49388025009a19ac2f593c30e8a4cd4a6b8ad300022a4417e8b0b0bce0e7401b949500722c8c2c1853d29a6002c2fd8070807301340129271006200d400185eb2786000433593351522535c585874505fa00dca4a9271006a000c2f580130016534c303929b0b3a52ba01bcad3053e196c00e8b1d0a761234073801f0be6160c73b9406806b000c01b40318d96000c0464025809a000c9e1809129ae013404c84f924e200dc3358aef159e2c9c01e8ae1266a2a340188056803f007c05780e8803f4f7400f81c3000600743a288e0803f0c9400f8475015e1ad200fc1c3000600749ee88e1006a032400f8199099e070c00193dd064a0bf40de81bf062a046400e804311aa15e4005802500ce004c1238b26806b007c0cc84cf0386000c00e93dd05fa06f40df807f0086002c47083150bd60464287802507c6186c2c18012804b1bd45678679163d007e0e18003003a4f7419282fd006a06f40df8051009e0c5408c85eb0cd6506c00f807f0a1e0094205907d00ba002c03380390362186a01cc5830452004c01c8912804b11541b180250222037200fc035003e032202ec3e32535013e192803500a2070c001801d27ba2382021c11700be1cba01ac04f032a010c08b8035032e070c00186ed00ce0fd40aa404f832a010c08b8035032e04840504043832e1bb40278195037a06fc02e93f1224a023c02194d30b2a02e2047d3e7063501760e18003284204640278325006a06540c781970442019c005808f062a0fd412280cb013e0174104408f811e09ec1ed408fa02e3f7c1568ffe80bf023c253404f832e013c049805f009e00d40c78197037e025c10082230651025e110886d048a09c4128405f809e065c02f8093a5de4bfc194405f809e08840ca81bf00be09c4436814f0651017e0278035032a065c0e181bd037e017c06687c080bf088400181192842055400580c507ea024c13d805e809f06f40df804f0f820ca2027c329032a01fc0274035800600d2027c097009d033697f83c108e60fbc1ae4097819a15e414483c0807b0244069835e807313540c34035832e1bb40cb8195006a00e400581bf037a063c0e18097020200f40728023023e0ffc09240e5803a41f4470403d806a00e40058195037e06f40cb81c3007a025e19482230f82081c2bc83c080730ca40ca81bd037e045c9f887c1007202bc3254035832a065c0e183250006508401a8097022e03940054097800600dc08c831927d2025c48940e5806a070c0018037032a065c83e803d807a039413c8155203903960aa91a0807b) (ReplayFast.packedGroup 5 0x9e02680948027004c3638041002603cc04a401380260022011c0a90f5d006636480290081004600c80110a6e186c2388009021e0cb401f909d033e038a008c0230d9213b427484f900f6000c0cf85210a4a006426793e70142009c05480110065009e011819f27ce02841ef8521003206043ca82230092044c97f8027292a0d3c20c40118f2a0cac857800105e24e1c20c865b00224b5403480b7010a1bc4015404d81e61752024d0af01b1008e29285210045001600486890009011e16780f48087195c07c403f8456020201ec03f006100ee23880ee806b070c01c800880570bf457f8b0b262a2b92011c02b05d6000c00440218de2346a00bd3dd000e0022009c15f002d004625283390f2d0026073803b002200c40048b270cae108c037803715e60084005801316160f9c1cf8af30c0208cc01886c10542008ca4a8b1d24561eca011caf30c022c8c0248830802700840058023006a17b4008803b038613a4263852f27ae14c4a6483df07c211f42c180b90126004a010c0210069008e008803b00122c9c08380308013002400e803b002200c401a8037008e17b4005804f0c95002605984f90076004401880350496108c01b8059009a02a40568063009200f488a91a524560f7c1f080010ec2026c00491b2802300d401d80370046008400580670466004404b88990de202340354011806a00ec2118037009a02a40568085000248ac0084023806a00ec00e809f0de609d40c58022804302440104035807600d404f801d00ba4a8a01ac043002b070c00a8034808700dc021803b1522230c018801d008e002c45d8b1d0cba019408488ab000101960448ae4808700ec01b8043003a1bcc26c809f00f200143438061063e0edc6dd800080870194021406b863e07749324065802a018a021c03b006e010c2fe806b0de201945468ae101061ea451c4083873200dc54682310d82490c9b6853b163e525458c406b8076025a031c61b000a02cc350805a809b1a1c002403b8076013437694d9258601ec37b8aef160e2c7c2918ae0809b0094961806109520074a6c807d0a46017a01dc685000b00ec13a8037009a008c03180e700d617b41c58073000a39ec19d8903050d01ae01d804d004600dc00088bb00ae263c018831f00f201744cd40638002263c018831f004a0dd403c932d009f230405f4023931e00c433e801d006e002c000802301ce136441a80630bda39ec0424023931e00c418f867d0542008c03e84d50c26216c05e8e9305960182006c00d001501364c7803b003a00dc02688c3009e2c742ee865d001a002c3038001012601aca5c8a9115ca022445586d080d7)) (q (ReplayFast.packedGroup 4 0xbf40048079007e016c1ea802d00c2525414e865900ad002e003801300fe000400b80310cfa007435e800900f200942fe84db00161b9c02a860727ce22ec05880bb0b86015c00780bf03c200ac014805f011e3e7494f824f225d002e00380170062007401284db0bfa004c03f885d0fae4af4006800b0eca0d44952805e801b001c009807f001a0062005c00700c2009400b8071010a10b40054013800e005c03a80308013043c00493dd000e043c002c005012d003634484f1217e029c0254007800e041400a800d000e004c00f801b25460bf4021876315c10036026800c803f1bc400340138026007c00380390041004e0368006801b0114003c0130952007400380370012488c0064007800e004e0098b0b004612e45724023804e004c585803d108e1fb40118af329e600ec57f402380460252013c023021e00d404a402380262c2c0028001004600cc5918041004d00ce0098b0b0046000414e8e7b292a17b458e8a91008e1d5a013d4c900262c2c0118001053a197c13a8681004e002c03980d5007a0074074809d15fd009e00280c300262c2c548803d0bca08bc42784a115e5004e01380050002004c25880330083160c2cd8b1d01ae030c5484033800a00ae30d85cf07ea057c93f928f0c7e191c4c582d905b60c9403b80530345) (q (ReplayFast.packedGroup 2 0x2c0e187950002173c30d80e1001214c4008928f054a49cc94a40098016000430d83d50b9e001c026807d004a0e7c00a81c3002e00c401d807109be00bc3ca8521028e014407b9279016201543ec4001801600543ca94c50b06001c005804d00fa00941cf81c30002005c018803b00e2137c3ca82cf2546) (ReplayFast.packedGroup 0 0xc00b8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34685 : (runProg 6 (evenMask 217) (s34685,get4 s34685 0) p34685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h27 h64 h78 h79 h88 h90 h91 h95 h96 h102 h103 h106 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34685 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z6961,(R u1 Z4 1)⟩,⟨(R Z964 u91 91),Z4613,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u106 Z2163 106),(R Z5267 u103 103),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2822 53),Z6052,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3986 u78 78) u90 90),Z7160,(R u68 Z174 68)⟩,⟨Z1155,(R (R Z4757 u78 78) u103 103),Z1155,Z1155⟩,⟨(R u106 Z2284 106),(R Z5397 u90 90),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6364,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z436,Z4185,Z7449,Z436⟩,⟨Z1506,(R Z4876 u78 78),Z1506,Z1506⟩,⟨Z2459,(R (R Z5662 u102 102) u103 103),Z2459,Z2459⟩,⟨Z3321,Z6606,Z3321,Z3321⟩⟩,⟨⟨Z668,Z4390,(R Z7639 u88 88),Z668⟩,⟨(R u68 Z1848 68),(R Z5141 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,Z5806,Z2665,Z2665⟩,⟨Z3547,Z6783,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,Z7038,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),Z4644,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2188 106),Z5297,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2916 57),Z6154,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z248,(R Z4020 u78 78),Z7242,Z248⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4778 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2330,(R Z5524 u102 102),Z2330,Z2330⟩,⟨Z3086,Z6412,Z3086,Z3086⟩⟩,⟨⟨Z546,Z4223,(R Z7492 u95 95),Z546⟩,⟨Z1568,(R Z4896 u78 78),Z1568,Z1568⟩,⟨Z2485,(R Z5693 u102 102),Z2485,Z2485⟩,⟨Z3376,Z6678,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4469 u102 102) u103 103),(R (R Z7657 u88 88) u95 95),(R u79 Z749 79)⟩,⟨(R u117 Z1914 117),Z5170,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2709 120),Z5829,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3586,(R Z6809 u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3861,(R Z7070 u88 88),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z4670,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2220,(R Z5335 u90 90),Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z6222,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z334,(R Z4046 u78 78),(R Z7311 u95 95),Z334⟩,⟨(R u27 Z1349 27),(R (R Z4814 u78 78) u102 102),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2363,Z5552,Z2363,Z2363⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6460 u88 88) u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4251,(R Z7531 u95 95),(R u68 Z587 68)⟩,⟨Z1712,(R Z5074 u90 90),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5724 u103 103),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,Z6733,Z3425,Z3425⟩⟩,⟨⟨(R u79 Z793 79),(R Z4506 u102 102),Z7763,(R u79 Z793 79)⟩,⟨Z1982,Z5192,Z1982,Z1982⟩,⟨(R u117 Z2738 117),Z5855,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3647,(R Z6851 u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3886,(R Z7112 u88 88),(R u4 Z158 4)⟩,⟨Z1101,Z4702,Z1101,Z1101⟩,⟨Z2248,(R (R Z5368 u90 90) u103 103),Z2248,Z2248⟩,⟨(R u57 Z2955 57),(R Z6304 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4158,(R Z7367 u95 95),(R u68 Z378 68)⟩,⟨Z1461,(R (R Z4846 u78 78) u102 102),Z1461,Z1461⟩,⟨Z2415,Z5571,Z2415,Z2415⟩,⟨(R u64 Z3216 64),(R Z6534 u95 95),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4294 u90 90),Z7580,(R Z650 u78 78)⟩,⟨(R Z1813 u103 103),Z5109,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2610,(R Z5746 u103 103),Z2610,Z2610⟩,⟨Z3475,Z6759,Z3475,Z3475⟩⟩,⟨⟨Z882,(R Z4546 u103 103),Z882,Z882⟩,⟨(R u120 Z2076 120),Z5228,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u53 Z2760 53),Z5989,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3725,Z6904,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z6968,(R u1 Z15 1)⟩,⟨(R Z969 u91 91),Z4619,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u106 Z2174 106),Z5283,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2843 117),Z6070,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3994 u78 78),(R Z7190 u88 88),(R u1 Z186 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4762 u78 78),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2299,(R Z5402 u90 90),Z2299,Z2299⟩,⟨(R u121 Z3028 121),Z6378,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z461,(R Z4189 u90 90),(R Z7456 u95 95),Z461⟩,⟨Z1510,(R Z4881 u78 78),Z1510,Z1510⟩,⟨(R u64 Z2464 64),(R Z5678 u102 102),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3335,Z6622,Z3335,Z3335⟩⟩,⟨⟨Z676,Z4396,(R Z7644 u88 88),Z676⟩,⟨(R u68 Z1857 68),(R Z5146 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2670,Z5814,Z2670,Z2670⟩,⟨Z3563,Z6789,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,Z7053,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z4650,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2196,Z5304,Z2196,Z2196⟩,⟨(R u57 Z2921 57),Z6182,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4025 u78 78),(R Z7262 u95 95),(R (R Z276 u78 78) u102 102)⟩,⟨Z1299,(R Z4783 u78 78),Z1299,Z1299⟩,⟨Z2344,(R Z5529 u102 102),Z2344,Z2344⟩,⟨Z3093,Z6422,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z555 4),Z4229,(R Z7502 u88 88),(R u4 Z555 4)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z4903 u78 78),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2493,(R Z5699 u102 102),Z2493,Z2493⟩,⟨Z3385,Z6694,Z3385,Z3385⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4482 u102 102),(R Z7698 u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1931,Z5175,Z1931,Z1931⟩,⟨(R u53 Z2722 53),Z5836,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3594,(R (R Z6820 u88 88) u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,Z7077,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,Z4674,Z1070,Z1070⟩,⟨Z2224,(R (R (R Z5352 u90 90) u102 102) u103 103),Z2224,Z2224⟩,⟨(R u121 Z2939 121),(R Z6246 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4125 u90 90),(R Z7332 u88 88),(R u4 Z341 4)⟩,⟨(R u27 Z1363 27),(R Z4819 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u106 Z2380 106),Z5557,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6474 u88 88),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z595,(R (R Z4265 u90 90) u102 102),(R Z7537 u95 95),Z595⟩,⟨(R Z1738 u42 42),(R Z5080 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2576,(R Z5729 u103 103),Z2576,Z2576⟩,⟨Z3441,Z6737,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R Z4518 u103 103),(R Z7782 u95 95),(R u1 Z814 1)⟩,⟨Z1990,(R Z5199 u90 90),Z1990,Z1990⟩,⟨(R u117 Z2742 117),Z5862,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3674,Z6856,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3926 u102 102),(R Z7116 u88 88),(R u68 Z162 68)⟩,⟨(R Z1124 u88 88),Z4708,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2265 u42 42),(R Z5382 u90 90),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z2977 121),(R Z6316 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4163,(R Z7399 u88 88),(R u1 Z392 1)⟩,⟨Z1472,(R (R Z4851 u78 78) u103 103),Z1472,Z1472⟩,⟨(R u79 Z2431 79),Z5576,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6561,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z656,(R Z4306 u90 90),(R Z7588 u95 95),Z656⟩,⟨(R Z1817 u103 103),Z5114,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2634,Z5789,Z2634,Z2634⟩,⟨Z3524,(R Z6767 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z890,(R Z4551 u103 103),Z890,Z890⟩,⟨(R u57 Z2097 57),Z5234,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5998,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3730,(R Z6920 u88 88),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R Z6979 u88 88),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),Z4624,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2179 106),Z5287,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u120 Z2897 120),Z6106,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4004 u78 78) u102 102),(R Z7203 u88 88),(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),(R Z4767 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2318,(R Z5409 u90 90),Z2318,Z2318⟩,⟨(R Z3050 u91 91),Z6390,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4206 u102 102),Z7468,(R (R Z487 u78 78) u90 90)⟩,⟨Z1520,(R Z4886 u78 78),Z1520,Z1520⟩,⟨(R u64 Z2471 64),(R Z5682 u102 102),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3351,Z6642,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z733 79),Z4402,(R Z7648 u88 88),(R u79 Z733 79)⟩,⟨(R u68 Z1863 68),Z5159,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2694,Z5818,Z2694,Z2694⟩,⟨Z3570,Z6795,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3835,Z7058,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z4656,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2204,Z5311,Z2204,Z2204⟩,⟨(R u57 Z2927 57),Z6190,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z281,(R Z4030 u78 78),Z7297,Z281⟩,⟨Z1309,(R (R Z4790 u78 78) u90 90),Z1309,Z1309⟩,⟨Z2348,(R Z5534 u103 103),Z2348,Z2348⟩,⟨(R Z3100 u128 128),Z6434,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4234,(R Z7509 u88 88),(R u4 Z563 4)⟩,⟨(R u1 Z1663 1),Z5064,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),(R Z5706 u102 102),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3412,(R Z6719 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4486 u102 102),(R Z7702 u95 95),(R (R Z779 u15 15) u32 32)⟩,⟨Z1939,Z5180,Z1939,Z1939⟩,⟨(R u53 Z2726 53),Z5841,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3620,(R Z6826 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3878,Z7082,(R u4 Z150 4)⟩,⟨Z1087,Z4686,Z1087,Z1087⟩,⟨Z2233,(R (R Z5358 u90 90) u102 102),Z2233,Z2233⟩,⟨(R u121 Z2944 121),(R Z6260 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4135,(R Z7339 u88 88),(R u4 Z351 4)⟩,⟨(R u27 Z1396 27),(R Z4824 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2402,Z5561,Z2402,Z2402⟩,⟨Z3183,Z6494,Z3183,Z3183⟩⟩,⟨⟨Z608,(R Z4282 u90 90),(R Z7568 u88 88),Z608⟩,⟨Z1765,(R Z5085 u90 90),Z1765,Z1765⟩,⟨Z2585,(R Z5733 u103 103),Z2585,Z2585⟩,⟨Z3455,Z6743,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z849 65),(R Z4524 u103 103),(R Z7794 u95 95),(R u65 Z849 65)⟩,⟨Z2002,(R Z5203 u90 90),Z2002,Z2002⟩,⟨(R u117 Z2747 117),Z5872,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3680,Z6875,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3954,(R Z7138 u95 95),(R u68 Z166 68)⟩,⟨(R Z1128 u88 88),Z4726,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u106 Z2269 106),(R Z5388 u90 90),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3000 57),Z6332,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4168,Z7416,(R u65 Z418 65)⟩,⟨Z1481,(R (R Z4857 u78 78) u103 103),Z1481,Z1481⟩,⟨(R u79 Z2440 79),Z5584,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u64 Z3265 64),(R Z6582 u95 95),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z660,(R Z4312 u90 90),(R Z7601 u95 95),Z660⟩,⟨(R u4 Z1827 4),(R Z5131 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,Z5794,Z2647,Z2647⟩,⟨Z3533,Z6773,Z3533,Z3533⟩⟩,⟨⟨Z913,Z4592,Z913,Z913⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5251 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2786 117),Z6013,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3737,(R Z6934 u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R Z7003 u95 95),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z4629,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2184 106),Z5292,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z6126,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4014 u78 78),Z7223,(R u65 Z219 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4773 u78 78) u103 103),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2322,(R Z5416 u90 90),Z2322,Z2322⟩,⟨(R u64 Z3070 64),(R Z6404 u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z523,Z4218,Z7474,Z523⟩,⟨(R u96 Z1541 96),(R Z4891 u78 78),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2476,(R Z5687 u102 102),Z2476,Z2476⟩,⟨Z3357,Z6658,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z740 79),Z4414,(R (R Z7653 u88 88) u95 95),(R u79 Z740 79)⟩,⟨(R u53 Z1874 53),Z5165,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,Z5823,Z2700,Z2700⟩,⟨Z3578,Z6800,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3841,Z7064,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1044,Z4664,Z1044,Z1044⟩,⟨Z2215,(R Z5331 u90 90),Z2215,Z2215⟩,⟨(R u121 Z2931 121),Z6206,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z309 79),(R Z4040 u78 78),Z7303,(R u79 Z309 79)⟩,⟨Z1313,(R (R Z4794 u78 78) u90 90),Z1313,Z1313⟩,⟨Z2356,(R Z5539 u103 103),Z2356,Z2356⟩,⟨Z3105,(R Z6453 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z580 68),Z4246,(R Z7522 u95 95),(R u68 Z580 68)⟩,⟨(R u65 Z1692 65),Z5068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z5719 u103 103),Z2507,Z2507⟩,⟨Z3418,Z6725,Z3418,Z3418⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4494 u102 102),(R Z7737 u95 95),(R (R Z783 u15 15) u32 32)⟩,⟨Z1947,Z5185,Z1947,Z1947⟩,⟨(R u53 Z2732 53),Z5846,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3637,Z6844,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3882,Z7099,(R u4 Z154 4)⟩,⟨Z1095,Z4692,Z1095,Z1095⟩,⟨Z2239,(R (R Z5364 u90 90) u103 103),Z2239,Z2239⟩,⟨(R u57 Z2948 57),Z6294,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4153,(R Z7353 u95 95),(R u68 Z365 68)⟩,⟨(R u96 Z1438 96),(R (R Z4841 u78 78) u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2407,Z5566,Z2407,Z2407⟩,⟨(R Z3206 u128 128),Z6508,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4289 u90 90),(R Z7574 u88 88),(R u79 Z638 79)⟩,⟨Z1789,(R Z5104 u103 103),Z1789,Z1789⟩,⟨Z2602,(R Z5741 u103 103),Z2602,Z2602⟩,⟨Z3470,Z6750,Z3470,Z3470⟩⟩,⟨⟨Z864,(R Z4533 u103 103),Z7843,Z864⟩,⟨Z2032,(R Z5223 u102 102),Z2032,Z2032⟩,⟨(R u117 Z2752 117),Z5966,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3686,(R Z6892 u95 95),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3978 u78 78),(R Z7142 u95 95),(R u68 Z170 68)⟩,⟨Z1135,(R Z4751 u78 78),Z1135,Z1135⟩,⟨Z2274,(R Z5392 u90 90),Z2274,Z2274⟩,⟨(R u57 Z3010 57),Z6350,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4178,(R Z7429 u88 88),(R u65 Z427 65)⟩,⟨Z1498,(R Z4871 u78 78),Z1498,Z1498⟩,⟨Z2454,(R (R Z5655 u102 102) u103 103),Z2454,Z2454⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),(R Z6590 u95 95),(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨Z664,Z4385,Z7627,Z664⟩,⟨(R u4 Z1834 4),(R Z5136 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z5799,Z2660,Z2660⟩,⟨Z3540,Z6777,Z3540,Z3540⟩⟩,⟨⟨Z917,Z4598,Z917,Z917⟩,⟨(R u121 Z2123 121),(R Z5260 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2818 53),Z6020,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3754,Z6946,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3775,(R Z6962 u95 95),(R u1 Z8 1)⟩,⟨Z966,Z4614,Z966,Z966⟩,⟨(R u106 Z2164 106),Z5277,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6054 u88 88),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z175,(R (R Z3987 u78 78) u90 90),Z7167,Z175⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4759 u78 78),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2287,(R Z5398 u90 90),Z2287,Z2287⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6366 u95 95),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z440,Z4186,(R Z7453 u95 95),Z440⟩,⟨Z1507,(R Z4877 u78 78),Z1507,Z1507⟩,⟨(R u64 Z2460 64),(R Z5672 u102 102),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3323,Z6610,Z3323,Z3323⟩⟩,⟨⟨Z669,Z4392,(R Z7640 u88 88),Z669⟩,⟨(R u68 Z1851 68),(R Z5142 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z5808,Z2666,Z2666⟩,⟨Z3548,(R Z6784 u95 95),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R Z7041 u88 88),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z4646,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2189,Z5300,Z2189,Z2189⟩,⟨(R u57 Z2917 57),Z6156,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z249,(R Z4021 u78 78),Z7244,Z249⟩,⟨(R u121 Z1279 121),(R Z4779 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z5525 u102 102),Z2334,Z2334⟩,⟨Z3087,(R Z6414 u95 95),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z548 4),Z4226,Z7494,(R u4 Z548 4)⟩,⟨(R u27 Z1571 27),(R Z4897 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2487,(R Z5695 u102 102),Z2487,Z2487⟩,⟨Z3380,Z6680,Z3380,Z3380⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4477 u102 102),(R (R Z7658 u88 88) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u117 Z1917 117),Z5171,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2710 120),Z5830,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3589,Z6813,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3866,Z7072,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z4671,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2221,(R Z5337 u90 90),Z2221,Z2221⟩,⟨(R u121 Z2936 121),Z6224,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4047 u78 78),Z7315,(R u4 Z335 4)⟩,⟨(R u27 Z1352 27),(R (R Z4815 u78 78) u103 103),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2364,Z5553,Z2364,Z2364⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6462 u88 88),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4252,(R Z7534 u95 95),(R u68 Z589 68)⟩,⟨Z1724,(R (R Z5076 u90 90) u102 102),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5725 u103 103),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z6734,Z3427,Z3427⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4509 u102 102),(R Z7769 u95 95),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1984,(R Z5194 u90 90),Z1984,Z1984⟩,⟨(R u117 Z2739 117),Z5856,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3651,(R Z6852 u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3889,(R Z7113 u88 88),(R u68 Z159 68)⟩,⟨Z1102,Z4704,Z1102,Z1102⟩,⟨Z2259,(R (R Z5370 u90 90) u103 103),Z2259,Z2259⟩,⟨(R u121 Z2973 121),Z6310,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z384 u88 88),Z4160,Z7385,(R Z384 u88 88)⟩,⟨Z1469,(R (R Z4847 u78 78) u102 102),Z1469,Z1469⟩,⟨Z2418,Z5572,Z2418,Z2418⟩,⟨(R u64 Z3219 64),Z6538,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z653,(R Z4301 u90 90),Z7582,Z653⟩,⟨(R Z1814 u103 103),Z5110,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2611,(R Z5750 u103 103),Z2611,Z2611⟩,⟨Z3489,Z6764,Z3489,Z3489⟩⟩,⟨⟨Z885,(R Z4548 u103 103),Z885,Z885⟩,⟨(R (R Z2078 u102 102) u103 103),Z5229,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u53 Z2761 53),Z5990,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3726,Z6910,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R Z6972 u88 88),(R u1 Z18 1)⟩,⟨Z970,Z4620,Z970,Z970⟩,⟨(R u106 Z2175 106),Z5284,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u117 Z2845 117),Z6084,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z187 1),(R Z3996 u78 78),(R Z7193 u95 95),(R u1 Z187 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4763 u78 78),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2302,(R Z5405 u90 90),Z2302,Z2302⟩,⟨(R u121 Z3036 121),Z6382,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4190 u90 90),(R Z7457 u95 95),(R Z462 u42 42)⟩,⟨Z1517,(R Z4882 u78 78),Z1517,Z1517⟩,⟨(R u64 Z2466 64),(R Z5679 u102 102),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3337,Z6634,Z3337,Z3337⟩⟩,⟨⟨Z677,Z4397,(R Z7645 u88 88),Z677⟩,⟨(R u68 Z1859 68),(R Z5147 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2691 u56 56),Z5815,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3564,Z6790,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,Z7055,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),Z4652,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2198,Z5305,Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z6184,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4026 u78 78),Z7287,(R Z277 u102 102)⟩,⟨Z1300,(R (R Z4785 u78 78) u90 90),Z1300,Z1300⟩,⟨Z2345,(R Z5530 u102 102),Z2345,Z2345⟩,⟨Z3094,Z6424,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z557 4),Z4230,(R (R Z7503 u88 88) u95 95),(R u4 Z557 4)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z5057 u90 90),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2495,(R Z5700 u102 102),Z2495,Z2495⟩,⟨Z3386,Z6716,Z3386,Z3386⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4483 u102 102),(R Z7699 u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1933,Z5176,Z1933,Z1933⟩,⟨(R u53 Z2723 53),Z5837,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3595,(R Z6823 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,Z7078,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,Z4676,Z1076,Z1076⟩,⟨Z2225,(R (R Z5354 u90 90) u102 102),Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z6253,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4126 u90 90),(R Z7333 u88 88),(R u4 Z345 4)⟩,⟨(R u27 Z1364 27),(R Z4820 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u106 Z2386 106),Z5558,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3158,(R Z6476 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z599,(R (R Z4266 u90 90) u102 102),Z7540,Z599⟩,⟨(R u106 Z1746 106),(R Z5081 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2581,(R Z5730 u103 103),Z2581,Z2581⟩,⟨Z3445,Z6738,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),(R Z4520 u103 103),(R Z7784 u95 95),(R u65 Z840 65)⟩,⟨Z1995,(R Z5200 u90 90),Z1995,Z1995⟩,⟨(R u117 Z2743 117),Z5866,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3675,Z6864,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3930 u103 103),Z7124,(R u68 Z163 68)⟩,⟨(R Z1125 u88 88),Z4721,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2266 u42 42),(R Z5383 u90 90),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6318,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4164,(R Z7402 u95 95),(R u1 Z398 1)⟩,⟨Z1473,(R (R Z4852 u78 78) u103 103),Z1473,Z1473⟩,⟨Z2433,Z5578,Z2433,Z2433⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6570 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z657,(R Z4308 u90 90),Z7594,Z657⟩,⟨Z1818,(R (R Z5127 u102 102) u103 103),Z1818,Z1818⟩,⟨Z2635,Z5790,Z2635,Z2635⟩,⟨Z3527,Z6768,Z3527,Z3527⟩⟩,⟨⟨Z897,(R Z4552 u103 103),Z897,Z897⟩,⟨(R u57 Z2100 57),(R (R Z5247 u102 102) u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6002,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3732,(R Z6923 u95 95),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R Z6983 u95 95),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),Z4625,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2180 106),Z5289,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u120 Z2906 120) u128 128),Z6110,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4005 u78 78) u103 103),Z7205,(R u65 Z208 65)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z4768 u78 78) u90 90),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2319,(R Z5410 u90 90),Z2319,Z2319⟩,⟨Z3052,Z6392,Z3052,Z3052⟩⟩,⟨⟨Z493,(R Z4209 u103 103),Z7469,Z493⟩,⟨(R u96 Z1528 96),(R Z4887 u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2472,(R Z5684 u102 102),Z2472,Z2472⟩,⟨Z3352,Z6644,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z735 79),Z4404,(R Z7649 u88 88),(R u79 Z735 79)⟩,⟨(R u68 Z1864 68),Z5162,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2697 120),Z5820,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3574,Z6796,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3837,(R Z7059 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),Z4661,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2207,Z5312,Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z6194,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4032 u78 78),(R Z7298 u95 95),(R Z302 u15 15)⟩,⟨Z1310,(R (R Z4791 u78 78) u90 90),Z1310,Z1310⟩,⟨Z2350,(R Z5535 u103 103),Z2350,Z2350⟩,⟨(R Z3101 u128 128),Z6440,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4236,Z7512,(R u4 Z564 4)⟩,⟨(R u1 Z1668 1),Z5065,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2504 u128 128),(R Z5707 u102 102),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3413,Z6720,Z3413,Z3413⟩⟩,⟨⟨(R Z780 u15 15),(R Z4489 u102 102),Z7714,(R Z780 u15 15)⟩,⟨Z1942,Z5181,Z1942,Z1942⟩,⟨(R u53 Z2728 53),Z5842,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3625,(R Z6827 u88 88),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3879,(R Z7083 u88 88),(R u4 Z151 4)⟩,⟨Z1088,Z4688,Z1088,Z1088⟩,⟨Z2236,(R (R Z5360 u90 90) u102 102),Z2236,Z2236⟩,⟨(R u121 Z2945 121),Z6262,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4136,(R Z7340 u88 88),(R u4 Z352 4)⟩,⟨(R u27 Z1397 27),(R Z4825 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2403,Z5563,Z2403,Z2403⟩,⟨Z3203,(R Z6498 u95 95),Z3203,Z3203⟩⟩,⟨⟨Z609,(R Z4284 u90 90),(R (R Z7569 u88 88) u95 95),Z609⟩,⟨Z1770,(R Z5086 u90 90),Z1770,Z1770⟩,⟨Z2598,(R Z5735 u103 103),Z2598,Z2598⟩,⟨Z3456,Z6744,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),(R Z4528 u103 103),Z7827,(R u65 Z851 65)⟩,⟨Z2003,(R Z5205 u90 90),Z2003,Z2003⟩,⟨(R u117 Z2748 117),Z5954,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3682,Z6878,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3966,(R Z7139 u95 95),(R u68 Z167 68)⟩,⟨Z1129,Z4729,Z1129,Z1129⟩,⟨(R u106 Z2270 106),(R Z5389 u90 90),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3001 57),Z6334,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4169,(R Z7424 u88 88),(R u65 Z421 65)⟩,⟨(R Z1495 u95 95),(R (R Z4858 u78 78) u103 103),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u79 Z2443 79),Z5585,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u64 Z3267 64),(R Z6584 u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z661,(R Z4373 u102 102),(R Z7602 u95 95),Z661⟩,⟨(R u4 Z1828 4),(R Z5132 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,Z5795,Z2648,Z2648⟩,⟨Z3534,Z6774,Z3534,Z3534⟩⟩,⟨⟨(R Z914 u90 90),Z4594,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5256 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2788 117),Z6014,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3738,(R Z6937 u95 95),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7005 u95 95),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),Z4638,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2185 106),Z5293,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z6130,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨Z225,(R Z4016 u78 78),Z7225,Z225⟩,⟨Z1235,(R Z4775 u78 78),Z1235,Z1235⟩,⟨Z2323,(R Z5417 u90 90),Z2323,Z2323⟩,⟨(R u64 Z3071 64),Z6406,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4220,Z7483,(R u79 Z526 79)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z4892 u78 78),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2481,(R Z5690 u102 102),Z2481,Z2481⟩,⟨Z3359,Z6662,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z4416,(R (R Z7654 u88 88) u95 95),(R u79 Z742 79)⟩,⟨(R u53 Z1877 53),Z5166,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2703 120),Z5825,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3579,Z6801,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z7065,Z88⟩,⟨(R u117 Z1053 117),Z4665,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2216,(R Z5332 u90 90),Z2216,Z2216⟩,⟨(R u121 Z2932 121),Z6208,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4041 u78 78),Z7304,(R u79 Z315 79)⟩,⟨(R u27 Z1344 27),(R (R Z4796 u78 78) u90 90),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2357,(R Z5540 u103 103),Z2357,Z2357⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6454 u88 88),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4248,Z7523,(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),Z5070,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5720 u103 103),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,Z6726,Z3420,Z3420⟩⟩,⟨⟨(R Z784 u32 32),(R Z4501 u102 102),(R Z7738 u95 95),(R Z784 u32 32)⟩,⟨Z1948,Z5186,Z1948,Z1948⟩,⟨(R u53 Z2735 53),Z5850,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3641,Z6845,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3883,(R Z7107 u88 88),(R u4 Z155 4)⟩,⟨Z1097,Z4697,Z1097,Z1097⟩,⟨Z2240,(R (R Z5365 u90 90) u103 103),Z2240,Z2240⟩,⟨(R u57 Z2950 57),Z6296,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4154,Z7358,(R u68 Z367 68)⟩,⟨(R u96 Z1439 96),(R (R Z4842 u78 78) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2409,Z5567,Z2409,Z2409⟩,⟨(R Z3207 u128 128),Z6518,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4290 u90 90),(R Z7575 u88 88),(R u79 Z639 79)⟩,⟨Z1790,Z5106,Z1790,Z1790⟩,⟨Z2607,(R Z5742 u103 103),Z2607,Z2607⟩,⟨Z3471,Z6751,Z3471,Z3471⟩⟩,⟨⟨Z873,(R Z4541 u103 103),Z873,Z873⟩,⟨Z2034,(R Z5224 u103 103),Z2034,Z2034⟩,⟨Z2753,Z5970,Z2753,Z2753⟩,⟨Z3696,Z6896,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3980 u78 78),(R Z7143 u95 95),(R u68 Z171 68)⟩,⟨Z1137,(R (R Z4752 u78 78) u90 90),Z1137,Z1137⟩,⟨(R u106 Z2280 106),(R Z5394 u90 90),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3011 57),Z6351,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4181,(R Z7430 u88 88),(R u65 Z428 65)⟩,⟨(R Z1499 u95 95),(R Z4873 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2456,(R (R Z5656 u102 102) u103 103),Z2456,Z2456⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z6592 u95 95),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z665,Z4386,(R Z7633 u88 88),Z665⟩,⟨(R u4 Z1836 4),(R Z5137 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z5800,Z2661,Z2661⟩,⟨Z3543,Z6779,Z3543,Z3543⟩⟩,⟨⟨(R u27 Z935 27),Z4601,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u121 Z2125 121),(R Z5261 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2819 53),Z6036,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3756,Z6949,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,Z6966,(R u1 Z9 1)⟩,⟨(R Z967 u91 91),Z4616,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z2167 106),Z5278,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6066 u95 95),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3988 u78 78) u90 90),Z7184,(R u1 Z176 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4760 u78 78),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2293,(R Z5400 u90 90),Z2293,Z2293⟩,⟨(R u121 Z3026 121),(R Z6368 u95 95),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z446,Z4187,(R Z7454 u95 95),Z446⟩,⟨Z1508,(R Z4878 u78 78),Z1508,Z1508⟩,⟨(R u64 Z2462 64),(R Z5673 u102 102),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3325,Z6614,Z3325,Z3325⟩⟩,⟨⟨Z670,Z4393,(R Z7641 u88 88),Z670⟩,⟨(R u68 Z1853 68),(R Z5143 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z5809,Z2668,Z2668⟩,⟨Z3550,Z6787,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R Z7044 u95 95),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4648,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2190,Z5301,Z2190,Z2190⟩,⟨(R u57 Z2918 57),Z6162,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z250,(R Z4022 u78 78),(R Z7259 u95 95),Z250⟩,⟨(R u121 Z1280 121),(R Z4781 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R Z5526 u102 102),Z2336,Z2336⟩,⟨Z3088,(R Z6416 u95 95),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z551 4),Z4227,Z7498,(R u4 Z551 4)⟩,⟨(R u96 Z1644 96),(R Z4901 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2489,(R Z5696 u102 102),Z2489,Z2489⟩,⟨Z3382,Z6682,Z3382,Z3382⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4478 u102 102),(R Z7669 u88 88),(R (R u79 Z754 79) u95 95)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5172,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2716,Z5831,Z2716,Z2716⟩,⟨Z3591,(R Z6818 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R Z7073 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),Z4672,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2222,(R Z5338 u90 90),Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z6226,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4048 u78 78),(R Z7323 u95 95),(R u4 Z339 4)⟩,⟨(R u27 Z1355 27),(R Z4817 u78 78),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2368,Z5554,Z2368,Z2368⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6466 u88 88),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4257 u90 90),(R Z7535 u95 95),(R u68 Z590 68)⟩,⟨(R Z1734 u42 42),(R (R Z5077 u90 90) u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5726 u103 103),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,Z6735,Z3428,Z3428⟩⟩,⟨⟨(R u96 Z803 96),(R Z4510 u102 102),(R Z7777 u95 95),(R u96 Z803 96)⟩,⟨Z1986,(R (R Z5196 u90 90) u102 102),Z1986,Z1986⟩,⟨(R u117 Z2740 117),Z5860,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3671,(R Z6853 u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3891,(R Z7114 u88 88),(R u68 Z160 68)⟩,⟨Z1119,Z4705,Z1119,Z1119⟩,⟨(R Z2263 u42 42),(R (R Z5371 u90 90) u103 103),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z2974 121),Z6312,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z387,Z4161,Z7392,Z387⟩,⟨Z1470,(R (R Z4848 u78 78) u102 102),Z1470,Z1470⟩,⟨(R Z2425 u15 15),Z5574,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u64 Z3221 64),Z6546,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z654,(R Z4302 u90 90),Z7583,Z654⟩,⟨Z1815,Z5112,Z1815,Z1815⟩,⟨Z2613,(R Z5751 u103 103),Z2613,Z2613⟩,⟨Z3493,Z6765,Z3493,Z3493⟩⟩,⟨⟨Z887,(R Z4549 u103 103),Z887,Z887⟩,⟨Z2083,Z5232,Z2083,Z2083⟩,⟨(R u53 Z2762 53),Z5992,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3727,Z6913,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R (R Z6973 u88 88) u95 95),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z4621,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2176 106),Z5285,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2847 117),Z6092,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4001 u78 78) u102 102),Z7197,(R u65 Z202 65)⟩,⟨(R Z1181 u95 95),(R Z4765 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2306,(R Z5406 u90 90),Z2306,Z2306⟩,⟨(R u121 Z3037 121),Z6384,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4198,(R Z7458 u95 95),(R Z464 u42 42)⟩,⟨Z1518,(R Z4883 u78 78),Z1518,Z1518⟩,⟨Z2469,(R Z5680 u102 102),Z2469,Z2469⟩,⟨Z3339,Z6638,Z3339,Z3339⟩⟩,⟨⟨Z678,Z4398,(R Z7646 u88 88),Z678⟩,⟨(R u68 Z1860 68),Z5157,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2692 u56 56),Z5816,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3566,Z6791,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3830,(R Z7056 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z4653,Z1023,Z1023⟩,⟨Z2200,Z5306,Z2200,Z2200⟩,⟨(R u57 Z2925 57),(R Z6186 u88 88),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4028 u78 78),Z7294,(R (R Z279 u78 78) u102 102)⟩,⟨Z1302,(R (R (R Z4787 u78 78) u90 90) u102 102),Z1302,Z1302⟩,⟨Z2346,(R Z5531 u102 102),Z2346,Z2346⟩,⟨Z3098,Z6430,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z560 4),Z4232,(R Z7506 u88 88),(R u4 Z560 4)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5059,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2498,(R Z5701 u102 102),Z2498,Z2498⟩,⟨Z3388,Z6717,Z3388,Z3388⟩⟩,⟨⟨Z758,(R Z4484 u102 102),(R Z7700 u95 95),Z758⟩,⟨Z1935,Z5177,Z1935,Z1935⟩,⟨(R u53 Z2724 53),Z5838,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3596,(R Z6824 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3876,Z7079,(R u4 Z148 4)⟩,⟨Z1077,Z4682,Z1077,Z1077⟩,⟨Z2228,(R (R Z5355 u90 90) u102 102),Z2228,Z2228⟩,⟨(R u121 Z2942 121),Z6254,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4133,(R (R Z7334 u88 88) u95 95),(R u4 Z346 4)⟩,⟨(R u27 Z1367 27),(R Z4821 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2398 u78 78) u102 102),Z5559,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u64 Z3170 64),(R Z6482 u88 88),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z605,(R Z4278 u90 90),Z7543,Z605⟩,⟨(R u106 Z1752 106),(R Z5082 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2582,(R Z5731 u103 103),Z2582,Z2582⟩,⟨Z3451,(R Z6739 u95 95),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),(R Z4521 u103 103),(R Z7788 u95 95),(R u65 Z843 65)⟩,⟨Z1998,(R Z5201 u90 90),Z1998,Z1998⟩,⟨(R u117 Z2744 117),Z5867,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3677,Z6869,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3938,(R Z7128 u95 95),(R u68 Z164 68)⟩,⟨(R Z1126 u88 88),Z4722,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2267,(R Z5385 u90 90),Z2267,Z2267⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6326,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4165,(R Z7411 u88 88),(R u1 Z402 1)⟩,⟨Z1478,(R (R Z4854 u78 78) u103 103),Z1478,Z1478⟩,⟨(R u79 Z2434 79),Z5579,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z6576 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z658,(R Z4309 u90 90),(R Z7597 u95 95),Z658⟩,⟨(R u4 Z1822 4),(R Z5129 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z5791,Z2639,Z2639⟩,⟨Z3530,Z6769,Z3530,Z3530⟩⟩,⟨⟨Z903,Z4589,Z903,Z903⟩,⟨(R u57 Z2102 57),(R Z5249 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6006,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3733,Z6928,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3791,Z6988,(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z4626,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2181 106),Z5290,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6114,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4008 u78 78) u103 103),(R Z7206 u95 95),(R u65 Z212 65)⟩,⟨(R Z1205 u56 56),(R Z4770 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2320,(R Z5411 u90 90),Z2320,Z2320⟩,⟨Z3066,Z6394,Z3066,Z3066⟩⟩,⟨⟨(R Z515 u15 15),(R Z4212 u103 103),Z7470,(R Z515 u15 15)⟩,⟨(R u96 Z1530 96),(R Z4888 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u64 Z2473 64),(R Z5685 u102 102),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3353,Z6646,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z736 79),Z4410,(R Z7650 u88 88),(R u79 Z736 79)⟩,⟨Z1865,Z5163,Z1865,Z1865⟩,⟨(R u120 Z2698 120),Z5821,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3575,(R Z6797 u95 95),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3839,Z7062,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),Z4662,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2210,(R (R Z5328 u90 90) u102 102),Z2210,Z2210⟩,⟨(R u57 Z2929 57),(R Z6198 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4037 u78 78),Z7301,(R Z303 u15 15)⟩,⟨Z1311,(R (R Z4792 u78 78) u90 90),Z1311,Z1311⟩,⟨Z2351,(R Z5536 u103 103),Z2351,Z2351⟩,⟨(R Z3103 u128 128),Z6442,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4242,Z7516,(R u68 Z574 68)⟩,⟨Z1680,Z5066,Z1680,Z1680⟩,⟨(R Z2505 u128 128),(R Z5717 u103 103),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3415,Z6721,Z3415,Z3415⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4490 u102 102),Z7727,(R (R Z781 u15 15) u32 32)⟩,⟨Z1945,Z5182,Z1945,Z1945⟩,⟨(R u53 Z2729 53),Z5844,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3632,Z6835,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3880,(R Z7086 u95 95),(R u4 Z152 4)⟩,⟨Z1090,Z4689,Z1090,Z1090⟩,⟨Z2237,(R (R Z5361 u90 90) u102 102),Z2237,Z2237⟩,⟨Z2946,Z6278,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z353 4),(R Z4142 u102 102),(R Z7344 u95 95),(R u4 Z353 4)⟩,⟨(R u27 Z1398 27),(R (R (R Z4838 u78 78) u102 102) u103 103),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2404,Z5564,Z2404,Z2404⟩,⟨Z3204,Z6502,Z3204,Z3204⟩⟩,⟨⟨(R Z621 u15 15),(R Z4285 u90 90),(R Z7572 u88 88),(R Z621 u15 15)⟩,⟨Z1782,(R Z5087 u90 90),Z1782,Z1782⟩,⟨Z2600,(R Z5736 u103 103),Z2600,Z2600⟩,⟨Z3458,Z6745,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z854 65),(R Z4529 u103 103),Z7830,(R u65 Z854 65)⟩,⟨Z2030,(R Z5206 u90 90),Z2030,Z2030⟩,⟨(R u117 Z2750 117),Z5958,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3683,Z6888,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3970,(R Z7140 u95 95),(R u68 Z168 68)⟩,⟨Z1132,Z4730,Z1132,Z1132⟩,⟨(R u106 Z2271 106),(R Z5390 u90 90),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3002 57),Z6336,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4170,(R (R Z7425 u88 88) u95 95),(R u65 Z422 65)⟩,⟨(R Z1496 u95 95),(R Z4868 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2446 79),Z5586,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u64 Z3270 64),(R Z6586 u95 95),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z662,(R Z4374 u102 102),(R Z7603 u95 95),Z662⟩,⟨(R u4 Z1831 4),(R Z5133 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z5796,Z2649,Z2649⟩,⟨Z3538,Z6775,Z3538,Z3538⟩⟩,⟨⟨(R Z915 u90 90),Z4596,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5257 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2806,Z6016,Z2806,Z2806⟩,⟨Z3739,Z6941,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7006 u95 95),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),Z4641,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2186 106),Z5295,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),(R Z6134 u95 95),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨Z228,(R Z4017 u78 78),(R Z7228 u88 88),Z228⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4776 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2325,(R (R Z5521 u102 102) u103 103),Z2325,Z2325⟩,⟨Z3072,Z6408,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z532 79),Z4221,Z7490,(R u79 Z532 79)⟩,⟨(R u27 Z1564 27),(R Z4893 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2482,(R Z5691 u102 102),Z2482,Z2482⟩,⟨Z3373,Z6666,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z744 79),Z4418,(R (R Z7655 u88 88) u95 95),(R u79 Z744 79)⟩,⟨(R u53 Z1879 53),Z5167,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2704 120),Z5826,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3581,Z6802,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3858,Z7066,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z4666,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2217,(R Z5333 u90 90),Z2217,Z2217⟩,⟨(R u121 Z2933 121),Z6214,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4042 u78 78),Z7305,(R u79 Z321 79)⟩,⟨(R u27 Z1346 27),(R (R Z4797 u78 78) u90 90),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2358,(R Z5541 u103 103),Z2358,Z2358⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6456 u88 88),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4249,Z7528,(R u68 Z583 68)⟩,⟨(R u65 Z1700 65),Z5071,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5722 u103 103),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,Z6727,Z3422,Z3422⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4502 u102 102),Z7757,(R u96 (R u79 Z790 79) 96)⟩,⟨Z1949,Z5190,Z1949,Z1949⟩,⟨(R u53 Z2736 53),Z5851,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3642,(R Z6848 u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3884,(R Z7108 u88 88),(R u4 Z156 4)⟩,⟨Z1098,Z4698,Z1098,Z1098⟩,⟨Z2241,(R (R Z5366 u90 90) u103 103),Z2241,Z2241⟩,⟨(R u57 Z2951 57),Z6298,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4156,(R Z7364 u95 95),(R u68 Z371 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z4843 u78 78) u102 102),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2412,Z5569,Z2412,Z2412⟩,⟨(R Z3208 u128 128),Z6524,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4292 u90 90),(R Z7576 u88 88),(R u79 Z640 79)⟩,⟨Z1799,Z5107,Z1799,Z1799⟩,⟨Z2608,(R Z5744 u103 103),Z2608,Z2608⟩,⟨Z3472,(R Z6752 u88 88),Z3472,Z3472⟩⟩,⟨⟨Z875,(R Z4542 u103 103),Z875,Z875⟩,⟨Z2052,Z5226,Z2052,Z2052⟩,⟨(R u53 Z2758 53),Z5972,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3719,Z6897,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3982 u78 78),Z7145,(R u68 Z172 68)⟩,⟨Z1146,(R Z4754 u78 78),Z1146,Z1146⟩,⟨(R u106 Z2281 106),(R Z5395 u90 90),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6358,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4182,(R Z7431 u88 88),(R u65 Z430 65)⟩,⟨Z1500,(R Z4874 u78 78),Z1500,Z1500⟩,⟨(R u64 Z2457 64),(R (R Z5660 u102 102) u103 103),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z6594 u95 95),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨Z666,Z4388,(R (R Z7634 u88 88) u95 95),Z666⟩,⟨(R u4 Z1837 4),(R Z5139 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,Z5801,Z2662,Z2662⟩,⟨Z3545,Z6780,Z3545,Z3545⟩⟩,⟨⟨Z950,Z4610,Z950,Z950⟩,⟨(R u121 Z2126 121),(R Z5265 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2820 53),Z6042,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3758,(R Z6950 u95 95),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z6967,(R u1 Z14 1)⟩,⟨(R Z968 u91 91),Z4618,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 Z2173 106),Z5282,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6068 u95 95),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3993 u78 78),Z7189,(R u1 Z180 1)⟩,⟨(R Z1178 u88 88),(R Z4761 u78 78),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2295,(R Z5401 u90 90),Z2295,Z2295⟩,⟨(R u121 Z3027 121),Z6370,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z452,Z4188,(R Z7455 u95 95),Z452⟩,⟨Z1509,(R Z4880 u78 78),Z1509,Z1509⟩,⟨Z2463,(R Z5677 u102 102),Z2463,Z2463⟩,⟨Z3331,Z6618,Z3331,Z3331⟩⟩,⟨⟨Z672,Z4394,(R (R Z7643 u88 88) u95 95),Z672⟩,⟨(R u68 Z1854 68),(R Z5145 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,Z5810,Z2669,Z2669⟩,⟨Z3551,Z6788,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,Z7048,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z4649,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2194,Z5302,Z2194,Z2194⟩,⟨(R u57 Z2920 57),Z6174,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4024 u78 78),(R Z7261 u95 95),(R Z275 u78 78)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4782 u78 78),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2342,(R Z5527 u102 102),Z2342,Z2342⟩,⟨Z3092,Z6418,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z554 4),Z4228,(R Z7501 u88 88),(R u4 Z554 4)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z4902 u78 78),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2491,(R Z5697 u102 102),Z2491,Z2491⟩,⟨Z3384,Z6692,Z3384,Z3384⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4481 u102 102),(R Z7697 u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1929,Z5173,Z1929,Z1929⟩,⟨(R u53 Z2721 53),Z5835,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3593,(R Z6819 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,Z7076,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),Z4673,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2223,(R Z5339 u90 90),Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z6234,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4122,Z7328,(R u4 Z340 4)⟩,⟨(R u27 Z1358 27),(R Z4818 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u106 Z2375 106),Z5556,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6470 u88 88),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4258 u90 90),(R Z7536 u95 95),(R u68 Z592 68)⟩,⟨(R Z1736 u42 42),(R Z5079 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2560,(R Z5727 u103 103),Z2560,Z2560⟩,⟨Z3430,(R Z6736 u88 88),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z804 96),(R Z4517 u103 103),(R Z7779 u95 95),(R u96 Z804 96)⟩,⟨Z1988,(R (R Z5197 u90 90) u103 103),Z1988,Z1988⟩,⟨(R u117 Z2741 117),Z5861,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3672,(R Z6854 u95 95),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3892,(R Z7115 u88 88),(R u68 Z161 68)⟩,⟨Z1121,Z4706,Z1121,Z1121⟩,⟨(R Z2264 u42 42),(R (R Z5372 u90 90) u103 103),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6314 u95 95),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4162,Z7398,(R u1 Z389 1)⟩,⟨Z1471,(R (R Z4850 u78 78) u103 103),Z1471,Z1471⟩,⟨Z2428,Z5575,Z2428,Z2428⟩,⟨Z3237,Z6550,Z3237,Z3237⟩⟩,⟨⟨Z655,(R Z4305 u90 90),Z7586,Z655⟩,⟨(R Z1816 u103 103),Z5113,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2623,(R Z5752 u103 103),Z2623,Z2623⟩,⟨Z3495,Z6766,Z3495,Z3495⟩⟩,⟨⟨Z888,(R Z4550 u103 103),Z888,Z888⟩,⟨(R u57 Z2095 57),Z5233,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2763 53),(R Z5994 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3729,Z6919,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R Z6978 u88 88),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z4622,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2178 106),Z5286,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u120 Z2891 120),Z6094,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4002 u78 78) u102 102),Z7202,(R u65 Z206 65)⟩,⟨Z1185,(R Z4766 u78 78),Z1185,Z1185⟩,⟨Z2316,(R Z5407 u90 90),Z2316,Z2316⟩,⟨(R u121 Z3039 121),Z6386,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4200,(R Z7459 u95 95),(R Z466 u42 42)⟩,⟨Z1519,(R Z4884 u78 78),Z1519,Z1519⟩,⟨(R u64 Z2470 64),(R Z5681 u102 102),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3341,Z6640,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z732 79),Z4400,(R Z7647 u88 88),(R u79 Z732 79)⟩,⟨(R u68 Z1862 68),Z5158,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2693 120),Z5817,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3568,Z6793,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3833,Z7057,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),Z4654,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2202,Z5310,Z2202,Z2202⟩,⟨(R u57 Z2926 57),(R Z6188 u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4029 u78 78),(R Z7295 u88 88),(R (R Z280 u78 78) u102 102)⟩,⟨Z1305,(R (R (R Z4788 u78 78) u90 90) u103 103),Z1305,Z1305⟩,⟨Z2347,(R Z5533 u103 103),Z2347,Z2347⟩,⟨(R Z3099 u128 128),Z6432,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4233,(R Z7508 u88 88),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z5061 u102 102),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2502,(R Z5705 u102 102),Z2502,Z2502⟩,⟨Z3390,Z6718,Z3390,Z3390⟩⟩,⟨⟨Z773,(R Z4485 u102 102),(R Z7701 u95 95),Z773⟩,⟨Z1937,Z5178,Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z5840,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3613,(R Z6825 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3877,Z7080,(R u4 Z149 4)⟩,⟨Z1079,Z4685,Z1079,Z1079⟩,⟨Z2232,(R (R Z5356 u90 90) u102 102),Z2232,Z2232⟩,⟨(R u121 Z2943 121),Z6256,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4134,(R Z7338 u88 88),(R u4 Z347 4)⟩,⟨Z1394,(R Z4823 u78 78),Z1394,Z1394⟩,⟨Z2401,Z5560,Z2401,Z2401⟩,⟨(R u64 Z3174 64),(R Z6484 u88 88),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z607,(R Z4281 u90 90),(R Z7567 u88 88),Z607⟩,⟨(R Z1761 u102 102),(R Z5083 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2583,(R Z5732 u103 103),Z2583,Z2583⟩,⟨Z3454,Z6742,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z845 65),(R Z4522 u103 103),(R Z7791 u95 95),(R u65 Z845 65)⟩,⟨Z2001,(R Z5202 u90 90),Z2001,Z2001⟩,⟨(R u117 Z2745 117),Z5868,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3679,Z6871,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3950,(R Z7137 u95 95),(R u68 Z165 68)⟩,⟨Z1127,Z4724,Z1127,Z1127⟩,⟨(R Z2268 u42 42),(R Z5387 u90 90),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z2999,Z6330,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z415 65),Z4166,(R Z7414 u95 95),(R u65 Z415 65)⟩,⟨Z1479,(R (R Z4856 u78 78) u103 103),Z1479,Z1479⟩,⟨(R u79 Z2437 79),Z5580,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3263 u95 95),(R Z6578 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z659,(R Z4310 u90 90),(R Z7599 u95 95),Z659⟩,⟨(R u4 Z1825 4),(R Z5130 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,Z5793,Z2645,Z2645⟩,⟨Z3531,(R Z6770 u95 95),Z3531,Z3531⟩⟩,⟨⟨(R Z911 u90 90),Z4590,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5250 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2784 117),Z6009,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3735,Z6933,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,Z6989,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),Z4628,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2183 106),Z5291,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6118,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4013 u78 78),Z7221,(R u65 Z218 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4772 u78 78) u102 102),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2321,(R Z5415 u90 90),Z2321,Z2321⟩,⟨(R u64 Z3069 64),(R Z6402 u88 88),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u79 Z520 79),Z4217,Z7471,(R u79 Z520 79)⟩,⟨Z1535,(R Z4889 u78 78),Z1535,Z1535⟩,⟨(R u64 Z2474 64),(R Z5686 u102 102),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3355,Z6654,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z738 79),Z4413,(R (R Z7652 u88 88) u95 95),(R u79 Z738 79)⟩,⟨Z1871,Z5164,Z1871,Z1871⟩,⟨(R u120 Z2699 120),Z5822,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3577,Z6798,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3840,Z7063,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),Z4663,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2212,(R (R Z5329 u90 90) u103 103),Z2212,Z2212⟩,⟨(R u121 Z2930 121),Z6202,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4038 u78 78),Z7302,(R Z306 u15 15)⟩,⟨Z1312,(R (R Z4793 u78 78) u90 90),Z1312,Z1312⟩,⟨Z2352,(R Z5537 u103 103),Z2352,Z2352⟩,⟨(R Z3104 u128 128),(R Z6450 u88 88),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4245,Z7518,(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),Z5067,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),(R Z5718 u103 103),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3417,(R Z6722 u95 95),Z3417,Z3417⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4493 u102 102),Z7728,(R (R Z782 u15 15) u32 32)⟩,⟨Z1946,Z5184,Z1946,Z1946⟩,⟨(R u53 Z2731 53),Z5845,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3633,(R Z6839 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3881,(R Z7098 u95 95),(R u4 Z153 4)⟩,⟨Z1093,Z4690,Z1093,Z1093⟩,⟨Z2238,(R (R Z5362 u90 90) u102 102),Z2238,Z2238⟩,⟨(R u57 Z2947 57),Z6280,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4145 u103 103),Z7349,(R u68 Z361 68)⟩,⟨(R Z1420 u32 32),(R (R Z4840 u78 78) u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2406,Z5565,Z2406,Z2406⟩,⟨(R Z3205 u128 128),Z6506,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4286 u90 90),(R Z7573 u88 88),(R u79 Z637 79)⟩,⟨Z1787,(R Z5103 u102 102),Z1787,Z1787⟩,⟨Z2601,(R Z5737 u103 103),Z2601,Z2601⟩,⟨Z3469,Z6746,Z3469,Z3469⟩⟩,⟨⟨Z859,(R Z4530 u103 103),Z7837,Z859⟩,⟨Z2031,(R Z5207 u90 90),Z2031,Z2031⟩,⟨(R u117 Z2751 117),Z5962,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3684,(R Z6889 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3977 u78 78),(R Z7141 u95 95),(R u68 Z169 68)⟩,⟨Z1134,Z4732,Z1134,Z1134⟩,⟨(R u106 Z2272 106),(R Z5391 u90 90),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6340,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4172,(R Z7428 u88 88),(R u65 Z424 65)⟩,⟨(R Z1497 u95 95),(R Z4869 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2448 u103 103),(R (R Z5654 u102 102) u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u64 Z3276 64),(R Z6588 u95 95),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z663,(R Z4378 u103 103),Z7616,Z663⟩,⟨(R u4 Z1833 4),(R Z5135 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,Z5797,Z2659,Z2659⟩,⟨Z3539,Z6776,Z3539,Z3539⟩⟩,⟨⟨(R Z916 u90 90),Z4597,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u121 Z2121 121),(R Z5259 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2817 53),Z6018,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3741,Z6944,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3801,(R Z7007 u95 95),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),Z4642,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2187 106),Z5296,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2914 57),Z6138,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z242,(R Z4018 u78 78),(R (R Z7229 u88 88) u95 95),Z242⟩,⟨(R u57 Z1242 57),(R Z4777 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2328,(R Z5523 u102 102),Z2328,Z2328⟩,⟨Z3076,Z6410,Z3076,Z3076⟩⟩,⟨⟨(R Z543 u91 91),Z4222,Z7491,(R Z543 u91 91)⟩,⟨(R u27 Z1566 27),(R Z4895 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2484,(R Z5692 u102 102),Z2484,Z2484⟩,⟨Z3375,Z6676,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),Z4420,(R (R Z7656 u88 88) u95 95),(R u79 Z746 79)⟩,⟨(R u53 Z1885 53),Z5169,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2705 120),Z5827,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3585,Z6803,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3860,Z7069,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),Z4669,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2219,(R Z5334 u90 90),Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z6218,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4044 u78 78),Z7307,(R Z330 u103 103)⟩,⟨(R u27 Z1347 27),(R (R Z4798 u78 78) u90 90),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2362,Z5551,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6458 u88 88) u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4250,Z7529,(R u68 Z586 68)⟩,⟨Z1706,Z5072,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5723 u103 103),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,Z6732,Z3424,Z3424⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4505 u102 102),Z7761,(R u96 (R u79 Z792 79) 96)⟩,⟨Z1950,Z5191,Z1950,Z1950⟩,⟨(R u117 Z2737 117),Z5852,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3645,(R Z6850 u95 95),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3885,(R (R Z7109 u88 88) u95 95),(R u4 Z157 4)⟩,⟨Z1100,Z4701,Z1100,Z1100⟩,⟨Z2242,(R (R Z5367 u90 90) u103 103),Z2242,Z2242⟩,⟨(R u57 Z2953 57),(R Z6302 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4157,(R Z7366 u95 95),(R u68 Z373 68)⟩,⟨Z1447,(R (R Z4844 u78 78) u102 102),Z1447,Z1447⟩,⟨Z2413,Z5570,Z2413,Z2413⟩,⟨Z3211,Z6526,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z641 79),(R Z4293 u90 90),Z7578,(R u79 Z641 79)⟩,⟨Z1805,Z5108,Z1805,Z1805⟩,⟨Z2609,(R Z5745 u103 103),Z2609,Z2609⟩,⟨Z3473,(R Z6755 u95 95),Z3473,Z3473⟩⟩,⟨⟨Z879,(R Z4545 u103 103),Z879,Z879⟩,⟨(R u120 Z2073 120),Z5227,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u53 Z2759 53),(R Z5982 u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3722,Z6898,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3984 u78 78),Z7150,(R u68 Z173 68)⟩,⟨Z1151,(R (R Z4756 u78 78) u102 102),Z1151,Z1151⟩,⟨(R u106 Z2282 106),(R Z5396 u90 90),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3013 57),Z6362,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4184,(R Z7432 u88 88),(R u65 Z431 65)⟩,⟨Z1505,(R Z4875 u78 78),Z1505,Z1505⟩,⟨Z2458,(R (R Z5661 u102 102) u103 103),Z2458,Z2458⟩,⟨Z3319,Z6602,Z3319,Z3319⟩⟩,⟨⟨Z667,Z4389,(R Z7637 u88 88),Z667⟩,⟨(R u4 Z1838 4),(R Z5140 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,Z5805,Z2663,Z2663⟩,⟨Z3546,(R Z6781 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z956,Z4612,Z956,Z956⟩,⟨(R u121 Z2128 121),(R Z5266 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2821 53),Z6050,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3761,Z6956,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34685 ok34685)
