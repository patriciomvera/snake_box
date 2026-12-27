import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s41469 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 972874287273410608) (lf 90117)) (node (lf 1368103) (lf 1144031962157006934) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 963872582355566650) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 64328477483045) (lf 1022439175700070488) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1646725) (lf 3211609) (lf 1153049058962374692) (lf 1646725)) (node (lf 15906349197) (lf 810743593928343582) (lf 15906349197) (lf 15906349197)) (node (lf 51132458639373) (lf 8412697199984778100822) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958125) (lf 7674521152677973508110) (lf 1958125) (lf 1958125))) (node (node (lf 1812111379) (lf 95666437472286) (lf 1153040264479834172) (lf 1812111379)) (node (lf 33538930286629) (lf 1144039658134208542) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564352197) (lf 1135033558256975974) (lf 14564352197) (lf 14564352197)) (node (lf 1859795) (lf 1044923084413141012) (lf 1859795) (lf 1859795))) (node (node (lf 14698111115) (lf 98965106982964) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 7527109350565335220276) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909840411) (lf 138003206111320) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304224653533) (lf 1153030366324899862) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1138823) (lf 3260709) (lf 972880884343177276) (lf 1138823)) (node (lf 2751782949) (lf 1144034161180262490) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 1026922977138868282) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 7674521151578461880332) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 3490145) (lf 1153049059096592422) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 1026919677798285342) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1117010363386036310) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 855771899660582926) (lf 7584194661) (lf 7584194661))) (node (node (lf 1243022085866012676) (lf 6442696711) (lf 1153043563551637572) (lf 1243022085866012676)) (node (lf 846777897163571348) (lf 8412526041208705155118) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232775720983) (lf 124805308334094) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 7969930269934786052116) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832378005) (lf 963872583899070522) (lf 14832378005) (lf 14832378005)) (node (lf 8389107765) (lf 9298077846437966217268) (lf 8389107765) (lf 8389107765)) (node (lf 53332555817037) (lf 1022424878693253158) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304358887615) (lf 936836693758705690) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1220741) (lf 3391803) (lf 999906880153960516) (lf 1220741)) (node (lf 15637749925) (lf 125351842578439) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 963882477960216652) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755045) (lf 999887087602483212) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1679501) (lf 3441009) (lf 7674728336952530599984) (lf 1679501)) (node (lf 8781442908838841073806) (lf 963882476215304222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065159878) (lf 1035947768579670106) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523735143) (lf 1153024868229808142) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777027746147745798) (lf 139646432690183) (lf 1153043564893814872) (lf 10256777027746147745798)) (node (lf 12819161239) (lf 8043699246124900122670) (lf 12819161239) (lf 12819161239)) (node (lf 122609976631447) (lf 140752723279892) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543862660726840) (lf 738678309885607958) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 52228882915351) (lf 1144016568994218042) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 1026919677798645812) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 1022424880169648188) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 8117423161029972967450) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335877) (lf 3342661) (lf 140752253616220) (lf 335877)) (node (lf 12550758563) (lf 1144040758250029158) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 1144026463994642508) (lf 6107521091) (lf 6107521091)) (node (lf 1117020816129425576) (lf 1153024868095590412) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3288473613) (lf 3375485) (lf 8117450199120411656248) (lf 3288473613)) (node (lf 3959840803) (lf 1026940568519524382) (lf 3959840803) (lf 3959840803)) (node (lf 14027432081) (lf 136347495825504) (lf 14027432081) (lf 14027432081)) (node (lf 974965) (lf 720658413683654676) (lf 974965) (lf 974965))) (node (node (lf 12416393365) (lf 95666438012974) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 1035923578652721198) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882121) (lf 124805576917028) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058409375531192) (lf 6789194535126662774806) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 11476983971) (lf 1144026464464650316) (lf 11476983971) (lf 11476983971)) (node (lf 175926021685296) (lf 1135006070466281524) (lf 175926021685296) (lf 175926021685296)) (node (lf 139652943790294) (lf 1022439174357893188) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178765) (lf 999889287967916068) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3293463) (lf 140749300826160) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1026940570868416602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495683) (lf 981886979791339578) (lf 13490495683) (lf 13490495683)) (node (lf 107598382910851810972958756) (lf 140754334482524) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1384601) (lf 3359067) (lf 1153018272770555942) (lf 1384601)) (node (lf 1062952877965000844) (lf 981880382318559262) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912724082885) (lf 9298140915524447191126) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941675) (lf 720660612304289806) (lf 1941675) (lf 1941675))) (node (node (lf 12013707411) (lf 98965106622494) (lf 1153049060572987452) (lf 12013707411)) (node (lf 64325524299797) (lf 1144040757645852702) (lf 64325524299797) (lf 64325524299797)) (node (lf 14161584277) (lf 9372081023002843512934) (lf 14161584277) (lf 14161584277)) (node (lf 8389599349) (lf 6936768486617095995412) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797013) (lf 98964972896308) (lf 10805797013) (lf 10805797013)) (node (lf 105015911276715) (lf 8486340042399976734772) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584816600607743361050) (lf 138003608764510) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153060609606910140) (lf 1153035863883120662) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1204363) (lf 3227943) (lf 140750106132540) (lf 1204363)) (node (lf 3288670245) (lf 126452897726560) (lf 3288670245) (lf 3288670245)) (node (lf 15503777987) (lf 9150620990736868098106) (lf 15503777987) (lf 15503777987)) (node (lf 135805324288199) (lf 1153006176397639692) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13624369291) (lf 3424613) (lf 8560118009296671146032) (lf 13624369291)) (node (lf 105015240155303) (lf 1135006070465789982) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415695) (lf 9372062999808240975958) (lf 14027415695) (lf 14027415695)) (node (lf 7315693645) (lf 990879888481943566) (lf 7315693645) (lf 7315693645))) (node (node (lf 12147925139) (lf 126452897726494) (lf 1153035867104346182) (lf 12147925139)) (node (lf 12819308723) (lf 9297969756748374245422) (lf 12819308723) (lf 12819308723)) (node (lf 103367511432038939215151126) (lf 1022438071222370318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040055) (lf 8560280123490093989908) (lf 2040055) (lf 2040055))) (node (node (lf 12684796045) (lf 102263641866298) (lf 12684796045) (lf 12684796045)) (node (lf 16980091067) (lf 8412679166894570913844) (lf 16980091067) (lf 16980091067)) (node (lf 1567305453124927564) (lf 1022420481317765168) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 140203773386943) (lf 1044923084815794202) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 122887) (lf 3522875) (lf 990900780410830918) (lf 122887)) (node (lf 8560118009301034123428) (lf 1117018060974129252) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399367) (lf 981896875395989580) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227529) (lf 6789194529629104635916) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81604190059559036492267526) (lf 3539313) (lf 8117504237917893689392) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 112157702848542) (lf 1450033) (lf 1450033)) (node (lf 1071978771065127054) (lf 1144034160576168026) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958119) (lf 8560145012202737745934) (lf 1958119) (lf 1958119))) (node (node (lf 1253401) (lf 837765197128482862) (lf 1153049062854688862) (lf 1253401)) (node (lf 855785096216887446) (lf 9371864819434403758126) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804653068439) (lf 1022424877619511318) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956299961) (lf 846764700942696470) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 34636696838159) (lf 112159112298572) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216607263) (lf 1135006070466150452) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825498701911) (lf 1130524465366270012) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293443) (lf 1153035864151556122) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598033) (lf 3293511) (lf 8560036937906308562980) (lf 598033)) (node (lf 11879669901) (lf 138547391594608) (lf 11879669901) (lf 11879669901)) (node (lf 14698520779) (lf 9298185946023162839116) (lf 14698520779) (lf 14698520779)) (node (lf 1117020815994978472) (lf 8560226075896518934540) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10805715087) (lf 3473789) (lf 8560280143281303289912) (lf 10805715087)) (node (lf 12148170915) (lf 1135026961187029022) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 1144050653250650208) (lf 5839151171) (lf 5839151171)) (node (lf 974931) (lf 738678309751390228) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 1116988374160179246) (lf 14564139161) (lf 14564139161)) (node (lf 136901614280873) (lf 8486529190285791756334) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900403601495359512) (lf 124806919094328) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007675) (lf 7969786155846221561878) (lf 1007675) (lf 1007675))) (node (node (lf 1351717) (lf 981902375571374166) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 9372080995515052818484) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800657) (lf 1022431477910601798) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326221) (lf 828753601639153702) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548875) (lf 3244315) (lf 936849888300892216) (lf 548875)) (node (lf 127005338443943) (lf 119855693824090) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758963909) (lf 9298140900131284402234) (lf 13758963909) (lf 13758963909)) (node (lf 128108474179749) (lf 140754334580840) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 3539291) (lf 1153025969352065062) (lf 1138699)) (node (lf 34637904994347) (lf 1116988373152940062) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724033677) (lf 117655261151318) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 8117261024846317568014) (lf 1958059) (lf 1958059))) (node (node (lf 14161207443) (lf 112159112134686) (lf 8191345265104976052286) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 1135043453861691422) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832672917) (lf 9372081032898448162936) (lf 14832672917) (lf 14832672917)) (node (lf 8389566517) (lf 8560117993903508357140) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094669) (lf 1116991672695062580) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029082) (lf 9371783757939645825076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066907) (lf 17181925536) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529118) (lf 1153043560464629782) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3457327) (lf 972881983854805054) (lf 1597587)) (node (lf 7046832169) (lf 136348502524000) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 1135009369001164858) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 828750301762093068) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797105876965343236) (lf 3457383) (lf 7305757426680649449520) (lf 9887797105876965343236)) (node (lf 131404458762415) (lf 981886979388424222) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845521) (lf 119854284406874) (lf 16040845521) (lf 16040845521)) (node (lf 1941733) (lf 1153011674090078222) (lf 1941733) (lf 1941733))) (node (node (lf 1253525) (lf 9060614174) (lf 1153043563685855302) (lf 1253525)) (node (lf 12819308695) (lf 837765194645454894) (lf 12819308695) (lf 12819308695)) (node (lf 119311441748119) (lf 124805308383252) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 1153049057888632852) (lf 16577781975) (lf 16577781975))) (node (node (lf 846764701211852940) (lf 102262098051077) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16980091061) (lf 9371909858729212428340) (lf 16980091061) (lf 16980091061)) (node (lf 1810651) (lf 1130531061630828592) (lf 1810651) (lf 1810651)) (node (lf 9408965512754617893054) (lf 7010555466210603302938) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1171591) (lf 3473729) (lf 990906277968969808) (lf 1171591)) (node (lf 3959775243) (lf 1144039658738401380) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 9150566957436944203852) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205487591464) (lf 8117360102938608271372) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9731956875) (lf 3375481) (lf 1153042462697816112) (lf 9731956875)) (node (lf 7583703081) (lf 981902372551442462) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 1035953265466703968) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958063) (lf 8117504219226196017166) (lf 1958063) (lf 1958063))) (node (node (lf 3825410069) (lf 963865986695086126) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287171734) (lf 9150548926545760272430) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061571222) (lf 1022439171270885398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 936836693490270230) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10551960982613777399830) (lf 1035940073541779532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 9150611980239078457396) (lf 17114325167) (lf 17114325167)) (node (lf 52232909938719) (lf 140754334220348) (lf 52232909938719) (lf 52232909938719)) (node (lf 3547567) (lf 747687708834709540) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3178833) (lf 1153018272636338212) (lf 79791760605869320014184452)) (node (lf 12685025445) (lf 139647037456496) (lf 12685025445) (lf 12685025445)) (node (lf 1663115) (lf 9371981929517390020684) (lf 1663115) (lf 1663115)) (node (lf 892971) (lf 1153043559793541132) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 3383707) (lf 7674701321951836094524) (lf 11879456909)) (node (lf 1466515) (lf 7516979230) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 9371981942711529554020) (lf 1728707) (lf 1728707)) (node (lf 111830139851395718072385586) (lf 846764700808478740) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437673615371) (lf 1144009971924451374) (lf 32437673615371) (lf 32437673615371)) (node (lf 34638710399003) (lf 9150620984139798331438) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384921) (lf 124807321747518) (lf 14564384921) (lf 14564384921)) (node (lf 2056379) (lf 8117414151631694954518) (lf 2056379) (lf 2056379))) (node (node (lf 10773348927598900822020) (lf 1035945570965700694) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 8486421110491804434490) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315920) (lf 140752723689542) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260687) (lf 1044926383753330726) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 140749837697080) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1135026961925505114) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 1116994970223116346) (lf 56630687899719) (lf 56630687899719)) (node (lf 1044961022799544484) (lf 6493920523659648335884) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9597722763) (lf 3318163) (lf 1153040263003439142) (lf 9597722763)) (node (lf 25841409253391) (lf 918833285130780702) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 8486529212276024311894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 747685508603494414) (lf 2056363) (lf 2056363))) (node (node (lf 1220629) (lf 119855693643806) (lf 8560181070686570725444) (lf 1220629)) (node (lf 99517816152213) (lf 7527082325669036064814) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960373522580) (lf 1022425976460066828) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121147495) (lf 8560136008302017871892) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832328845) (lf 1144013270459334708) (lf 14832328845) (lf 14832328845)) (node (lf 1548349) (lf 8412634130898297126964) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 1022425978070679588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457101795695841518534718) (lf 828750302701617178) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 172037) (lf 3178809) (lf 140750240350270) (lf 172037)) (node (lf 12416524455) (lf 139647037456480) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 8043744298613848326220) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 891800696545394700) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13758472331) (lf 3457387) (lf 8191201142220318539824) (lf 13758472331)) (node (lf 105015105904783) (lf 102262098051102) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966939791) (lf 1026940569324912730) (lf 14966939791) (lf 14966939791)) (node (lf 1957999) (lf 7010555459613533536270) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 138546786844679) (lf 1153042464845299792) (lf 47830836387863)) (node (lf 16577405079) (lf 9150422825756193669166) (lf 16577405079) (lf 16577405079)) (node (lf 135804250415303) (lf 1022420479438716948) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 7674539171474529533974) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 990895282450497676) (lf 1116994971229945914) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228341791) (lf 981883682330198068) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 1022424879901212728) (lf 16980353229) (lf 16980353229)) (node (lf 141304291885304) (lf 7010609509406131847194) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 139271) (lf 3195205) (lf 1044953871544025176) (lf 139271)) (node (lf 1400971) (lf 1117019160485757030) (lf 1400971) (lf 1400971)) (node (lf 15638143177) (lf 1035940071327137868) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 8117396131735627300876) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187857) (lf 3473785) (lf 8560136028093227171896) (lf 1187857)) (node (lf 11879702673) (lf 1117010363385823262) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632368042000) (lf 1144039658134208608) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488510992432) (lf 8560280120191559106574) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 95666572099630) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 981880383795314734) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 1022420479841370138) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186392) (lf 1044923084547358742) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2617548835) (lf 1117004866834595916) (lf 2617548835) (lf 2617548835)) (node (lf 4228325425) (lf 9150620987438333214772) (lf 4228325425) (lf 4228325425)) (node (lf 14967070935) (lf 1022425980218163268) (lf 14967070935) (lf 14967070935)) (node (lf 3227913) (lf 855774099891798052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646727) (lf 3342673) (lf 1153025969217847332) (lf 1646727)) (node (lf 15906349233) (lf 1144050653250650119) (lf 15906349233) (lf 15906349233)) (node (lf 42336231399437) (lf 9298276018015710412876) (lf 42336231399437) (lf 42336231399437)) (node (lf 811083) (lf 1153002877996924942) (lf 811083) (lf 811083))) (node (node (lf 14027202705) (lf 3506559) (lf 1153029269363392572) (lf 14027202705)) (node (lf 31339638579237) (lf 1035953265466703902) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 9298276031209849946212) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 936836693356052500) (lf 2023603) (lf 2023603))) (node (node (lf 10404368998033136959498) (lf 963869285229969460) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94905178124558541550665770) (lf 1144009971320356910) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711884953) (lf 124807858618438) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347516) (lf 8117423158830949711894) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12148088997) (lf 1117010364392734806) (lf 12148088997) (lf 12148088997)) (node (lf 55530236715075) (lf 9371864826031473524794) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892579) (lf 1130531063778312272) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 855780696961564720) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 990888685782925360) (lf 155653)) (node (lf 56628003282983) (lf 119855693693018) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940559313576148996) (lf 9150548933142830039098) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731139018789) (lf 140752723837016) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1253521) (lf 3227993) (lf 6789194543922755797030) (lf 1253521)) (node (lf 846773498378748044) (lf 837765192095219742) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100344827939109294114947140) (lf 8486484176279750525014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941731) (lf 8117243010447808053262) (lf 1941731) (lf 1941731))) (node (node (lf 1812127763) (lf 95660598870023) (lf 8191345264005464424508) (lf 1812127763)) (node (lf 33538930286613) (lf 126451354222622) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564352149) (lf 1144040757645934694) (lf 14564352149) (lf 14564352149)) (node (lf 1859763) (lf 140748226986004) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 1026919680013271092) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559987) (lf 8043618184630142189620) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357961290) (lf 124809335013468) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224653501) (lf 7969930271034297679894) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1204359) (lf 3309861) (lf 990895282852692028) (lf 1204359)) (node (lf 3288670247) (lf 125353251864672) (lf 3288670247) (lf 3288670247)) (node (lf 12027736550504451858438) (lf 9298185936127558189114) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214782563847118798886) (lf 8559964867118130970636) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3514795) (lf 6936804530807277813808) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 1035926877187244062) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 1135024762163953750) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 882793497424855054) (lf 8389533805) (lf 8389533805))) (node (node (lf 1243022086067363844) (lf 9060483102) (lf 1153049061109858372) (lf 1243022086067363844)) (node (lf 828761849185206420) (lf 8486313017503677579310) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106488855) (lf 1022408384407977998) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 8560226080294565445652) (lf 17114800375) (lf 17114800375))) (node (node (lf 12684894349) (lf 981886982274367546) (lf 12684894349) (lf 12684894349)) (node (lf 12685107381) (lf 9371864822732938641460) (lf 12685107381) (lf 12685107381)) (node (lf 68725987057755) (lf 1022425978204897318) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304358756543) (lf 972865490777735194) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1351813) (lf 3440955) (lf 1044942876427747396) (lf 1351813)) (node (lf 12416589993) (lf 125353386180708) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 9150548943038434689100) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498697) (lf 1044923083876270092) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1171471) (lf 3457393) (lf 8117450194722365145136) (lf 1171471)) (node (lf 8781505959783715651726) (lf 981896874993221662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 999913480043151502) (lf 9371981937213971415130) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7449927727) (lf 7674701296663068655630) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429659287) (lf 139647037456414) (lf 1153049062452035672) (lf 14429659287)) (node (lf 16577454247) (lf 918829987938271278) (lf 16577454247) (lf 16577454247)) (node (lf 118211661586583) (lf 140754333892628) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496542763149099064) (lf 747685509140365334) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 34636696870927) (lf 963882479369502796) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576082975) (lf 1035926877187604532) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690034775) (lf 1130517868296405052) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195139) (lf 8191210137324945391642) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598021) (lf 3162439) (lf 1044957170078908510) (lf 598021)) (node (lf 12550758539) (lf 136348368306288) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 8486529206778466173004) (lf 6107521035) (lf 6107521035)) (node (lf 1049465172316979368) (lf 1153025967607234572) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957261) (lf 3391869) (lf 8117504242315940200504) (lf 5435957261)) (node (lf 3959840787) (lf 1035947767908483102) (lf 3959840787) (lf 3959840787)) (node (lf 114912656949392) (lf 138546787516512) (lf 114912656949392) (lf 114912656949392)) (node (lf 958563) (lf 7674521155976508391444) (lf 958563) (lf 958563))) (node (node (lf 14563877013) (lf 95666572230702) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 95665028595758) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882073) (lf 124805711134758) (lf 66526426882073) (lf 66526426882073)) (node (lf 1024123) (lf 6936768487716607623190) (lf 1024123) (lf 1024123))) (node (node (lf 12013854883) (lf 1144026463994478599) (lf 12013854883) (lf 12013854883)) (node (lf 175926021652528) (lf 1144013269855240244) (lf 175926021652528) (lf 175926021652528)) (node (lf 53332690051161) (lf 1044959921273897028) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195149) (lf 1044925284241702948) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548871) (lf 3326231) (lf 846777895753318456) (lf 548871)) (node (lf 10847144904496058220550) (lf 1035947769988956250) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758931139) (lf 8486484160886587736122) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076771388835266596) (lf 140752723886174) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646745) (lf 3391835) (lf 8560118003799113007142) (lf 1646745)) (node (lf 1062952877562298508) (lf 95663954444318) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912724082829) (lf 9371927891819419615318) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 6493947546356924235790) (lf 1958115) (lf 1958115))) (node (node (lf 14161191059) (lf 102258473943045) (lf 8117459209618201296958) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 136347495825438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836805) (lf 1135043453861691504) (lf 14832836805) (lf 14832836805)) (node (lf 8121131109) (lf 7674638249566820237332) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805797005) (lf 98965107114036) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276699) (lf 837768494254080052) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 127558583844968) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606779068) (lf 8560262110191096102934) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1335435) (lf 3260711) (lf 882809991307231294) (lf 1335435)) (node (lf 3825541157) (lf 8926396512) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 9298194943326812946490) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288167) (lf 738678309214519308) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7453250302387237781643) (lf 3457381) (lf 1153022671488221232) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1144013269854748702) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988999) (lf 9372081014206750490710) (lf 14966988999) (lf 14966988999)) (node (lf 8389501005) (lf 999887087736700942) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220755) (lf 7516438533) (lf 1153040265150922822) (lf 1220755)) (node (lf 12416606375) (lf 7527109347266800336942) (lf 12416606375) (lf 12416606375)) (node (lf 103367511432038389123694614) (lf 1044959917650018318) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 1153042460818767892) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832279693) (lf 1026922978682372154) (lf 14832279693) (lf 14832279693)) (node (lf 16980091067) (lf 963869283820683316) (lf 16980091067) (lf 16980091067)) (node (lf 1567320846489067596) (lf 1130506872374657072) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 9445881521099734106334) (lf 140748227035162) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 188423) (lf 3350935) (lf 1044943975939375174) (lf 188423)) (node (lf 1400875) (lf 1135032459349426276) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 8412697194487219961932) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227497) (lf 6936768482219049484300) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9961376916589078724614) (lf 3359091) (lf 1153035865627951152) (lf 9961376916589078724614)) (node (lf 3288719401) (lf 1117004865827602462) (lf 3288719401) (lf 3288719401)) (node (lf 1071978770662473870) (lf 9298276025712291807322) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 1153025967741452302) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 837765197262700590) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270054) (lf 8043744282121173909550) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804116066455) (lf 1022425977131155478) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456473) (lf 855771900197453846) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52228882882575) (lf 112159246516300) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 1144013269855109172) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001951) (lf 1130525564877914172) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326211) (lf 1153042461221421082) (lf 3326211) (lf 3326211)))) (node (node (node (lf 335897) (lf 3342663) (lf 6789194542823244169252) (lf 335897)) (node (lf 12684976293) (lf 138546787516423) (lf 12684976293) (lf 12684976293)) (node (lf 13758980235) (lf 9371972922318135263308) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 1153035863212032012) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 3506557) (lf 1153043562746331192) (lf 11879456911)) (node (lf 12148170899) (lf 1144034160575987742) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 1144052852273938528) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 747685509006147604) (lf 974899) (lf 974899))) (node (node (lf 7969822190145161576596) (lf 1135002772535476270) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614280857) (lf 1026916380069101614) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900407449987383320) (lf 138001058627640) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2072827) (lf 1153018271696814102) (lf 2072827) (lf 2072827))) (node (node (lf 10773132748219717271556) (lf 117656670437462) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13356277955) (lf 7896125300132025040954) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517712) (lf 1022435875957178438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 846768000148668454) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 990893083829436472) (lf 286739)) (node (lf 15503532199) (lf 119854284357639) (lf 15503532199) (lf 15503532199)) (node (lf 15369609413) (lf 9371927876426256826426) (lf 15369609413) (lf 15369609413)) (node (lf 130307497435301) (lf 720654015100207116) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1006739467) (lf 3244381) (lf 8117504232420335550502) (lf 1006739467)) (node (lf 34637904994343) (lf 1135002771930857502) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 1117010363385905238) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 8559982882616152113166) (lf 1859787) (lf 1859787))) (node (node (lf 12013756563) (lf 112159246352414) (lf 1153042463637340222) (lf 12013756563)) (node (lf 101716973740197) (lf 1144050653250650142) (lf 101716973740197) (lf 101716973740197)) (node (lf 120960776290500) (lf 124805308317708) (lf 120960776290500) (lf 120960776290500)) (node (lf 7852564533) (lf 1153022669609173012) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684845205) (lf 1135006071070359604) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 7896125296833490157620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 1022418281489170468) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 1153049058022850582) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597603) (lf 3211569) (lf 990896382364319806) (lf 1597603)) (node (lf 7046897705) (lf 138547391594592) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 1144016568390123578) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 846764700271607820) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1207006482449645572) (lf 3309929) (lf 7674692308155511570480) (lf 1207006482449645572)) (node (lf 131403519221903) (lf 102261024309278) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966988943) (lf 1117012562409160794) (lf 14966988943) (lf 14966988943)) (node (lf 16980484301) (lf 1153012773601722382) (lf 16980484301) (lf 16980484301))) (node (node (lf 12147957909) (lf 136348502523934) (lf 1153049061244076102) (lf 12147957909)) (node (lf 16577454265) (lf 8412553062806469427246) (lf 16577454265) (lf 16577454265)) (node (lf 122610110881991) (lf 137999447916564) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023655) (lf 720660612841160726) (lf 2023655) (lf 2023655))) (node (node (lf 990879889287708812) (lf 102263507779642) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 2072765) (lf 981883681256456244) (lf 2072765) (lf 2072765)) (node (lf 139103053766861) (lf 140752723509296) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304359002361) (lf 7674638252865355120666) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1237127) (lf 3522881) (lf 999913477223727184) (lf 1237127)) (node (lf 1433771) (lf 126452763590758) (lf 1433771) (lf 1433771)) (node (lf 15638012101) (lf 9298140910026889052236) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 1153018271025725452) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11745239183) (lf 3408249) (lf 1153043562209460272) (lf 11745239183)) (node (lf 7583703057) (lf 117654187327518) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418129) (lf 125351842578528) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722499121) (lf 8560226076996030562318) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5972893717) (lf 981880385204600878) (lf 5972893717) (lf 5972893717)) (node (lf 1107989973884518550) (lf 9298122879135705120814) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076770979996205891734) (lf 140754333909014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956185273) (lf 972865490509299734) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10551960982613777399822) (lf 112159112429644) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 139650796044462) (lf 9298185932829023305780) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364451359) (lf 1022424880303865918) (lf 69825364451359) (lf 69825364451359)) (node (lf 3383707) (lf 792723705108496420) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 3211601) (lf 8117396144929766834212) (lf 1187975)) (node (lf 11879620749) (lf 1135043454465704056) (lf 11879620749) (lf 11879620749)) (node (lf 14698504387) (lf 1117004865827897420) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 1153049057351761932) (lf 909411) (lf 909411))) (node (node (lf 14026940557) (lf 3408255) (lf 8191210156016643063868) (lf 14026940557)) (node (lf 12550824099) (lf 136347495694366) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 1117018059967430756) (lf 1728659) (lf 1728659)) (node (lf 2056439) (lf 855771900063236116) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 837768495797583924) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 9298194936729743179822) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762043081) (lf 138001461280830) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072701) (lf 8191201127926667378710) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927599102173188) (lf 1035945571099918422) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14161633475) (lf 918836586081779770) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 1022438075651555408) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 140748629737510) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 855787294031331388) (lf 1138821)) (node (lf 15503581351) (lf 1144034160575987717) (lf 15503581351) (lf 15503581351)) (node (lf 56630687883331) (lf 1135009369001033786) (lf 56630687883331) (lf 56630687883331)) (node (lf 1062975421309026468) (lf 7674512144379207122956) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403029131) (lf 3375457) (lf 8560280133385698639910) (lf 10403029131)) (node (lf 34637770711055) (lf 963869282075574302) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 9371972927815693402198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 792721504877281294) (lf 1663147) (lf 1663147))) (node (node (lf 10182836929063844724740) (lf 119855827861534) (lf 8560226106682844512324) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 7896017207143898185774) (lf 103916265447589) (lf 103916265447589)) (node (lf 120960776175764) (lf 1022431474018287628) (lf 120960776175764) (lf 120960776175764)) (node (lf 8121147479) (lf 1153024868632461332) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832607387) (lf 918836587491065914) (lf 14832607387) (lf 14832607387)) (node (lf 4094124085) (lf 8486421107193269551156) (lf 4094124085) (lf 4094124085)) (node (lf 9224362949183415074970) (lf 1022438072698765348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358953183) (lf 846764701211131930) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 303109) (lf 3277113) (lf 891820489096872004) (lf 303109)) (node (lf 15637749927) (lf 1035953267547095140) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 963882476886474828) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 936836692819181580) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758472331) (lf 3285391) (lf 8560136023695180660784) (lf 13758472331)) (node (lf 105015105872015) (lf 1116994970222805022) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845511) (lf 9150612001129799385178) (lf 16040845511) (lf 16040845511)) (node (lf 7584211047) (lf 7674638246268285353998) (lf 7584211047) (lf 7584211047))) (node (node (lf 47830836371475) (lf 138547525812254) (lf 1153043564356943952) (lf 47830836371475)) (node (lf 12819259559) (lf 9297996778346138517550) (lf 12819259559) (lf 12819259559)) (node (lf 119311441649815) (lf 1022424877485293588) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 8117261029244364079126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 990895282853150860) (lf 1135009369605242938) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8523341883) (lf 9150566944242804670516) (lf 8523341883) (lf 8523341883)) (node (lf 1810637) (lf 140752723574840) (lf 1810637) (lf 1810637)) (node (lf 17249059068) (lf 8191201130125690634266) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 204807) (lf 3227973) (lf 140751985180760) (lf 204807)) (node (lf 11745452195) (lf 1135033558861054054) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 112157703012428) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 1153022669072302092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140973581) (lf 3539321) (lf 1153024871048380472) (lf 1140973581)) (node (lf 97318457376912) (lf 1135024762163740702) (lf 97318457376912) (lf 97318457376912)) (node (lf 12396716465226405969936) (lf 126451354222688) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510795824) (lf 1153042460416114702) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 1026916381478387758) (lf 12416393367) (lf 12416393367)) (node (lf 8120639541) (lf 9150566940944269787182) (lf 8120639541) (lf 8120639541)) (node (lf 53332287348809) (lf 1022424877887946778) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315186360) (lf 140748227002390) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11208532131) (lf 1135019265209892940) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 9298194940028278063156) (lf 4094107697) (lf 4094107697)) (node (lf 140202699612375) (lf 1022431477776384068) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 882795697656070180) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187973) (lf 3408215) (lf 8560226089090658467876) (lf 1187973)) (node (lf 15906250893) (lf 1144050653854679160) (lf 15906250893) (lf 15906250893)) (node (lf 51132727140421) (lf 9372062994310682837068) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 720658413281001486) (lf 811051) (lf 811051))) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 1153030368875036732) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 125351842578462) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698569923) (lf 9372063007504822370404) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 972865490375082004) (lf 2056419) (lf 2056419))) (node (node (lf 12550627475) (lf 981883683739484212) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 9298276001523035996206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 124808529707088) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675216444) (lf 8191210135125922136086) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15369314469) (lf 1135024762768031830) (lf 15369314469) (lf 15369314469)) (node (lf 55530505150531) (lf 8043744288718243676218) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859779) (lf 140751447810128) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 882802294725836848) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 999895885037682736) (lf 548869)) (node (lf 56628003266595) (lf 119855827910746) (lf 56628003266595) (lf 56628003266595)) (node (lf 11953940561512599404548) (lf 9298122885732774887482) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678076773038304280644) (lf 1044959922884509788) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1384593) (lf 3277145) (lf 6936768496512700645414) (lf 1384593)) (node (lf 1062952877965000868) (lf 918829986595848222) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100344827939109294114947084) (lf 981902374027870294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056429) (lf 8559964868217642598414) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 95666571690014) (lf 1153042463503122492) (lf 10134659219)) (node (lf 31339638464533) (lf 1117019159478976542) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832787653) (lf 9298276032309361573990) (lf 14832787653) (lf 14832787653)) (node (lf 1728691) (lf 8191093040436098662420) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868939) (lf 1026919677798285319) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559963) (lf 837768493180338228) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 138003474546780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 8117504223624242528278) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335431) (lf 3162407) (lf 999902482107449404) (lf 1335431)) (node (lf 3825541159) (lf 125353386082400) (lf 3825541159) (lf 3825541159)) (node (lf 127007083520195) (lf 9371972912422530613306) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 720660612170072076) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624270987) (lf 3375461) (lf 7231952435987167510576) (lf 13624270987)) (node (lf 97318524510375) (lf 98963563118622) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027415751) (lf 1144031961552912470) (lf 14027415751) (lf 14027415751)) (node (lf 7584194637) (lf 936836692953399310) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268876947) (lf 125353251864606) (lf 7969930297422576746566) (lf 10268876947)) (node (lf 846776247694688404) (lf 810743597954924590) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232641372183) (lf 1022424877082640398) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 1153035863748902932) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832377997) (lf 981886982408585274) (lf 14832377997) (lf 14832377997)) (node (lf 12685107381) (lf 8043744285419708792884) (lf 12685107381) (lf 12685107381)) (node (lf 68725718605901) (lf 140752723427366) (lf 68725718605901) (lf 68725718605901)) (node (lf 140204310388959) (lf 990879889287249946) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1613957) (lf 3473723) (lf 140750643003460) (lf 1613957)) (node (lf 15637815465) (lf 1117018060839911524) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 9298122895628379537484) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 140748226920460) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 25840603766799) (lf 3482023) (lf 1153029268558086192) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 112156629106718) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074081079438) (lf 1117012562409291866) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523735087) (lf 8117423154432903200782) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429642899) (lf 810743599364210734) (lf 1153043565162250332) (lf 14429642899)) (node (lf 16577454231) (lf 9150503890549486485550) (lf 16577454231) (lf 16577454231)) (node (lf 135804653068487) (lf 124805308399638) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956300009) (lf 792721505414152214) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 52228882915343) (lf 981896877879017548) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216705583) (lf 98963563479092) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 1130522266342981692) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 8560145018799807512602) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204817) (lf 3211591) (lf 140752387833950) (lf 204817)) (node (lf 11879669925) (lf 136348502524016) (lf 11879669925) (lf 11879669925)) (node (lf 1679563) (lf 1026932872743518284) (lf 1679563) (lf 1679563)) (node (lf 9150634525732254580904) (lf 1153029266142167052) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436219409) (lf 3416479) (lf 1153035866164822072) (lf 5436219409)) (node (lf 1482931) (lf 119854284357662) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 139646433362016) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 1153003977911222292) (lf 958547) (lf 958547))) (node (node (lf 12416458905) (lf 1116988374025961518) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 1116988373153349678) (lf 16711622825) (lf 16711622825)) (node (lf 12691792317210438467608) (lf 124806382223408) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1040507) (lf 7010555464011580047382) (lf 1040507) (lf 1040507))) (node (node (lf 12013887651) (lf 1144026464598868044) (lf 12013887651) (lf 12013887651)) (node (lf 175925887434800) (lf 9298276004821570879540) (lf 175925887434800) (lf 175925887434800)) (node (lf 53332690051153) (lf 140752723673156) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244301) (lf 140748495519780) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 855785095008075832) (lf 155659)) (node (lf 10847144907794660253702) (lf 1035947770123173978) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 125907840311491) (lf 981886980865081402) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 140754334498910) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1646761) (lf 3473755) (lf 1153022670817132582) (lf 1646761)) (node (lf 1062952877964951692) (lf 1035923578652311582) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 121510062301381) (lf 1026938369496318038) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056431) (lf 7010456380421731205134) (lf 2056431) (lf 2056431))) (node (node (lf 10403111059) (lf 102258473943047) (lf 1153035866567475262) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 138546787516446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836757) (lf 1144050653250650224) (lf 14832836757) (lf 14832836757)) (node (lf 8121131061) (lf 1153018271562596372) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684894363) (lf 1116991672560844852) (lf 12684894363) (lf 12684894363)) (node (lf 105015911211163) (lf 9150422829054728552500) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 138004279853160) (lf 122610379350171) (lf 122610379350171)) (node (lf 1139548160517701820) (lf 8560280124589605617686) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597579) (lf 3309863) (lf 891817190561988670) (lf 1597579)) (node (lf 7046766629) (lf 9060614240) (lf 7046766629) (lf 7046766629)) (node (lf 15503909063) (lf 9371981919621785370682) (lf 15503909063) (lf 15503909063)) (node (lf 128108608413863) (lf 747685508469276684) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3408231) (lf 7010609521500759752752) (lf 1155085)) (node (lf 131403519221927) (lf 918836583665713182) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730823) (lf 1026940568519573594) (lf 16040730823) (lf 16040730823)) (node (lf 16980484325) (lf 1044923084010487822) (lf 16980484325) (lf 16980484325))) (node (node (lf 12147925139) (lf 8926396446) (lf 8560280150977884684358) (lf 12147925139)) (node (lf 12416606359) (lf 7896044228741662457902) (lf 12416606359) (lf 12416606359)) (node (lf 122610110882003) (lf 140752723230734) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 8560289130689348747284) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832607381) (lf 1035930177802911802) (lf 14832607381) (lf 14832607381)) (node (lf 1548469) (lf 9150548929844295155764) (lf 1548469) (lf 1548469)) (node (lf 14832853197) (lf 1022424879364341808) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106302) (lf 8191093043734633545754) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 319495) (lf 3375425) (lf 140750777221190) (lf 319495)) (node (lf 3959808043) (lf 1135032459483644004) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 8486484170782192386124) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738601) (lf 7231916387398939181068) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9961448974183116652550) (lf 3424627) (lf 1153040263674527792) (lf 9961448974183116652550)) (node (lf 3288719377) (lf 1135019264605519902) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 9372063002007264231514) (lf 1712209) (lf 1712209)) (node (lf 2089199) (lf 1153029266276384782) (lf 2089199) (lf 2089199))) (node (node (lf 3825410071) (lf 918829990421299246) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270038) (lf 963865984212058158) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061571270) (lf 1022431474689376278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 882793497961725974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 52231030431767) (lf 1026932874152804428) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325179) (lf 8486529193584326639668) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701855) (lf 1044959920737026108) (lf 69825498701855) (lf 69825498701855)) (node (lf 3416479) (lf 1153043560733065242) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3391821) (lf 6936768495413189017636) (lf 598041)) (node (lf 11476967565) (lf 138547525812336) (lf 11476967565) (lf 11476967565)) (node (lf 1663171) (lf 1035940071998275660) (lf 1663171) (lf 1663171)) (node (lf 893027) (lf 8560262104693537964044) (lf 893027) (lf 893027))) (node (node (lf 14026940559) (lf 3539325) (lf 1153049060304551992) (lf 14026940559)) (node (lf 1532083) (lf 125351037239326) (lf 1532083) (lf 1532083)) (node (lf 1761491) (lf 1035953266137808996) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 792721505279934484) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 1135002772669693998) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 9150611976940543574062) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14564384969) (lf 124807187529788) (lf 14564384969) (lf 14564384969)) (node (lf 2089211) (lf 1153022669743390742) (lf 2089211) (lf 2089211))) (node (node (lf 10773348921001831055364) (lf 117656804655190) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624713411) (lf 8043699252721969889338) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348696) (lf 1022438074980466758) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211535) (lf 855775199403425830) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3408159) (lf 999900283084193848) (lf 548883)) (node (lf 11745419427) (lf 119855828041818) (lf 11745419427) (lf 11745419427)) (node (lf 8412634141899923931268) (lf 1035930175722487866) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062977070778040516) (lf 720657313635139596) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1812045835) (lf 3342685) (lf 8560226090190170095654) (lf 1812045835)) (node (lf 26941189316623) (lf 1144009971319816222) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 1135024762163822678) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 1153006176531857422) (lf 1859755) (lf 1859755))) (node (node (lf 14161240211) (lf 117656670355486) (lf 1153043563148984382) (lf 14161240211)) (node (lf 101716973740181) (lf 1144052852273938462) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960776290452) (lf 137999447851020) (lf 120960776290452) (lf 120960776290452)) (node (lf 2023543) (lf 7969840197942238478356) (lf 2023543) (lf 2023543))) (node (node (lf 14832328853) (lf 1135006071204577332) (lf 14832328853) (lf 14832328853)) (node (lf 9224218816401005428890) (lf 8043699249423435006004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 1022420480512458788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902398014) (lf 738678310154043418) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 999903581619077182) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 138547525812320) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 9298276008120105762874) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 855771899526365196) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1207006482650996740) (lf 3359083) (lf 7969840213335401267248) (lf 1207006482650996740)) (node (lf 105015105904807) (lf 1026922976333217822) (lf 105015105904807) (lf 105015105904807)) (node (lf 16040730767) (lf 1135026961187078234) (lf 16040730767) (lf 16040730767)) (node (lf 2072813) (lf 6789194530728616263694) (lf 2072813) (lf 2072813))) (node (node (lf 1482901) (lf 138546786844677) (lf 1153040265822011472) (lf 1482901)) (node (lf 12416508055) (lf 8486340039101441851438) (lf 12416508055) (lf 12416508055)) (node (lf 135804653084887) (lf 1022407285298987028) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023639) (lf 6493947550754970746902) (lf 2023639) (lf 2023639))) (node (node (lf 990895282853200020) (lf 102262098051079) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1564735) (lf 8412697181293080428596) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 140754334122032) (lf 14832853197) (lf 14832853197)) (node (lf 141304291885304) (lf 1153018271965249562) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1368199) (lf 3547567) (lf 1044949473497514064) (lf 1368199)) (node (lf 1400995) (lf 126451354222599) (lf 1400995) (lf 1400995)) (node (lf 14564335817) (lf 9371927886321861476428) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659625) (lf 7231952416195958210572) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11745222795) (lf 3424633) (lf 1153049059767681072) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 1035945568885194782) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192777) (lf 1117018059967332448) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 1153035863346249742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155865) (lf 981880385338818606) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 981880382721572910) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 124805308432410) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 990879889018814486) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805772432) (lf 112159246647372) (lf 10805772432) (lf 10805772432)) (node (lf 4228358201) (lf 9371972909123995729972) (lf 4228358201) (lf 4228358201)) (node (lf 69825364418591) (lf 1130525565012131902) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178761) (lf 828752502127525924) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3244369) (lf 8191201135623248773156) (lf 1253511)) (node (lf 15906250917) (lf 1135043454599921784) (lf 15906250917) (lf 15906250917)) (node (lf 14698504331) (lf 1135019264605814860) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 720657313769357326) (lf 909387) (lf 909387))) (node (node (lf 11879587985) (lf 3441023) (lf 1153025970828460092) (lf 11879587985)) (node (lf 12550824083) (lf 138546787385374) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 1135032458745348196) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 882793497827508244) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 918833288956182580) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 1116988373153480750) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043033) (lf 124807724400708) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727329366109) (lf 1153024868766679062) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12148056227) (lf 117656670568534) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 9150503897146556252218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 1130525566220091472) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 828759099197292592) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 882808891795603516) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1144034161046044762) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 1144016568389992506) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 8559955859918876213260) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3408225) (lf 1153042462026727462) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 981883680853491742) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 1035945569556414550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 828750301896310798) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1243006692703223812) (lf 6442696709) (lf 1153035866970128452) (lf 1243006692703223812)) (node (lf 101716973625493) (lf 8043591159733843034158) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1022438071088152588) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 8560145015501272629268) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805747853) (lf 918836587625283642) (lf 10805747853) (lf 10805747853)) (node (lf 8389107771) (lf 918833287546896436) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 140752723410980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358953151) (lf 855771900465889306) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 565253) (lf 3309881) (lf 936856485370658884) (lf 565253)) (node (lf 11879653541) (lf 1035953267681312868) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 8412679180088710447180) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 972865489838211084) (lf 1908841) (lf 1908841))) (node (node (lf 1187981) (lf 3375473) (lf 1153024870511509552) (lf 1187981)) (node (lf 7010555477762724118670) (lf 1135009369000722462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966907023) (lf 9298185953719744233562) (lf 14966907023) (lf 14966907023)) (node (lf 8523751535) (lf 1153018271159943182) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256524826167014998022) (lf 139646432690181) (lf 1153049061915164752) (lf 10256524826167014998022)) (node (lf 12819259543) (lf 9371783754641110941742) (lf 12819259543) (lf 12819259543)) (node (lf 135804250415255) (lf 1022425976996937748) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164280) (lf 8559982887014198624278) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 17044242358287) (lf 1135009369739460666) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 9298140896832749518900) (lf 4228243487) (lf 4228243487)) (node (lf 2072797) (lf 140754334187576) (lf 2072797) (lf 2072797)) (node (lf 17249059064) (lf 1153024869035114522) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 335879) (lf 3260741) (lf 999920074293493852) (lf 335879)) (node (lf 12550791339) (lf 1135033558995271782) (lf 12550791339) (lf 12550791339)) (node (lf 5167996995) (lf 1117004865827766348) (lf 5167996995) (lf 5167996995)) (node (lf 136904835899561) (lf 7010609501709550452748) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473615) (lf 3187075) (lf 1153025970560024632) (lf 3288473615)) (node (lf 1466419) (lf 1144031961552699422) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 1117019159478976608) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488242360368) (lf 1153043559927758862) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563877015) (lf 1026916381612605486) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 9298140893534214635566) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769431) (lf 1022425977399590938) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315055288) (lf 7305658333195195957270) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11476967587) (lf 1135019265344110668) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969646010416) (lf 9371981916323250487348) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 17114587355) (lf 1022435875822960708) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 936838893184614436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253509) (lf 3424599) (lf 1153035864822644772) (lf 1253509)) (node (lf 12684927117) (lf 1144052852743716988) (lf 12684927117) (lf 12684927117)) (node (lf 44535388872717) (lf 9372081008709192351820) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 6493929531958414721038) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 139647037456389) (lf 8117504244514963456060) (lf 1204243)) (node (lf 33538661834773) (lf 1117018059967332382) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698569875) (lf 9372081021903331885156) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 990879888884596756) (lf 2056403) (lf 2056403))) (node (node (lf 14698111123) (lf 981883683873701940) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 9372062977818008420398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 138002669240400) (lf 1794139) (lf 1794139)) (node (lf 14020088513050138345532) (lf 8560145016600784257046) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15369412773) (lf 1135024762902249558) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 963872581281824826) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 140752723771472) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 891809493980594224) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3277079) (lf 1044931881311469616) (lf 90119)) (node (lf 10846892702916925472774) (lf 1026940570734198874) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953940561512800755716) (lf 9371909862027747311674) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 107598678076773038304280612) (lf 140752723869788) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646737) (lf 3342681) (lf 8560081975002093977638) (lf 1646737)) (node (lf 1062946280492531852) (lf 963865983540641822) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100344827939107644646129676) (lf 9150566962934502342742) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941707) (lf 1153003977508569102) (lf 1941707) (lf 1941707))) (node (node (lf 10403094675) (lf 98964972404766) (lf 1153043563014766652) (lf 10403094675)) (node (lf 33538661720085) (lf 1135033558256893982) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832787605) (lf 9372063008604333998182) (lf 14832787605) (lf 14832787605)) (node (lf 1126035161941164210) (lf 6789194534027151147028) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 981886983751221386) (lf 1035926879402246196) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648923) (lf 8412553066105004310580) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 124809469231198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910172) (lf 8560226081394077073430) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1597575) (lf 3211559) (lf 1044938478381236284) (lf 1597575)) (node (lf 7046766631) (lf 126452763508832) (lf 7046766631) (lf 7046766631)) (node (lf 14430036163) (lf 1035930176393625658) (lf 14430036163) (lf 14430036163)) (node (lf 131407277777063) (lf 8191048000041778364428) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476885643) (lf 3391845) (lf 7674674293757002055728) (lf 11476885643)) (node (lf 97318524510351) (lf 1116991671687872542) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966989003) (lf 9298276023513268551766) (lf 14966989003) (lf 14966989003)) (node (lf 8389501029) (lf 972865489972428814) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268876947) (lf 125353386082334) (lf 8117504250012521594950) (lf 10268876947)) (node (lf 846777897163456660) (lf 9150395804158429397038) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103367511432038939215151174) (lf 1022425976594284558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 8560262109091584475156) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832607393) (lf 102263507648570) (lf 14832607393) (lf 14832607393)) (node (lf 1548475) (lf 963869282746941492) (lf 1548475) (lf 1548475)) (node (lf 68725987057741) (lf 140754334040102) (lf 68725987057741) (lf 68725987057741)) (node (lf 140204310257855) (lf 999887088542007322) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1105927) (lf 3506491) (lf 936857584882286662) (lf 1105927)) (node (lf 15637881001) (lf 1117018059967332359) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 9371909871923351961676) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 7231862344203410636812) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 25840603750411) (lf 3506545) (lf 1153030368069730352) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 1035940071326973982) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 1135026961187209306) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718439) (lf 8191210130727875624974) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 810743599498428462) (lf 1153049062720471132) (lf 963853893275631750)) (node (lf 16577257623) (lf 9298077843139431333934) (lf 16577257623) (lf 16577257623)) (node (lf 122609976533143) (lf 137999447932950) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956299993) (lf 828750302433181718) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 52231030431771) (lf 981896878013235276) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216705567) (lf 1116991671688233012) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034719) (lf 1022438074309378108) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260675) (lf 1153025968546758682) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335889) (lf 3260743) (lf 140753058922600) (lf 335889)) (node (lf 12685025451) (lf 138546787516421) (lf 12685025451) (lf 12685025451)) (node (lf 13758980291) (lf 9150611993433217990732) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129196200) (lf 7969930265536739541004) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9731956877) (lf 3441021) (lf 8191345261806441168952) (lf 9731956877)) (node (lf 12550840499) (lf 1117012562409111582) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1135043453861691488) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 8191048004439824875540) (lf 958515) (lf 958515))) (node (node (lf 14563942553) (lf 1116988373152940039) (lf 14563942553) (lf 14563942553)) (node (lf 16711622809) (lf 1135002771931267118) (lf 16711622809) (lf 16711622809)) (node (lf 12691900407449987498008) (lf 138000521756720) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1007707) (lf 7674638250666331865110) (lf 1007707) (lf 1007707))) (node (node (lf 8338730055520019054755) (lf 981902375437156438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 9372062981116543303732) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 140754334285892) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260685) (lf 792724804620124198) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286731) (lf 3195163) (lf 882806692772347960) (lf 286731)) (node (lf 11745435815) (lf 119854284357637) (lf 11745435815) (lf 11745435815)) (node (lf 15369543875) (lf 9150566947541339553850) (lf 15369543875) (lf 15369543875)) (node (lf 130307766132901) (lf 140753059471464) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7379454317793767374980) (lf 3490139) (lf 1153024869840420902) (lf 7379454317793767374980)) (node (lf 1433647) (lf 95665028186142) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 1035945568885276758) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958091) (lf 7674539167076483022862) (lf 1958091) (lf 1958091))) (node (node (lf 12013723795) (lf 102263641554974) (lf 1153040264614051902) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 139646433361950) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564237461) (lf 1144052852273938544) (lf 14564237461) (lf 14564237461)) (node (lf 8389566565) (lf 6936804515414115024916) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832378011) (lf 1116991671687872519) (lf 14832378011) (lf 14832378011)) (node (lf 9224227824150620029098) (lf 9297996781644673400884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 17181728928) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 1153042460952985622) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3326247) (lf 936853186835775550) (lf 1335443)) (node (lf 3825606697) (lf 136348368306272) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 1116994970223247418) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 792721504743063564) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206973497100812292) (lf 3424615) (lf 7231970450385677025328) (lf 1206973497100812292)) (node (lf 105015240155279) (lf 963872580610506782) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027382927) (lf 1035947767908532314) (lf 14027382927) (lf 14027382927)) (node (lf 15906676941) (lf 140748226936846) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147957909) (lf 7516438535) (lf 1153042464174211142) (lf 12147957909)) (node (lf 12819308711) (lf 8043618181331607306286) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748167) (lf 140754333843470) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089207) (lf 1153043560330412052) (lf 2089207) (lf 2089207))) (node (node (lf 14832607373) (lf 1035930177937129530) (lf 14832607373) (lf 14832607373)) (node (lf 16980091061) (lf 9298122882434240004148) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 1022431476434206768) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099197104318) (lf 6936768489915630878746) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 581639) (lf 3408193) (lf 972891879459455056) (lf 581639)) (node (lf 3959775267) (lf 1144039658604183652) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 981896876469731404) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 7674638245168773726220) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961448981879765196806) (lf 3252619) (lf 8191345257408394657840) (lf 9961448981879765196806)) (node (lf 7583703087) (lf 1144026463994478622) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418185) (lf 9372081016405773746266) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 1153030365788028942) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 918829990555516974) (lf 5972893719) (lf 5972893719)) (node (lf 1107986675349635222) (lf 963865985285799982) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8191327264458147414166) (lf 1022435872735952918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 891800697216483350) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 52231030431759) (lf 1035940073407561804) (lf 52231030431759) (lf 52231030431759)) (node (lf 140200551866543) (lf 1026919678603984948) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 140752723607612) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 1153049058291286042) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 3457357) (lf 8560081973902582349860) (lf 598057)) (node (lf 12684976269) (lf 139646903238768) (lf 12684976269) (lf 12684976269)) (node (lf 1794251) (lf 9150621000632472748108) (lf 1794251) (lf 1794251)) (node (lf 893003) (lf 1153042460281896972) (lf 893003) (lf 893003))) (node (node (lf 10805715085) (lf 3359103) (lf 7231979464182001549372) (lf 10805715085)) (node (lf 1466531) (lf 126450683084830) (lf 1466531) (lf 1466531)) (node (lf 1794259) (lf 9298194966416557129828) (lf 1794259) (lf 1794259)) (node (lf 679987) (lf 828750302298963988) (lf 679987) (lf 679987))) (node (node (lf 32437673615379) (lf 1144009971790233646) (lf 32437673615379) (lf 32437673615379)) (node (lf 1531963) (lf 1035923579323858990) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 138001327063100) (lf 16711885015) (lf 16711885015)) (node (lf 2056411) (lf 7010609507207108591638) (lf 2056411) (lf 2056411))) (node (node (lf 88255274414891845003001860) (lf 1026938371710943318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 918836585008037946) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457348688) (lf 1022439174492110918) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 936839992696242214) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3490079) (lf 1044936279357980728) (lf 548899)) (node (lf 127005338427555) (lf 1117012563415990362) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 102262098362426) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040484) (lf 6051198665889813790732) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1812062219) (lf 3277151) (lf 1153035864956862502) (lf 1812062219)) (node (lf 34637904994319) (lf 837768490630152222) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 1144031961552781398) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 738678309348737038) (lf 2056395) (lf 2056395))) (node (node (lf 7748434236364146507923) (lf 117656804573214) (lf 1153049060707205182) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 6862999539014284247086) (lf 103915996995749) (lf 103915996995749)) (node (lf 118761350267028) (lf 1022424876948422668) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523817079) (lf 8191201126827155750932) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684845197) (lf 1144013270325116980) (lf 12684845197) (lf 12684845197)) (node (lf 9224227823600260169882) (lf 918833286473154612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 1022424878559035428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544365527102) (lf 792721505682587674) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 106501) (lf 3424565) (lf 1044939577892864062) (lf 106501)) (node (lf 11879653543) (lf 139646903238752) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 9372080998813587701818) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 882793497290637324) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155211) (lf 3391851) (lf 8117414165925346115632) (lf 1155211)) (node (lf 96218744414351) (lf 1035930175722176542) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966939847) (lf 1144034160576036954) (lf 14966939847) (lf 14966939847)) (node (lf 1941709) (lf 6936768483318561112078) (lf 1941709) (lf 1941709))) (node (node (lf 1237015) (lf 138547391594526) (lf 8560280156475442823248) (lf 1237015)) (node (lf 16577405095) (lf 837765195719196718) (lf 16577405095) (lf 16577405095)) (node (lf 122610110881943) (lf 1022418280415428628) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 7010456384819777716246) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853200012) (lf 102263641997370) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228341807) (lf 8486484157588052852788) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 1022420481854636088) (lf 16980353243) (lf 16980353243)) (node (lf 141304291885304) (lf 8191183115727181119514) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1630343) (lf 3178821) (lf 140751448309840) (lf 1630343)) (node (lf 1532075) (lf 126452897808486) (lf 1532075) (lf 1532075)) (node (lf 15638077641) (lf 1026932871938179148) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 7674674273965792755724) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 783705509597364358) (lf 3449251) (lf 8117414170323392626744) (lf 783705509597364358)) (node (lf 11879702697) (lf 117655261069342) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192721) (lf 1135032458745249888) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 1153040261392826382) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893333) (lf 95666437881902) (lf 10268893333) (lf 10268893333)) (node (lf 3825639465) (lf 8486484154289517969454) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 137999447965722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 999887088273571862) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1335331) (lf 1117004866700378188) (lf 1335331) (lf 1335331)) (node (lf 4228358193) (lf 1035926877858742324) (lf 4228358193) (lf 4228358193)) (node (lf 12913153249393756520478) (lf 140754334236734) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3211529) (lf 846766900637040676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3260753) (lf 1153024869706203172) (lf 1384583)) (node (lf 12685025421) (lf 1144050653720461432) (lf 12685025421) (lf 12685025421)) (node (lf 1679437) (lf 1144026463994773580) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 7674512145478718750734) (lf 909355) (lf 909355))) (node (node (lf 14027071633) (lf 3473791) (lf 8117450201319434911804) (lf 14027071633)) (node (lf 1482805) (lf 139646433230878) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 1144039658134306916) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 891800697082265620) (lf 2023635) (lf 2023635))) (node (node (lf 10404224882845061103626) (lf 918833289090400308) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 32439015923739) (lf 1135002771931398190) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 138001863934020) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347548) (lf 7674701301061115166742) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15369281699) (lf 117656804786262) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 9298077849736501100602) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1044959922079203408) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 846773497706807344) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 936852087324147772) (lf 1597573)) (node (lf 1384489) (lf 1144034160575987719) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 8486529196882861523002) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273252903) (lf 720658413146783756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3473761) (lf 1153043561538371622) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 98962489376798) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 9298194958719975735382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 846764700405825550) (lf 1941613) (lf 1941613))) (node (node (lf 10182836929063844724740) (lf 8926265374) (lf 1153042464039993412) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 810743596881182766) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232775721031) (lf 140754333827084) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 1153025968144105492) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684894357) (lf 963872583764852794) (lf 12684894357) (lf 12684894357)) (node (lf 68723570860085) (lf 9150503893848021368884) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 140754334023716) (lf 1810525) (lf 1810525)) (node (lf 141304358887647) (lf 882793498230161434) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155205) (lf 3359035) (lf 990899680899203140) (lf 1155205)) (node (lf 12416524453) (lf 125353251962980) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 8486466156383682871372) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243941) (lf 990879888347725836) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13758505101) (lf 3408241) (lf 1153025970023153712) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 1144016568389681182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845455) (lf 9371972930014716657754) (lf 16040845455) (lf 16040845455)) (node (lf 7584210991) (lf 1153022669206519822) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517438318590189256710) (lf 139646903238686) (lf 1153042465382170712) (lf 84023517438318590189256710)) (node (lf 12013854871) (lf 7896125293534955274286) (lf 12013854871) (lf 12013854871)) (node (lf 122609976631495) (lf 1022431474555158548) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466033208) (lf 1153006177068728342) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636696870935) (lf 1144016568860000314) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 9371927873127721943092) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1022421581634715708) (lf 16980353229) (lf 16980353229)) (node (lf 17249042680) (lf 7674701303260138422298) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 598023) (lf 3293509) (lf 1044956070567280732) (lf 598023)) (node (lf 11745452171) (lf 1144040758115811430) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 1135019264605683788) (lf 6107537483) (lf 6107537483)) (node (lf 1117020816129425608) (lf 8117414146134136815628) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435957263) (lf 3219847) (lf 7674728341350577111096) (lf 5435957263)) (node (lf 3959857203) (lf 119853210615838) (lf 3959857203) (lf 3959857203)) (node (lf 14027432137) (lf 1135033558256894048) (lf 14027432137) (lf 14027432137)) (node (lf 13577312604388730732592) (lf 1153049057485979662) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780629) (lf 1035923580867362862) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 9371927869829187059758) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348761) (lf 140754333941786) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531562716496056) (lf 1153012774138593302) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013838499) (lf 1144026463994478597) (lf 12013838499) (lf 12013838499)) (node (lf 175926021685304) (lf 1116991671688364084) (lf 175926021685304) (lf 175926021685304)) (node (lf 17114587351) (lf 1022438074846249028) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 990882088713158692) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384581) (lf 3178841) (lf 8560280132286187012132) (lf 1384581)) (node (lf 15906349221) (lf 1144052852877934716) (lf 15906349221) (lf 15906349221)) (node (lf 51132727140365) (lf 981902372954128470) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133264657432618) (lf 7010438366023221690382) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1543675923) (lf 95660598870021) (lf 1153035866433257532) (lf 1543675923)) (node (lf 29140480991253) (lf 1135032458745249822) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832836819) (lf 1117019159479058534) (lf 14832836819) (lf 14832836819)) (node (lf 2056371) (lf 999887088139354132) (lf 2056371) (lf 2056371))) (node (node (lf 12550627467) (lf 98964972765236) (lf 12550627467) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 9372080992216517935150) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189211) (lf 124809066578008) (lf 52233044189211) (lf 52233044189211)) (node (lf 114852565098911132447113276) (lf 1153025968278323222) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526037914533249156) (lf 1144031962022789206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953832472922519257092) (lf 8486466146488078221370) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 140754334384208) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 936845490254381104) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p41469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22bc47a52318dd21e42917c5fb0bfa00d2437c8c510dd48b626684c6a457238c47288bea453456445e522789da154a912c6b723ad488e35a8be4a443117c3b2921f91e61f3444588ef0fa623842d287770dca160a90ec6bd24371d943c9521983062e7c2d28bbaa42f17dc35891d6a42b03041435213a3fa23ba109c71d04262f62457c8d7115d4846126829c916f22dc33f520f82e63e9a906c28b241703c416d52058d221a0490251fb8f3247ec14e520981820a2a903c6cd17cd481616482848f231d943c8520382d20db2900c24d059e0a728ffc88923fb23c44704831918a20c28fdc831118a23da8fcc071107647de45d87da8c4f0bc4383811106990ab602a8627055a08728fac043046a076c0ff410982160424383406180ce018404a80aea3e70b9c1c751f18e6a051a8f7c2e50699452e399914a8a5b14b429a8706a3db47b47fa8233200d47b61178231202d47ae8f590590886413a8f5c445088241528f4c04102c2023a8f3c5f90c5e1a728f2c05504a6095410e51e38bee17ec20a51e1a05a10e481b51dfa3ae1a743b78186a3bb08dc11a8284a3b34764821843b20a940ee81d8435086640f281dd047087640ea8edd1db209610cc82151db887210fc81d51d9888610fc81e51d78ee2095c34e51d582d211648e651d38d92119434e4001802200041ff51d1844608c47f851cf846208b47e951cd80aa08e404751cb8322065c77851c98b261a722a2c2530d6e11a434e453f8a8a14fc38351c780ae113404751c5a0ce1b5482b4fe19fc21e8c7f251c39e061e8c77f51c1a00a1e8c80451bf8bf21db43958706a37b115c3a98666903b237c40e51bb82ca07528dcc0f101e63ffa724c0ef01ea3922431c8dd10c546de3b191b50b0e0dec44486e70fa623843bf51b58ec620fc42387d30f9e238444785850b0e1b94337877ea3671bbc2c451b188ae023a336c66d0efe23843e9883f11960de433d86f08cdb19b433886f106f2233446b8842a35f1b4426551ad91e220fa8d5d1770bd546a6478889aa29b1f3447950efa29a167272ed0ef1cba11f487851a78eca0f14362824d0f2e461c1be438987122c0a8d2c2e7064945f63b5917ca3471ad43b583b322f946862fb8614a33b201446787eea3171cd438351518ede11a42cd4c6d826a06d23c0c76b0d661e321c4d18b1a0617341c48d0118da223c3e788470f0131b6681918b071234043b585bd0f1a340c8c5915119820e24680876b0b9a1d9434486b318da117c2d0858702da05cc8b28c26a2a30e24680876b0b6e2102676c8fb10a70f843e8c7d110a51e063b58d030eca23e467685b70f1a1e2c34086830d0e45443c08b6e99db23e46818ced198145e6228875899db1dac3b283c122a21e543cb8b6f0dd619dc8cc8c2705da33b48bc519982e60e028bbd159113533b63b2917690831ad43c643898b9a1d941c48c27078e46643e988e1233a23cc3e6884119da1b9c3888bd7073a460c8cf816d0b3e169c09a81b9018231b28cfc77d0ce20de2676cced073a1dea676c5a319820e74676519d8eca1e543cb86e10e3e19ac64e87770b3e168c660919b8ede13d42ec846f0b2946661e38765107e23bc3ca87970dd61c7c33b8c9d070205b40b98cc122f71dbc27a85d908de16721c4c5cd0eca45ec8c8838911c21f4c47791778f2e1b141e58b6e871346443b2838922ed465e0fe91938bee104c30d51778eca46548bb816d23261b84372879511e6060c3e68cc1111616128cac77104ae0e528c9c76502da45dc3bb866b0cde1e5c47981830f9a3304445858687130b9c1c5838917ae1c448c983a10ef5464e3b8859f0b46169c6608c6d08d245528c8c257231f1dc48c6c2ed071d45de2d19176a2f71dc48bd518b9a060f041cc8d030b9a462c3b5876f0ee234046608c2702e6460a8c5cd030eca462c613918d0fa623841d58d01231e167c2d185a7198231b4234818322a5463e1cc877b0e220e8c5eb518d91de2224681918b184e17343b287950f2e0bb437486750d8a2dbc12e83cb072e05b42c59176a3170e642e68765076634048c181731982462c47087d3107e23bc3ca87970dd619dc1bc518b87321d946768711075a2f5a676c77b0ef2167c2d3869f0d4e31b467680c1082611a425051898eca46228c1c76523061f4c470916f10821f3447991898f2a1e5c370866b0ef145be1bd86e722dd461e479918591ca21028c1c765107e23bc1bd86eb0f29460616f8378a2ff16f43c3517d8b7a1e328bdc3b507922dbc176917984ba0e3a8bbc183198145d63de87898d6a1e228b9c35b07bd45c63b587bd0f1545be1be86710ef145b63b2888911161f4c3e688e111e61ddc3358790a2d705cc12685850dde0e028b4c77102da459e12b83a722cb0bb41ca48b791ca22da8b1c7090d561de28b0c55d0e36457e386835b0e7d45763b3817306f9456e426915991e223ba8abc5b90f19454636283bf0f2d1e0e1e5838e8f031dac8a88c2704ba1a743c08783030645562cd8705072945463b283bb22aa1f348a8515587761d9466d876b11e616dc8aa87950e3e327427a85d90b2945562e085c90b2a13d464e51518b6e210452b8a530d6a45428a9c4ef0b3545463b5878d0d3a0e64125825b04be0df40b6914f8b36453627d84fd0069452e2fc86cb043618ea330c72f0f61197e32f808d0cc1) (q (ReplayFast.packedGroup 6 0x1fde46f87f6a59b169463052cb887a15aa964c071015e4b1e3f187d6a58b16942d189caa58703fc09f52c199d632d42e78c94a57f014c02a8352a57b1c4c466c8d7119a1bc2441c8cf11054aee46e87eaa5731c7436085530aa2170420b879924661882439c8730fc7237c3f152b782ce4ad607a808ea56703dc04752b187420e745c352af8af21d72503ca09140e023a956ca23144a023a955c81d0fad4aa637e85148fb71f6c08e88bb0ff54a7694e87d8a547220c94ec8cf10e9207e467881ea51b293c528808ea51303b4047526d82d2023a933c37d1092162a92dc353069604340ad8146a48f08a40f5522385ea0bcc91c52078eda1b3c92348499092215444851a98eda1cac36387aca2ff46a444451538ede16bc3c34bd1849e07aa477c76b22fd15563b385c52551084e1098554917303d40ea421384260e9c5c6455584262e342aa8be7240e1a243428681079a21f694487ac8f2f235c43e42138426488a3c9d11d0c0641f233fc0f9011d0dde42a88488427084c2e086b7173e1da41bb8be722a6496c47088f1111217745dd845f154e05cc2c3437797be1af410985c10d6e2e7c3b483bb0f2e23bc47888e122a6496a109c6b7173e1da49468be72556496c47088f111de0ddc1098bbb0cfe1bac1ce83bb253919fe5ef86bd2545084e5ef86bd24ce173c5d6821324da1e4a1bbcbdf251a2f9c35b8b9f2556496c47088f1111223a446288b90d7a1ac45e885f30ed21a7c27284ef1776117c33f85890b060ddc1ba85cf255a084c5d652ab8b4a4aac2778bba84271c745ec87150d061a0421692af042618ea957c6b10d0e1a0c340842d098218cc22b8668a55b2f7c9468be70d7a1da43c986b117a21c3c2f986b7173e1da447788f511e2235c47088cd24b61bc427292aa91632314458528da40e1a14340928ca5571a1c342859f0b4a16545dd52a987761e5a933c555171a1d943c8879725420f1493352a791de20fc952c7650f261bac1bc52a38eca0eec3c9529d8ed21a1c34285950b3a167c0b6925b06f649be8d688e0a4bf1b6416482bea3671da41dc8173231a0dec33e91b2a4b71da434f87770e1e1ac45e8525989ce170c2c152198ed205cc2e38586a40f1ad43df518d877245723e9c8890fa6226c2f7484191ca22723e6c8e30f9a1e0e44e85ee8aab155444587cd11e622243e988e1231a2f944208b2704ba481c3b8926d23120e6417687828aab46345f28765240e4a745cf855524de19d48a992191776160c374926d0f2948662aa918d17ca496c90385d9154e2eb41e09280a2a7169c5e34555a53a2e7c2aa925f0d3e1a1c340918d17ca1d94903877111de487c3e98bbb11c249642cf91528aab46345f2920702da48642aa52a18e3a1b043c8529f84360b0290cd18d17ca486494ec6b724bd498634987010b35497e1d3925e8aab1554918c8a12461497e92f816d231a2f944208b2704ba1d949038771132226340bd818302fe2eec91792610b0e168c5e3529b881600d2930c45b0da21a728c6c3ab10822c9c12e877124c2463294cc63f0db149864209260a4bf2104593825d0ee20f2c1c9516584860db2420c3a722ca15543b8925f10822f9292fd25f22ca05b41df86c5240e1d944508796a4bf497c94c8be50b4a1adc5cf52998d6a497e2cf877124be1e345f2525fa2ca497c5e35297818206da94ac46509314a4e229808ea2cb1dc48b2529188d213bc2d6859aa29f1dc48a7839522aa0bcc17a923ca2eb0eac3b89174a2af0eac3b886b322ad203646e880ca3ef47dc038514f8ee21a6c1308263229d49be3b2926ea51f0904333483d913220f2294c4e70a514a3639787aaa51718b433252738d7a49ca944c6f9071d4a1e35e8790a50b22e433f52838e5a1eaa940c7630e3e1e5291dc7710e0a0bcc17a923b0b3949fe3e688e2a2cf1dc48b3521f8ece117c355921ea4fb1f4c4708778a4f7104c24c52738ece22849399230a4f31c1428a52758d6e49d293bc257074e49d60608288a4e722243c887d30dc223843bb527191e22222918c7670b0e161433a9230a4df481c3cb926d87822a9a935c7650f2d06163b88263030a0e52934c4d10bdd499e38f8bd9164e2eb4931c42d2295496e92d83ab0ee221062de8840a4c30f2c593525b978e1dc45f2926124be496a930c7bf240e49849319144a4cb22845dd5263831e4192930c7bf240e1dc48a29065034e459612b9164a4bb238c472884ea4b7167c2d1925b0b322eea450c76311de23cc3e987cd11c2222c92e47cf8f9e228292fc5a30aa949762c385850cde1b943bb525b8b46169c5dd8469173d495627884f30069481e903925508de2eea92ad25d24aa2eb2903d25d175a481c5dd92558ba22a9a903c5c10ee2497c903925517ce17043b886f724b5481e92a9206a4bf060c2ce525da4aa2f9c39685c10ee21b3492dc3cd0f6149663bb870f242e2f422aac1831775153e2aa86f70a9d495e238846d0069495655385cd178d494e3b2877724a3484c926524f885a1cc431d84cb09820aec07680d6a49b1d9438e86c10f25492e2fc86c9085a1cc431d524988ca4892923c3cf0f5949161e887aca48708ec11a8616a48317e42fe821c916b1f4c45a867e911f1f3c447523f91ca222a91ec475247711cc01a523988d6119c01a514da29a222a91bc199051148d631f8622a467) (ReplayFast.packedGroup 6 0x49ee357927aa68f1c8c3d553458b42117c46153438b5a13bc2ca53418b424c3a99fc2df07014cf62d3933b8d561dda96cc6af25b14ce68ff877aa66f1c2499ac6ab0b4a4c74994d1ff0eed490e3669242a64314cc2bd531f8d6616fc3c3531d89ce1694987c45f0b054b9e1228662a5b7117c2c352d988264682929c6ab0b4e494a969c55d0e754b0e1268380a573091433352b58e464a9e36687aaa4cf1e5c293512b818a499a261c68f0985426684c861f22554a161f5842ea50704e409d9267814a1f2a92dc7652571493e364924ea4b300dc97352478ec64b62922c76924cd47ee3b291faa2d70f0c8b5466d8ec619b28cfc763233d028e02880a2a44317dc98e5209a57e496a877c76f21dd45be3b1916e8c2b17dc30a487d8eda21f28e5c6a3244145563b89154a3331da48cc47c18eca1f028c0c5f526512f463b2931e82871c9c0a148f18ede4c3a472c76d2489237e3b4918091bb012c96148d78bea4b6a46ac05525a5233e12192b491971d9495348c580762f42461c76724b122ee01d924691671adc90448a7887a0002451c18b23950df63b4837c8c0b17cc30246218bea18820f8c03b03e107b601d81ec83df00ec0f741eb807607aa202c03d0809100601e840087ff00f41ff4403807a100a059c037016502be01b80ae816300dc05840b5806e02d20a0c04b028104fe025813e827b012c09e411f8072047a064c0490191033602480cc8197012406540cf8092033a104c04d0411082e026820a840f013410341238072048a203c03d080d07ce01d81f2841b013410641218072048208ec0390239107e027841e8843013c210441d809e1072211c04f08451e563b287948c4717d4311486d91ca21b243bc8e5114d1bc647886f08f8f22ec3e3485d91762172415c8bb1055208645d88208fcf22ec3f347f191761fc2433c8bb10ed216e45d88668f8b233c3e24855919e216a414c8cf1051201646788048ff3233c3fc481990aa206240bc8a3102d22a6462928491332314461489591ae235241bc8d7106d221e46b88a89097212c44a48619096218243cc84b110d21ae425887890b3212c4354835913222ca416c8991069209644c882c9047226441147c391be1f0a407c8df10b11f7e46f880e814b237405247dd91ba2092378c8cb0de101c63ef80708faf1f7403847d58fae01c23e5c7d500e100663e580188f8f1f1c00c47c98f9200623e2c7c500311f0e3e18018a46b1aec2fa92349117174c1e3817306f61bbc3b2837d0cfa1bac33b879911e62394445858a86f31da41bc43818ed20e021bdc76906f50dfe3b4837e8eef1d8c3bb477f8ec61dfa3bec7630ef9458e3b191628f331d943cc45878ece161a2c5c7670b15160e3b385828b0b1d9c2c245898ece1622303c5f30c0d18262f986088c1717cc30552778d6e49da921c76d250547c602991f0855b08dc15647898ed61e228f9c5f7248546f63b891f2a37303bc8dc47b1848e46f210ec055043910be02b842e8f5b1db43d647af8eda1eba3d5c76d0f551e063b687b08cc31db433045998ede16622cbc76f0b2d0e5e3b883968b3b1dbc2ce45958ede16522cdc76f0b3516ce2d987808f171dac3c541e78bfa079a1fac5fb07e918ee2fc863a828f014c0a340d780a2035a30bc5f70c2d18662fb86188c7317e431c46378bf218da31ac5f90c6918ce2fc863283ff010c0ff4415808a10521c7c771071d0e463b8839087271dc41c943958ee20e5230dc5f70c351e363b5878c8f0f1dac3c352918ec64c82930c76f252100960218024a4831dbc93051e380aa4902850c04523c51f061e485d5263d02963e080188147035c05180a50d39046e038811b0fee1f5a84bd0a10daa425a999cb7b059e342a998c42f0bf60fc4383532f8e0e045c995532d89ee13e401a532b8d2a1a4c055922ea6531b0431153278dea1d62992c05100aa0b02991d3230b9a17145745323996a174c57a53218ece1d94667531f8d861c743cc531d8bfa1a540ff8286993f1c7438f8c9ea61b3b2c14a9090a2f30d9c986414386ce050c1a74615a2f21852988c14326214c6e393856f0eb92dce36286c116e54c660c58288a62f13b428b531582ba056c3ae531388ca131a988c5750a9d4c3e2778706a61b0d94047402580ee00940ff530b9f4a3d540de8ea8a61315dc3ac483f8ec620fa983d2a1260b456445248e3849a0f1498248419082238a982c6c523fb1d8c8fe53038e1e1a9c3bcc7630ef14c063919206a5ff0f0492852fd80fa01ec0ea52fb807e010c14552f9808200fc1cc81b0a2b7456c1ef477b8ec61dea8c0c24d23014bde133869ca54f139c2e78584a3fb1de48fe92a6a5eb173c3c8527d8bba061a41fd27d107d4bce47687d107b949463b192510ef14bc634d84a0a5df20c442252ed88824b1a975c04100860b941b18322a5d3180c70752c7a58e01c2973c071258e02d2972d1ad10994b8e02080450a2e14642ac859f0bd54b8627785b10a31222644488f1113617aa96fc56f0a9922ae46288aa8fd7012446e87eb01954b763b68771055e0f4a96dc6c10c411f6646787d900e14a7694e8070a55701c495581eaa5b31c3c35385f306460c840f483990c0e1de496bc8a911ae239a96ac15b011d4b4e154821ca5a34adc95a875c90ff21fc400c8dd10014ad60b292b48fb71f6c03852cf9102))) (q (ReplayFast.packedGroup 6 0x500e17694588c9b16f432653eb8d92086431d464d8c9a500c3dd464d8c9a4fac2de8cc6a7d71934a0193eb0f9e205c66483c10b3e32c42f0851d0bda0e9c176919502da063c0ca81d120523c0c0a780ff07420504a39c11f28e31fdc401546f8d921a72a36c1bd1d4151ae41b830ca8d30c14718546785da0d32a1ac35507bd500ea1a9402a8cb08b48fb53eb8b3e4fac2d88cc8a8c71c243bd544985da0f34a24944aa8c302bca2fc7e70ff5517616f839b06f5516e04182daa8b30f2c12e8396a8a747dca29545790fe15a2a2ac7170f294f761e793dca8a722142b4464d8b7a1932a13c729284d514617683cb281d513e38f8794a86f086c1a953ff82e6513a9f5c3c122dd4636355877c903304340a3464d8b3e193440c8ce3231a30c40b983b92432161433e86750dd21bbc273838119460ddc2ef88fb0f32343a8c6c8190c9a167c17685bb18ea117ca288586903319342be8819231a50dc2f0518d903219342cf85bb27fe4fac27381730bbe300240cc64d05da20648c6945182da4652a14c6e9246319d42c1518d8b3e161c22f92310b7631da40cc2ed0ee2193439783cd257e20640b683970d2a0984131859f0b761c1c27292550b06117c4e948198c9a167c2dd93ea8c9b15f42cf8891111e20641bb87d1231a19343dd87bf0f361e7c3d1945328a230c40b983b903a60744061813728aa0b24a0f8b7728520b7416f834d06c62f82a2ac3e107c60e6c1aa91ef17c1503e12e940f26ad514e2cf888f11d622441bb945114d6305c2dd8bf30d564cf43be87110e1e0e645c58c2105ca04d4a0b54518b3e15f4447918d0c9a1eeca1ac7a325070bb4941542d86c650ba941c257074e0e3a8c6c8f90f1e0f042f0916f254249ac68086c5285945be47c88eb16c749ac3ca866b14cf1b843bb464d911e23ac44883770c9a343c5338c3314d705cc1dc916e94cf15f42f084ed0ee21cd41769195031e363c383464da4e2226c44788eb0b3e500c2ef86cd0c9a05cc6188c170b7650d42f687230ab25142326c89106ee206444688ab0e5e23943d683b516c629ac5338ca318622ddca14824d03a6074437382dd05be0b848c680c5018e2f841cc85bb026a31d4192832103d207f41b18cf51a161aa4303860b07fa0fec326928296c722441bb8b6324e2226c44788eb11220ddc2cf85ed0ab216ec8b7945198022fcca1a93350eba1c441b18b8a96c7305c5b1839d049a4632a27c39d07724f7aa26c6cd28971cbc1e687aca8931a441cb516f873a45baa23c2ed0e0d511638b9408a8732244447837711f250e28fdc6c523f5510e3648731085a18caa20c4590cd150fe33e8380a86f167c2dd943f246205cc5f9921f286d50fe6198ce5281631daa1ec8f3230a4662a1dc3c90f2950e61e3926b0f2a19dc3758380a86f30cc60b92a1071210b48a58b3728630f24a185435982e30bc9f18bf2a8670e7c46f54318d8a49aaa17c2e5064150b6216914b16ed239639786cf11c950ae177821ca8530f0c1269198a84f0d8c3ae5425a7e20dfaa11c2e506c60c7aa10c2530511507e12982c2a83b094c34e541b82e60dfaa01c3cd05da1cbca0187aca8331b3c1e78780a82f07f419253eb8bbe4faa9fac3a527e9505609a8320a8270e845ce5411847a0b6aa07c19b072d50361c38706a817117c90c54098eee484c3ca53a58d924e92a03c6790b0550163558c5aa8071a441cb819b071d500604c8034a7ff167c2c1858508be05cc2dd8bf2a7fb1c9431d53fb83fa0c9a9a8c6ab26a145b68b69230a7f307f430b53f78e6218d29fac2e707214fce4508794a7e319f42c353ef826a145a9f6c63d0c694fae2c3858508be139c62053e982e60e0433e9218a7cf1c443bd46f18de223829f2c7d90fdd4f8e384933ca7c31a6c14453dfa36a0dea9eec6cf04ba21f29edc08703a94f6609a8514a7af19f42c553d589da14528ffd1ff0b0d4f4e2058512a7a3030409a81baa79f020c27153cd85ce0c828cac3a723294f2e0fa825511654f2613f869ca78f1fdc3ea53c583fa4f0e358861aa78319bc3bb514f8306453a9dfc469273d4ef635a83b30f194eee12b838ea77311a42da859aa76f0b9c38353b587724e0a94ed29d09b54ece44788f90f294ec638b870927394ebe353870f0eed4eb62df878ca37b095c8de53ab84c24ea61319254a74f1d4409a851aa74b10b4260534388d24d0a9d1c65325b14e8639586c70f554e7e35b80c1093d4e768b685830cde19d43bb92130f214e6e06982c2a73315742f65397913a226c93f91590eee19ac3c85395a2b2160c33a8790a72718f43ac5391911e16129c7c5590e754e362778512a717484c3bc538981da0b0a9c3c2df073e4e0a9c2c5ad09de4d3496c841308b215ec0b18518a53704d4174929b0a314e0e3bc9381a4de0dea9bfc8eb0f9e17b29bec6c70e56112c22c8632a6f71b1c395863b0c6608ec334537990aa101a9bbd23f0b054dd61ff886100e14dce3858604a6e316ec24c536fa0b641342918f5a8c2b196c30a536d85f6181a9b5c355063d4da605080d6a6cf15dc3ae5365a4fe234a9b1c1690af54d861238662a6bf1c2c320873ca6bb0e941ca535b8fae20941035359844e1f629abc25d071d4d563318758a6a707f418f5351a3fe1dfa9a7c46f09de16c42ca534d89de16b42098512a69705049a4c8010f95) (q (ReplayFast.packedGroup 6 0x740f2903100da0ff43fd94e5823a03fc7a594db8a76051a1fec06900de1f9c41080b507fa07b2a6ac06d00de08ec1238fed201a0764182812329a752fc0f5464380c60794818806d00d201bc218903723c210fc81583eb0a1e3bcc32187e5015e02d4006800f08ee047420a87fb0bfe20840f6464383ca40c421f902b0a1e3bcc022948d00da01bc21887f910520474091800d00260c14a6a900d0c8647341058fec80c7018c81b91e1088610fc817902b01da3a8404983eb086253542ff84e10829018ea6d902b087640bc0768ea1012601a4a69808529b640ac21d902f01da3a840318013086640b4037843103da17fc1fe94e30c3a18b4a688feca9c702143314063812610cc816806900de02bc3f287e1103e4aec03181ed03ae07647f6862d043a0a3ca5b43f98ade199a031c433205a018c02f84310bfe0fe405281d91fda53863168662a9bf18a433254dba9b600340498ea101da40bca6ec1e5206201b4034850f0a163bcc819811d08fe1fec3f380b4a9b70794818806d00d235c46b9850f0a02533477980ff015e3d2c3f287f902460c1480694d986720cb438354d7867e1c1aa6ac06900de533400981ed29a7207c3f280aea99b0794818806d00d2143c77994ab815e175ea2f811c83cb01b4034806f086211142208437087a40dc817902d20560fac0f28f4b0bae03b40798ea11c6a024ca5584150bfe18442558fd9206a14840e580cb0fde201440f813f002607b2a55c441205e13842ebc1e5087a40ac21b902d00ae11048178445206e1564a468431252608ec12082451fda3f647fc81d90bae11dc2488e350cab533c034806f052a024ca6682068baf0fac20a865509564a1427687350aa1079621b902d088240bca6785d72066079404980971c6a06647ce41e583ca1fbc21e902b088a40dc21b902d07d610c4220902f0bae40cc24684150c1a14142559035008a015ca4680691ae235cc06581c51f3a04348f8870705de00d405480a7095a1a720f2c445206e10f48158437205a0fac2188441205e175c819848d082a18447ec85ff00de1fe440f81e50c5a3fb444bc1d903d907962eb9033087a40ac2188437205a0fac220902f091a14447798445206e10543068505008a015c0368d711ae64a14252854b095a1a74383810f03ca00d40538f9d0c4b040408e45d7886e40b402b843d205611048178445206e523403484af1d42175c23b849109c238d49498093047609147f68ff9052a52aca5b45d7888240bc21b902d087a40ac2188625095e3a8425692850a96150c28e84a507d612ac81a85e30b3e011402b8445206e15640348d711ae6105430685150e0e1a7408281e5006a02440538f9d0afe07142eb80cb0fe2225aa68c06900de0a540498209299b02c43f188268c4b10dc8168445206e18a43128441205e10f481584ab0f0240d42f18057291a533494986590f7a40e2a66c441205e10dc81684af1d4210b422290370c5a3fb4312843d20560fac21880f909c23fe41628415052a194c5a6856116c952362188083291a40c4220843d205e40aca6684e3091a53440ab8514a9a310c4a469031087a40ac21b902d088240bc04194d109c612348198f4b095612bc21690351d42178c0e5852115a55306a608ef2a9a35234818843d205610c42229037011253442098662a9a352348188441205e10c49e754cda91a40c4220902f010610c4271948d206210f48158509291a40c421e902b088240bca668f4b086e40b477980ff2972533e2578ea0a99b1bdc382948d206210f48158437205a111481b815b0a864a14316834aa9830c14a6054cb8396532646e8803298f1fdc08e54c58afe2042a61c00d01615306036806f03de52fc091548d8ae25234817843b205610d48169285088640dc3168fed02ba3d2c0b18ef301fe05a4806808900da01bc21885790cd217fc3088fd9060a076408f81ef297f208c3fe54af812652baa5ac7e30fd952360ae8f4b02c63bcc07f8069086235c46b994b5206e478421f84ab095e12b4252902b206a3a841f581cb29721054a4687ef0196024c71a826d8d621a741368616a91b03fc036948ca9733bcc036806908ee124471a8093023a517c05854b58af2058c779815d1e96020c03a807d011210c46b88d7309c6199c33484650d921abc209861b0d3a40aca5c81dd08663a8481684ab206a16eca5a851901224952a5ec11f28e204faa5dc2eb006952e621884af205a478421986690c2240aaa5bc093019952d603680692967072c07f80cb296352343f754af819652aea5587eca95b1d4481c4811820605e409f8805102152ae3f180b0a54b45648d692a4a9531c0c37a834ea94f486ca52d18706f1528e11e81fea8df495ca3754a18e520d2aa4fc0f523754a4e0229292802b47dc038880710b2050400a841ca93b225439e549b8b9e4ec2293c71b0aba170c29354998b92173c65648d98e161c5c39e88d911a222ac8ac8605292f19ac90d5495a5ae1812a49c6eb06f1370e6e585e71b85524604b80caa91f037c74d548d900a04f2a45c4f30e0d522612982c0a90f088c10654858e6618eaa41c1d9041552066c58d630c3e35e246bc71d249a48cc46b547f849a0a82942c447250951f644a88f4a8f707640f554798b761452326c5b10c9951de9359177a2ee17baa3ac4170a5551663b882ed2315) (ReplayFast.packedGroup 6 0x553e8ac8790aa9b04d4a16554b8e220e7c3bc554983064982aa3c61f228d551626885a70bd5550e2098518a7f31ac49fc5541a4521b5aa9fc38919b554f627180ed099554ee08781112a731d2c3835537837a52baa9ac29b040d54ce18281eaaa63474c217552f8eae1d3c19a8634aa5b04440878706aa571194368941c8fe721643f955298d960afaa93d51d0f95536e0ae94daaa4b03fc08f44a38cc64ff4334449b89461a1c24d552385e609841ca54eb88660fa408e94eb07fd5486411885eaa3f07dc417c6b10c2d082630f820908462164417551d8fba081ca8dc28f01ad546601b80e30f95545e3148539085d5456344869b093d544e22b84e29017216440544c987d20ffa261c4c3099154463638780aa1f1f5c41682d4aa1b0ffca85c8610fd154263339507811215eaa82c0f909c5540e041857aa13342648a155018926138a245c48b09c5516e044945aa9ff04f40098206a9fb1b3434e54fba9d60472a7cc0cb29ef1fb43f180aea9eb0b6c12182450ec153ce12182daa77f16d49df53138d9a4c4aa78c6f70a2953be340868f093d53b639792a6a83b1adca0e54eb90c21ffaa74c1670af553760a98624a9ab46b4a67c84d07bd533636a9148a9831d5c33347eb812e1faaa5cc4390fb152ce04682daa95b1a8c38883a10ef1523639986cb043618d28f0c89910a13fb6343869b05093f6635a878c8917122c24a869c86a308ac01d804b029a47da1a4c3510df20d22321c24708b21d5c33444ad82a603fc2918140894b1ce41ae440583b201940338825107a208c105835d0c8207ba18bc57b0e4a1c1a136c5010e0d07960a594b280c701a4036948d03ca40c40318ff904da03e407580f1205e3a8471a84350876024c816902b0a1e142c7799033080a11fc05887e50ff2047407e80ff028e3d2a136c0631ff25234136902b087e10cc21d9037205a40bc12291c7007e0c5c25285bb07f31adc250431784da40ac21d83f9205d09b60318ff9291a0114136902f086a110c8169037048a471a136c04500c63fe40f29031291a10c41368245011e014c0288f4b1d42143c77980ff2972138a136d1e1062e11dc0318ff908620114a468057011e08f47ec8243201a09b471a81e5206201b4034850f1de60c1409187fb0fce02c404994ce862f018c7fc8431008a523402b808f047a3f6411b8fed03b2090c80683eb03ca40c420a850f0bfe5302031c317205a10d481780631c6a10cc815849101e60fe621884e2862f07948188317205e10ec815850f1de6018c71a826d007e523421883f9048e1d5c8e3857b01ce101475043f9862e40bc0318e3504da0794818900d295a0794818843b2056143c77983eb04da5234036806f086215ec29d842d1e9603fc1fc84150bfe18447ec8305023e1fec41081f287f310ec81584130cbd0c5e0318e3504da523401f80f3238e08ec7f682c903ca40c425584ad094a12bc1628ea1052a0c5c779850d0a0640cc2ca81911d4240d47ce81c50afe2a2218bc26d048253547ec426d886235c46b9903723c2110c21f902f205612441f58415095a1294136406387f2018c7ec8043059252342188317004603f43218241011e533475080ed205e10eca6e902aa99b008c2188043291a090404780fd006202b406180fb299a40b4219902b0c2252e420a54cd89e63bcc0f29031291a10c46b88d73080a5332a72c1130e0d5336120802f006210bc314857b0ca61c1c17581fe8c870c5c07e903723c2110c21f902f205612bca668ea0862f0fe40318fd9062e40dc8f08443205e190c11a94cf206e10fc81591e107f23bcc202928529a31b243998634a99703fc08e4643a3c240dc21f902b07d6110c81780571de6010ca4684311ae235cc04780ed1d42138420a8613080a4a1436484a50d3a0774297c259006910160f2903100da1474299853b206a3d2c07f94ca862f018c7ec824103ca40c4a4684311ae235cc202902d086640ac28086110a5e1c1c0ef831703fd14be3a586650e6215ea202c1e52062523421884050e9614e42bd440580c63f64a4683f903ca40c42188d711ae6190c17b94e52056534429784050e0d14be02b87050a5e4cc4329857aa9a3018c7ec8241291a010c8e3843b205e03b475083f91de6079481884311ae235cca71861d0c5a3fb4202870709fe40cc24094ab29a110160318fd9062f0c5c1898404a9cb015c779804303ca40c403680691ae235cc28083eb0e0e048c0ef87fb006a1f9c04880ae8c87018c7ec824103ca40c46b88d730c8640ac28086110e0e19560ef81fe8c87018c7ec8241291a010c8e383f91de610ec81780ed1d42024c0f29031291a01b403480af0fca1fe4a724405a0360f6c80643fd8c2219a21fcc0631fb2010c0f29031291a01a403784310a1e14348159033087e10cc21d8481206e40b48178241238e03b4750809301621f94414885507f218743168fed052a08321fcd4e30bfe10141f383f9085d018ea75902b087640bc219902d0c86018c1fe8ef329d208ec7f681d903ca40c4286903309021952a75c3fd1de607942879030a9d301040f29031291a471c81684330a1e40aaa73c11f001a02ba1fec64300c65234a6a94ab07fa40b4219902b2526014c0288f4b1d4203fca66c093299952ae0368069001e004ca5543fd80c6190ca46805729aa4a4c8158431011e)))) (q (q (ReplayFast.packedGroup 6 0x5e403288130fce02c2b1bc43307d21074b1ac3ff101e2192b19c6cd0f0158c61cd83b711bd58be3848778a487177c92143af875e3f62b16c2a705661a72b15c10129d558a60808305023d589e044808b0c5a199a1fec45307f958960ae8537028d588e0ec882303d5588602684390c3e1f5cb0fc8250415587601d814f00961114a32561b82024b3e0a9811d259e1592b0cc5410222051ab0bc16727b653a2b0ac22103b207bab09c247047e185ab08c4ed0ade145a002c85b23ee001420e51b181f246c2b07c097019147768ee88d506995836050922eac131a54b044db786c6577a6c9c05300aa52a269bc05100e60b1c16d4d359a6a364c6db83071a6d582e34a81a52c130a2c69c8288ac0f1b546bd5605833206946aa56038606054408f5601829657fe07f813cabe718fc6374df7abe6378c21d8df6abfb004c0f555fb860e51eaafcc7fb023957de073809901ad365604a80ae9a7317dc2fe94a29a6b365469c83011a69365618183051b2957d601e803b1b2d57ce221843f1bb557c60ec92aaabdb57b43ea55ef8fb21f543f294e78fee539aaf6c7f7024557ae07595e9855e0b6aaf3c7fb023d579618e95deab9f1b54ae755d188965742af1c08501060db2af0c08b011a0db2ab7c6a12add291e03d8a4690ff04fc43f856497af2f3c3208bd6abbf17dc2fe8deeabbb180c6ba55db8dea1c042a984ab0aa157662fb85fd048207faaebc241050d57562e195d389ce1612850d31f2141488603d808501e603e49104835906a1f5aae8c5f90bf614cc21755cf852a543aae6c48d2a5f113c20a4eb180823ac2a80c07110c2101aa6bc35924b1515e22780f30922138a9b3c8f3230a0dea945c5f70bf201e403b86629daf03cca804ecd82d2023c1218ecc9d9f47d415f4ecd847e0a1a700c449099537be11f81fe9aa31c4c301830a890f35a46b083051a6111766f78e010a4635421fdc6a907f611742434eb1820e026c9174e798bee17e4697c08b0112198a523c08501ea03bc910498f91220ddc1bd4985830205f401a49678d7a1c5c90d46318152044c0c3462f8b9e17145fe454b97f6172460444a5889a4a2a19fc36d0e6e515c0a0405b8096016c743405d8d021a24161405b809e01347678eb3094a18b4317863100b61d64a97875a80b734b4697804d1d66013c76784a50c6218b402d805d1dae0cfc136805e80bb013475983351d7e12941a08ecb2352259a02dc05b009a3acc19a8ebf1a5a34bc0278ecf094a18c43168edf23ea3ac42a58ed700ba1ce44c783051cf21424a6b454b809a3acc02d91f51d6234b4697804f1d9e1294318862d1dbe0cfc383826d0a063b344c28e78894b016c0268eb3009e3b3c0298d2f1a5a0d1c19f83350a86013c76792851d7e01347598d2f2662112c22693671dae017418ad1f500bf1ac48d0405d9dbe3b347588619148d016e0268eb3009e3b3c6978d2d00b60cfc2a1405b809a3acc0278ecf1a5e34b402f805b02b60574ae68ebf1dae18b439c8ede80b7017c02d805d009a3acc0278ecf00a634bc1a3833f066a4cc475f862d1dbe1ce42bd8ed680bf016c02e804d1d66013c76780531a5e0d041a3833f1d964cc410d91a90a95016e02e82f7009a3acc0278ecf0012016c6978d2d0e6e0c5473c811f0ffe21e4ae7804f1d9e016c02f851d0a7615a476b4315ab9e150c18a931a80bb04d40278ecf089a3b7c2258ed705ee0134759800900b6017473c811f0ffa20f419a84a51d7d4a2e11d928a948f1ce43018a46930b0c143018984ab9f014c1a3833f066a1d6c316933094f311bc2634967809a3acc0278ecf0c5a086c76f87390a9729e41df89668a87150c2a58706ab9b022c21783f1068e535aae5d1f129ad149e2738526ab9307fc8fa82410c6909861798261071d571e30d824123415716357840d0c35570e35b828aaacb1c2cab255c181e203e424e55bf8e921c1aadec0ef093d56ee0749368a4771c1491d42638d36098413190eeab73139c2c555b7879a1982aa7d54f11a156d62fc87312b6156ce28b84970a2956c62768706ab5f1c7c27395aaa6a34c742d29350ab5b4e2c3c855ab8b464e72ad4c1c91d3d569e0ac8146ab4b1c6c2d1855d2b471ddc9b2873aab43188439d84170ab21532acfcfff205e0f64808559d91d2226436b523b8b3a11d491d52f58e3e4bd2acdc729288d56663588288ab2f133431e86d6ab2b191c39d55938b5e1e328e9c5f923a556461fb8604a88f1dc4a23558fa2b24a82a5dc25504b252eaac6c21d069520ce11880e1015e0b543f18832ab17558c39d55898b8e17b2ac3d21b0cee0de2ac2c73d112a2302ac1c6470db1560637b84f10eb255fe2298414aafb223c475877caaf705cca2e52e5a5ca0f72abcc76d0e5e55de1728706aaeb1af435284d10dad55ce31e82c90db155c63998706aadf1af438b86472a82486a9d4c7052a464ea41ca51978d6e465a9b5c8f711ea22ac44a86070e7a07a49b55555aaaa23daab6c1fd0d620a12ab5c877117d5276a4e88f4aad316ec20992d90a36146422c956789da15eaab2c6470c09558e43b88d2aac3059caafc0f703a9557635e85c523961e42aadc2eb02520c8232dc6af093212848d080f30cba196c047452f851a0a240fa852eaab313bc2d893d8aaaf18fc302555591321b62aa9c6f70ebd5546394836323dd) (q (ReplayFast.packedGroup 6 0x17a406c8eb70aca4a4c7fb81591ec61484291967d217110761468023083a42d41a19678883b03f4784811d0ffe21e439b828d006214fc8578453083a15ac2b384370882147485890b32d7a12443298414883b14fc857828d068e3c2409280fd083a592ca2b90b2883b3c2407e811d0ffe21e439b828d00d2107229fcf0901fa04743ff88790e6e0a3421e92cb083b15a420e96af216d10766d48dab0bc617a485e90b921661d14a9684ab1ec6148c858428d9e1236a46d5828d0296054c0a8960f1ec50a367258f0901fa008c00e811d051a036407180db1fee42cc75b84571016023c85a81592ce23d8c3fa880109590a3672580fd1e120d1c09280290046007401780311b5236ac3ed8431051a592c21b90b321624954b628da91b561be4314842f0a8614fc2578f6321723adc04981e4851b3c24041906d1c960a341a380fd024a1f6c21890b5083a42bcb4b850b2166202c0dd441d886210ec43190b2851b0d1c07e81250fb610c408e87fb10421f9c011801d006236a46d580b1001e004404a80931f5e3adc086811502263d8c383828d216a54e4a8b90b1086a42cc076808f02d2428c18281ef0bfe19a2146c0fd024a0474b25828d2ce242ca1a3c04b29be3d8a1a1c4592d910a3621b834685070a0c344828c81073c240418f632c8e537c7fb81590686049407e8023003a10743ed90af01b2023c8e38457216242cca75d4eb01c65ac623d8e4b2d2b069485b56479b5236ac0a981512c1f42d4851953b2a5a14f4b5d54df8062013c02690b1210a0514226862d085d10760418f631fee05641a18f09024a03f40118da91b56107494990b101b2522e02787da8687020c7b1810f022200c46d48dab08620d0c858841d215e10f485a815d062f14ec15bc317085d020e6d48dab056e42c420e90af010610f485a843b21661134431cff71017059c07b9666810736ac6d482b721621074857844d1e12052c0258039024a008c431880b010603643ec87e51fee58fc07b80e91c9642ccb238eb69017007440591c690c736ac6d482b721621074784814b009604dc09280fd003a218ca4591c702d61f6ca6f81a50a35537eb4a8e4aa917052c025812501fa42b606c87da90c7052c025812501fa1f6c00e80d92d62471a20ec44d0052008c00e802f0c2249540ff82eb06421c1c3a694de868f148c3fa886308390ade15b8343886e10cc85a8343215d0ade784814b009600e409282b7216a11641a190af07d242b40388861068e17fc2014347805e0d1c0ff50ad8046007406c808f1017059c7fb43479e120adc1a390b48c5705044058420868f0bac22c8029004600740178da91b564954a9c83212d7656d4332434388b200a4011801d005e36a46d5861124aa07fc175826d2a721ccc33242b7829603f401784ad10061fdc15b90af0c225acc0ff42b7895a200c3fb814b2d6e54942ff82f703fd04961a38f632916428c11990bb024a11348588459216a148c22990af07d201bc03580fd0282201c42d841c824b522c8518233217608ac8368225210a0d1c7b1806b00ce087c07e8da91b565b1c083810b02123ebc3159571051e1ca41a18665215a183c0df813d100e1fc4b078eb7056e0a24011801d01ce049404756b787d25adc25656c982ce58fab63d48b2d8e0bac19056c780460074017802924aa522c8518233217608ac8368225210a0d1c10f8da91b5607fc30786110a32479414482f10332045aab8c02f043a0bc4ab851e5a3ca18acb62c2f10e0d5b0e2b494c711015afe0b4966aa9175afc8368221210a0cdca4556c187d21072b5fc3471ec601ac07e803129161ccc19b87290e6a421411390bb2d7642d4b5e90b10a46050440187f7101e5afc17b831d023e3c22b5fc06f043e00bc0ff85ff0c2242bc1f48402ad7b113421756bb82d25ae622c857aa91736ac6d482f129155ade401880f08055ad602f81fead670bdc08f56b182ca3fda1a3cda91b560d1c85183392a590d1e6d48dab044a42141a3952cad5f06947fb56ad86720c82b55c0ff02961474a6456a981fe052c3fc811cac8b038cb2256a781c65a9623f96a3812a02c2b50c72d0bbe58cab4fc247011d5a76277859aad37059cb4cc0e903a95a5e23f847d216e142c8574809907a2022a57c0db090252baaffc14b2bfd5a5607180db216612bc75b56938256051ab48c0db295d5a3e07781d4ad1b11eca75568b866a4212b44c68709955a1e06d847d295d5a1623e94eaad07059c0ea56818126036c065567faa5a051ab3ec4bd216159ee19e83450e0d57fe08e87f5100257fab3cc751205159de23d83feaceb0ccc1948706ace709048e35671895e42c2b37c4ef0b2d59b64a1893f011d59ae123836cacd311542bd54b9809e52e2b33c01d0046023ab32c01b0042023ab31c3130e0d539e3f194e6acc31204058565f8106021cab3565d8096052c3ed54c3aa5a58921f6c3ed082952aea61811e903f013c1f49374801b01bca5581ed103e20843f287fb015e003408e565b862607fab2cc2470cc9595e942809f8d9218d204ec09d013e1a72b2ac5372c85594e3088414aca3037c74e564f85360322b26c1bd29211f6e01c87daac9700e40a984410fb559261f4861f083d591e049964588fa02c2b21c15d103159062768556ac7f00fc077808eac7b12a425a869cac77115427156399022) (ReplayFast.packedGroup 6 0x1666b6a89850b2e166427e847500695b5627d84730b295b4e23480c107f147fe22f85a523fe4ebab68c1f503cd5b361739194aaab555438b83db2d995b3e12b8284ad9b191ca4ed49d12cd555635e86a112ce191caaa56cba8961a44b57525f8d96523410d863d24bd5a5647086772d295b1e2e9817324d61e5433b86750dd2491294cc2cf25315b16361863f26ad5b0e1768394a9471adcae194a305115616ac286d8a7174e2c90d5433aa9649bca19560b8d06582a245c0f3091551be2fc946e8007012c001525b8bea496a927c5f9249d02a634b80a8ac4708acb1142b7aba20adab1ac1532d85207e219881e901305344045621844e588269bc0771a6d56062809580a663015c998516b8ed245aa972c39b25c957161d695c48acf10ec2b35571888a58d29abc6a326ad47960de91e4894b089c252462fa3c655c2092c0df0249152e317854aaa6f036ca9b550988b2542200ac14f00290ffe22283feaa330544a8c52b380a64acab14c1512c515af606f9490abf70884afd5533845654caa60c247298119362e0864ca6bf1c649af56478482591a9d6c3b127595aee0b39668acb708fcb2d43fd84820ff2b29c4532ca551ee110947a948f1a0c52352218d064882ab2c6a12ac958263419608a7d71ccc9f554b781b652daa47c0e5291d460638e918091bb052c46e48d5846e235202dc04900b554463959510ad6f1acc9d640a9822a02a40c356b387360b3c97256b187420b3c97994acad5f0f348c754e585d65392911d239244605ec1ca52e5876e4b94b18569786ee23b43bd5695a35a0de2ae2c1fd1166571412c8255006a0bac0948324ad1b19ac33894a6a4db090c936568b8d9618dab3ec2450cd1159e071847d080e542c05a45098a121c1a00ac52302060502002c7310c71000e00a80050006159ab3cc04b029e1f6244bc2270c06225ab38c08d010e1b4416d565d8d0e131ab24c6d10989591e30881feac6b08ccb07c1550fb10ffe0aa87390ad5002e01e88550fb2002c1ff55ff81d64da2aabc6910d36132aa8cc30502454dee9bd865e801b01b4034800caa2f009c20a550d8ff218928d8c2452361540e05480a70d3953ae07b84e2a9cb0ba401a54df81ee06eaa69c6ab08be169424152b382b24aca9dbc771276d532e17482eb24ad475e8ca91d7298f05fc0bd922ea96303ac051548ba4561b6a9abc2cf0db14b2e37b875ca3cb593408194b0858b021ca8142bd858a1a4415e42a18d7e0a8245ac5f50d7622d28c9c65329192df65be914b1a0d42ee356878ca17323ec93550b791d222ac30550b585da4d5a859c6a12aad42c627a85db0b2942be351954aa15b096405550a381fe57fa842c14b299541b68f896190e0d3ebe2a381469ec71f741034f09a9a6047a432d4c710c9082606b828f041120261ae880902793ade04f842e822b0454a724e4b88fe18a604986289b57197c6d4c6af2325129614d84a481073fdc04188638112202e04281d48c53036c058456985e2045a2b3c807028114fe0ec8206899300f421d91f686870fa421983fe810704ac041428d8896023a092c47f2a6d020e09280fd00460074784808321760d0c14690b5088a132429f8ff702b2159c85980f7011e1124a4590b08acf13247fb81590a7e020c85d828d216a11141a18f09024a03f4011801d0fb604740278049000e002c3fd90b11d6e1f9c42e80e9011e111c85796452d620ffa29fc0d90992008c00e853f011603640ea8ff68a7f023c0ac8ff68993020c85d828d216a11141a18f09024a03f47b1804b0fb614fc290852321721324858453f823a1fd44008140899312ac25e90b301be3ada146c28d1fed129630f820c862f1d1ca96428d8686020c85d8f09024a008c00e8167099242cc221828d1ec6012c18b90b1094a023c06c80fd2cb9129607e8451215e53ac221812501fa1f6a18bc28d1ec6012c04190bb099242cc221816706863c2401c8125004600740188da91b56112cb1f808f1c960364074951923ee3adc95d87fb012618947d7811502260adc85c81cb01950ade22581670a660ada146c167006236a46d58111021e0a34858844b062d0a3604190bb099242cc221816706863c2409280fd00460074027828d215e1144856808e851b013c0868faf088600e4092828d1c96107604a80e3258e5912146c10d1f5e0a34b1543439e120524036814b02a605447fb8f63216a428c0868faf0686392c04a84a5215e107485883e9068e42cc264c455101510766d48dab08961074a9644a5821e36a46d5845104da10763a7853d0af50d1e23e950d2c890d0e784814b1ec605448518153216a3fdc0368149010642ec011963f0896114422a90b1215e42cc1f4828d2c6a5924b45428d88f65a52041cf0900460a3404181530685020e146802301060d0e85a83431fed020e20e828d1e12049407e811d0fea1fec3ee885d010611dc1a390af087a132420383ff216217fc00b844d094a1994842861d0415020e784828d01fa04743fd88210ab2159c8598ff7034a42dc041844d08a642c4b4690ae81070a340d280830a7e146a2b3c083051a3c2407e811d0ff620842ac84570a7e5abc28d453f8052008c00e802f0062105492a85ff0c1a41b40928da91b560a140f691e503b242121a3c0fd023a1ffc43c8347024a008c24b8491216e42ccb25844101be))) (q (ReplayFast.packedGroup 6 0x16dc1d5818330464552a93c04d2a4d0cfe0a7833ea6d71c2c9b54209844e0822c17c6b1075a04d49e281fd0516505c20780b729c960b622f85a10909558e320956326bd60ae35a8786aee31cacbb858298c8a19045e75827a47e230abb0c6ad2ec1609663a864718d1608e343878cb04322742f5581f8d761b5ac0ac0973029607658386451619606e266972aa97b03fca5e5819849a0de29c0c39d27021deabf9c7312fe560168428f1aaac7558cc0251718b7a45c29fdc13527f5605e1f58414a87f461491f943eb02b06f4408581389a21a9436d58118d7a1b5a2a2c76f0bf21b2c2a252f1a5e249d2b8bc5b12cdd55be4b388f5112a55bc2f4959490ff053c43f557380765c5cb0a556da7f255ccab641338a2614542088132a87f50fc2c5580f83b6591ac06c4150a31602e34784a0b0131da4362824d115156563859594b00f114428c41338266023ac02c70b0d52181ac01c3ad16516006368941ead8f15742f5488b9116461cb6357ff8baa3222bfec37711f6211c44784e70b9e1e64bfdc6750b155fe634d82c0afef17149a057f589a255babf9c42d0aad5fc613282750d395fbea218ab688d702e4235849eafdb1a64161559984ae5662bf5d68d27155fa62378594afcf0934bf157e58c8a2bbab7ac5dd08de5bd4bc357e386f249bc3bf571d8c8e5c72bf0c2552c8d5ba6b74863aafbf1a8c3bb57dd848647a2378c5f30de24eba213c42707e95b66022803f094151aea3588e6a80f239c47088cd24e2501a12dc25b2db1562e323958b2ac95f6e38b92869197232cbecd14d25e95f5e2fc865f1c1d5d563999754afab0b7c18757d38792486aa53c3c50d8a0934a5357d187621e32be7c5c10f295f3639797cb8d9a1eb2be4c6b123e9499e93388f4af8f1a4414457c5842a0d2abe1c7052e4e11cc2ce5587a2b246b4ac357c1830211d42ce57bf8b9e2b4a668c64719a15b4e2da96d291bf0e7c46f57bd85be1bc4aa557bb836a06ec04d8186af73540c0d857b7878650cabdac2ed2f67060c8ca57b18bb65c2abd7c1df0e0d5c9e1779726a3070eec8c157ada202442439c90daaf5716dc1d757a98e5a1c1abd3c59503361672bd2d15b24995e8e34d859aaf43060c8bd579f8086010419256938bba58ca0abc1572d255e561df9794af3b23ac99d579b82e6174ca1c8584af33175463f578faf1e2e141d08c1aaf2f173c9d988caaf2b1b1490d5793a2b2259abc8c5d515bd5a5e35e86a32715237eb4b88deaf1f0e741cd8bc8817f02fc24f578d834e3742bc5c3ab0b6552ce04394b2af131db43678544af0f1774953578586b65ac2bc1c77b24bb49741ef57818e5e1eb2bbfd1071d82072c7ba557b877255ea1bec3b906f95df62ef8ad2aef7094c93a577988ca4e7abbbc6cd2b6d5cd607f814b2e695dd61d590b4aee75c3c250436184ae5aba097c2e5025e0d8419057718d8e18cab79c2cf2de55dbe1db839b06b65354b18576d899a130abb5c899113d5da61db88c991921f44b9e57678d5a186abb1c2cf2ec55d961ad96b2aec71afc36d5761808a010c30d575f8b825c2abaec3b9076e2a529a9c2c926a55d6e234849e89f3051427c8116aeb31ccc1a542eb8d261c1a174c2e905d55d5e5af821b19855d5636486328ddb5394383467b8cf61bb41bc56d9842e5b62ba9c72906c61d7a200c60308015d4601f804103654d76173935cae9f110c3ec574da0660e14811574b88861362ba4c1e9050d5d1e3928632ae8b1be43af5743ae162d628fcd1f906b95d0602a80570c755cfe34d8286ae7b0b3c1f0573bab8a31cab9cc45f090921ce43984d8ae6f076c1a75735a8e604f2b99c101023d5cc632287190e795c662fa97188f9320943e456d785de5b5ab97c84928b95cb645a88bcae570eb40609729aa2a49d2b09c4f50e0d4d4e1d693c527f207f4a0b93532c26114c14180bd23d15c9e1788034ae4b19f41be57238da211bc34e57218e66086c1a756dfa91a5b7c8a553ad8d664eb2b8fc32f0585395e1ed90269cab395c23d8e54ae3b5594b8dd56b0dad5c6639088cca7db20c444c829d0db208049f6571790461f22b68c2e92da15c56363872b0c695c4e0fb8284ae2305cc92256d184aa5b42b87c6870d360a2ab86c043007e0a0ab85c6cf07a21982b84c4c708b622a2b83c465093d560e3509582a1c7438c55e83b715255c160188186ae0704540c350e387720ef459d4e59a1c611f472c570183220a2ab7fd0051f2e07047a256fd83ea0a2ab7dcea303963d3291dcb0d059e2a4a8decea91eaa072c82e5015a02a3d1c0e58e9c87270e8c8de425d879e09741c9426384c648ec1ca56f99a1633d43208d00adef191c68256f58dee1672a5ad4b5296d236e3e888daade71afc36c56f18ca65bbe3928634a16b0f2c85a56ed80e221ac26c56eb96260d6c55556e980ae10ac01a56e784720872a94c21b2a5150de399943699e3191467856e5ab8e199c8d051f3a3e60872940c3c10baa4a02b71c3c10ba61e52b70c3c10ba649aa9bbd2f509ce173c9bb88f2adbf091c2268668adbb056c0a356db84361ccca46834b0c7a0d5439e56d98d960afcab98634adaf096c10a81e6adab4c0c47091ad22b21c3c353938306fa1bac33b921aa47b1a9c387860685d71c14175923d0b39525e38b8709109e213493f9159292e1de29abc6bf26ad) (q (ReplayFast.packedGroup 6 0x238c926871f16ca337464996df2296150cb905895830a3064c64989519a9632e8d18ce711d633840c28c19073a4c0c66a90af178e63265188a2f2975631e3518778b18b223c47c889106ee623ac61d1a30f7d62f63519432b10362f43969880b183103c28c58bfa4c6324abfdd15924e2139c2e797fb25e962ee38e95acb173173c38f939ca49f08ec1a44185b16a061466a8257146228bc57982ed074e42d41b0839516ca33a40b686c52f6632cc2e996e11142487c2cf922318b906161d398b9178e1c4c51898bb18ba1aa41b08ce915e60f0485a8b650d8a468c67387b90742494487a930327163374470871f05da456464996e1311a32cc2e0818508de493ac5ec5c12c6562ee12b98bb2d5e33a2c5dd8bb2d6e339ac5dc5ff3172095c4599277047a195435b8bc70e261a9c1d08771071e0ed492891d319b962e65188a2f316f5b340bf817b245e0e8c1c982e70ee260ec09a832503ea4954b3a53b3a766161ac5ad1a319cd584e3b79612b1671bbc37286770cd620fc1bc57eb8dde1ba4372839d2d2b0eecb46d68d2fd65a543bc42bda296086c25e82bcb163010c0208322b15f18eca4b8634b15b13443529762b10705ccc4158ab82e6506c3778584b1531efc92157738d6e5dcac53c4e702e6162a90ac6b7242962969379302a5a741843d1905c8d871c6c96946218d861882b76c0e52dd9628ec518498ab431c64ad058a3835e1272c4fd89f0bdd48464189210b14343143019070b13f21049d7589d878a2a4ac4dc39d07764942c4cc39d07764e2ac25c6bd0e2e23a447388e1113222548ac86d90e7a0f644b357d3b0962382bd1c6c52fa54d8e44c9362a72b49c49ca535d83065e8c9ae441f8ac2107c2955897a91a2d4ac4ac39d2605624e38b83bb0f2962468ac988f8776524ac46c6c5077e49aac45c5cd28616226909926ab10f0f1493553ebafe610b49d293eb028a495aa49d26b0f2a19dca49588583061672c41c5850dde4ffac40c5c70ba2324ac3fd27111365622c3ec08b03a951ce07f814b28e561ee410883ab0f318fc58256d587765b52c3ac6bd24d561aebc38cb2b0b71f3c2f75859a8b622e2c2ad875267561462e8931cafd318fcc0f57138bba568e237859ca92f11341208668a79723ac535536387b61b6294dd76926ad30b6a4b83de98571c6435186452b45307e474889926ad305635196f3073a5da241ac6450c7e33e2328c8350ca1302e26891aa97e316d48cd4b8984aa5c4a55bc4c1135f112c21749ad88de17742ca47cd935a26bc3e691a318561c44c2d47cd956e2fc460a87cd181616c48d18c2b0b4e4cf45c48c1f0312064c811813530d5307e3e68c0b17ff13bc237859a971323ac3e78c150f9a302c2d884ef0a2a15642f685c12fd12adec2a985130b2104c60f89af0f9a302c93089ad0816261420883f702fa060491793430b6213bc3b798791712556409a929b0a5a1c1c55b930307324f2a55bcbff0d4e2adc47488e111564564305928103d230b4191872326c561e62098c1f0f9a302c9a185c1182a0e8498188eb0f9e17c426693beb0b3104c60f89af0f9a302c93089ad081626141fb8c150b6213bc2ac95590a2a2e240c4819103265adc61586a707424c0c81188e90bd222ac80f860b091e07a412a828ab0ab1f34b698c0ab0a749fc99e570388165b4a994c4b10d39309e28981a10a2d2cd635585a10dd21b8499493408f9b1f346168c15166a2fc42d08ab70b8e0f0461398529853168490f916f0f2a223c37497f6984f227444d923f22b25fdc37487948f9b305459a8bf10b422adc2e3970330aa30a43d98c2b184e616426887ccb0ab2cd45f88c1530f2615444e5879956e305459a8bf10b8e1684c29d269184d5c0e6139853166a2fc460a84d10b422adc2e385ef113a49fcc2c9702b0a72cd45f88c15184e13442d08ab70b8e1ad461587cd30b15c0e4778c2aa74f540cb814b35982a614c8d18b35156e30542e38c2b274e23acc3bc7cf30bb17bc26697798b765de259ad31f18562cd4616985d184d2cd698f8c2b0b762cd2c23d45f21092cd623288e5166a4e7c61384cd308e1a8cc3ad22b2ec561ce2ae913eb0e30434c37c0a1030d61b6098851aa74f16ec9d78c1f25b2104c9d387770d46309a9d3c7090e2230a49d38b88b0d70e845c4583f818260fab4fc4572d3d617655b86bd2dc223cc93f94ad171204d4c2e94ad17122adc1e0870f26060e64aaa942d185161a61ad870d0e79619e35e9376b0cb1c8c3d992a6b0c71724c30c71f250d617e394875eb0bb465c60f5859935a26bca5693af30b1616e3879859971252ec60f58578b464ebac2ad27f27c66142c29c5a330a3468c615584fa3461ee2c26c167011e112c22a84c2b0974564bca584989da15bc2a85847a75e611c2098c1eb08f4ebca568c1f278a2e22c22c5e1098157c63918780a9ff0884af84805900a20a4a7f40c981260322c21c451008a0144075926c87530ea47ec584182a6040408d583f8826126a911c6b704ae0e9c45980c1082607dc91184a0b07b04d4192583b874a60e609a93ccaf3b223cbce52d7a47a4b5c9d75837887e534ac1ac1190a3160be44c8844a9770eb409a93c5305e505c20794bab06703fc3ed58318b7a42ea445c3c711155f5e2fb97d6ae471dbcb9155af8b8a56baa60c4592981596e0ef965ab047) (ReplayFast.packedGroup 6 0x26863848c2a90ef21dc02b805113422704605d181181526864d08877181701cc02b805100f2138c26149a180f201d46e7857b1342302c4de887700ae0154028931f0e8e1d444db92d90c721af4c3189ab0f9a23dc31f86a111325db436b4dcf90ee015c0298cdd89da373a605c87700ae014c66e89a5181613d46e7c7350aad302e66e89a51b9e270443b855913421c7c2e4934308de302a6e7c87700ae014441fc46f107d337643b805700a233744ce8dcf0b8a27048c0c6cd08ca132a6e7ccdd133a168c43b805700a215642618465099a132c2f586cd0d92226c6e789c099bb21dc02b8051098621dc2ac84cd113e170c2e289a113821cb42768cdc913f168c685982090ef15644d491a3137a21dc4d2889f133a168c2e08d0b113a17ac26889b6a2a34a843e64d0ba47e49fc9a086e51831227e2d185c100ae014423289b70d46454426284cd0bd6227c44e8899247e49fc3bb86e52462342a8a8c4650b46170434086cd0d9212c44e087cd254223cc93f93af1356104c9b84877a34626f44d485c10ab2176423785dd1342270438f8c0b0b5a26dc35192870d7a23dc47988991a161a0436484b109321f3420989ab0c7e21da685c9b700ae015402884c5099a1b5c31e92d90c6e342c4d54c0b935201cc02b805100f226742d38c0b09c613126e7d58f0f99302e35c8791181626da686c1d5261521de353870f10ee49fc30293af07ee167c2d1849908d22692685c63f0f9933fe363872b2e8133ce38486a30d7a1c5c6798cff07aa0f5cac24cff99e61c2435186bd0e2e259ca4e936311ed33ce3518709309658ba673c0432ce5328665085c90b9e32c2650cc910b8a3212639cca12f4231ca66ec05300ae155a639cc73194233746738ad70b9a3242673c5c90baa2bc266ecb0f19ba5e846524cdd8b963392662c73505de1c1a639cc7319432ae460b85cb0b6e3002639c3cd18e61704b19846f0dee6212639cab92d4230042e58c1698bb58b40514c2f878e50ec8c392c297bf11842c54bc78e5223c2585cc8d192e325464886a70d7a5c72532c47f2d2120460a78810851b015c1464a638d361a24b6c46ed8dda2b9c2e68ccc8ddb17142e38b128a87150c617859d2f6a33122a1c59d198a150c2dbc5b12335150e5e3859d198a13bc0c28a6514c6150c479927f0b6e0e641cf8bdf0b6252ecaac813519e614643878451267a57140608c728b6f167466281850dda4c0c2d38cf3270a31ca2a1c5b71a1a061465085c90a860f1c58545b78b3a331462e8cdd135a16742db8cc499bb16742778cc48b6f16dc3df4cb38bba5c2a62ec59d198a1cbcbc34b6582b620622ced1a3030a16742e285c31a1a62a4650459d96ca2f7c0c28d0b0b460e842ce86ed11c249c45ba8c2f31062c2a5bac257074e5aba2cecd0d0b3a34342a192130dd92d965b2816d2d9a30bc0b98b0a96cb342c5b283b5072630bc5ba83bb1a192dd66858b65076a0e4c61783b70f7e23945ba4b6594c629945b28c2f05ce46540bd817f245e06142d188a10a86343462e8587111e23ac9d794bb19e5317622d845f18e61b349124b6596ca06142d1839d236a5c948db4b6594ca298c35386ab16c9238e36288e29833169499d4bc7a346342a5b2d73b19e51bb63be86ed0ef52bce3889334945f13bc2d889ac907f1b3426546ed8e222f7c3878cf30d56465c639459d87822c2a2a1d26b0f2a4934362871f19fe2dd49318ca08703173c27397fd287e0e0447986770f311126926923323010df6224842e85d70b7c38897e285d31c7c2ea8798830b468c673883f145e28c42a18cb305d216d41be9151030205f491791a319ce324c579818505d630621bec54309de32ca175c37d2f122f1cbdb8b6485d3150c65984ef030a30648d18ce705d22f1c1cf871105be31743558c930a8632cc23785dd0b3a05b49da8af285d30ba45178a310a8632cc0be8181245e468c6738cdd19250ba62a18cb309de150c65982e908e61bb2174c5431966373c8d18ce719260ba43cd8a2f14620bac376c5b10b350bae3b7869308ea1bb2174d1a319ce324c3978a2f1462150c65982e909de1dbc175859c9b9f150c6598dcf0a8632cc2d88c930a865c84659586b8e3a1e62b9cc6f70b221eaab90c9ad0dee61aab6fc2192909373e67385b73055150e2a198b499c3167cc154cd581d60b6a05cc4f324aa48e405c84a08a872bcc0c28c19077205cc649854318ba0e741be8bc705be1c449c1883f8d4633821bfc83f06fd150e0c28c19073a1694355845f3196223c0c28c1915e605cc2c3858931021b9437783b527050df61d6818518325adc6738cd5073a32cc1be8b6519c21efc2a18dcf0eda54aaae2c1352ab253a40dd4cd5ada64efc22785b5075a030409a9559037653a42b8955e86fb0eb4b5b8ce7145e28c4ae28cd5030a30641268173073a62941be460b8c16221c4739302a94b20640da5353ac6260bcb7951fd8bf217dc3324ce98d561694b9c4cdd89de55e2649c54319c1238e8fe88e30dce5292471d21b0dc247f22a1cce90d46061460c8543178e42bc1cf871111c2238c8ac8b650d7a1a8c0c28c1907766264926871f317e33722a1cce90d7a1a8c51882e5312a23a444c85430d624fe431e93530db1150e3518ce90ee61ed4c4a88e122b20b9435e83ad19aa1c3c0c28c19073a0eecc4c8dd11b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f52402c04d0096368419a8d4883d717dc2fc8de50ea6197a036c0f500da51ec6f187392d063772036c06d1b2e076411298d706ba61ec0f5406d80da0a3c11e88049ec7038c06d8ddb1a4a01448d8480581ea0b6a036c06d029222e46ba406d9ec601b4112804d100a09cc68b80370faa1f2c3f187dd040e4d6e00780ae900b01346cb95f503b24d6a036c2250bee17e421892e731be352403680691bc637dc21c8dd9095612bc6f08d250396033c40287eeb1c3376c21a8dd8b1bf17dc2fc843131964b9c6f158cb8862632c21c98ddabba3762c6dc70304e20c8469c411b81fe046ac6bc2f71a72365c18298daa8f71cdc2fb85f90cbd3d8e11298d71b2e07647b18d751036635c6cb81d928f654ccc6dc3011a76067c6e058d7b1ae36b407083db1aea345cc6cc1a31b81635e1aa870304e234e41908d7502be22e2966c041259963560208cfaace71bd4b39875ab1a7190431f8542a4571b6491598c6ad5f1bd42fb85f92d5e1d6ac58d8b1132d63466a281bd1a41633e02085fd0bf602840838034a7bf05cc2e385a327bd63363aa87b8a4b3038492c55cd8bee17ecae64da59b4a383a85bc6a70e1e42dc9d758cb887e11146ee4df18d0645f26d2cda50c3e37c2c64c48124b162fe7078de50c063672c5ad4e31b15629668b847f1bb562561ad92e4b10b0e6c61b4b9187420e745c8584b8bee17e4123984ab10756cc20a58818e02145ac25c4530cc960867028ceaaffb1a5434182869a831a543418d40af1308ec10e576d846e478ab92c2c107a55c861d68320ae3b083c124568989221052b03c7010a3157762fc85fb0a7610baae2c6ab0b4e1df2979d2f32605235637a87030bf217f41a688d52951538eaee8d60a59b06740c4932aa3bb0674b0451d78b42333a73cc7210c45381670285a32599381665b85a718a9341e1208ce719e311642514b7d8bfa17ec683477f81ce023a185c2df073e0c2a05fcd9b017e39e46dd8e04817f2df43bf8e0f19e24c9c3bf85f7017e33c41b18a51149e475c2bb9178a3af291c6c740bf99e236dc6ce83630d2617dc34185f90bf618fc3018a6114be3794228850b082a45e491080be96fb2df473c8dbb1b3638160ea8d8e9b9b11342604dbf8476478a6ddc5f70bf2356604394e299e317e46784d07930a490267dc193025606a49954cf199e2191c31f8d0699e317dc2fc8cf119f52f7636a8db296fb1bd48d18dcd16fa468c3db8bdd1ab2364c0208105245e1a543418dbb016e067c1454dbba3461edc6c74d598dea1a5438186830bf217f41a694a911aa0a146a0c1a9050d2f7638183230bee17e47078d9d1b7635041828bdc96fb1bd438186fb0bee17e42fe8d5903fe47d4046834b069e468c6df810d028a4cc470287b7232a0f4c7078dbb1b4a37c41478b7c9c0b1bd46e64dbf8086364c91780b70086364c91785fd0bee356437a870323ea0d2c0ff8d392c1236fc99580d51c092df65ee835b0c3e2df2702c68b0d261c0c34191d707a537363dd875a9b7f1c0c37a834b070a0284ae283d29ab3010c6c98703075a0c846df823d04e6468c6ac81051b9a4cac0c487bb1b1d37360758dc705b5356637a86950e061a0c2fc85fd1ab1371e37a8703055e0aac1a54dbf8e060eb419086950d060a240ce8d519ada35a41ed8d649017362cb038d648eff29bc3bf8c3314e21a2c34987030d06475a3bfc5f70bf21bd43bf8d9b1aa2197c73c875d08b2198c4058d8e9b37468c3dd4d59a3ba52a26a8c5f719ee17e468186f52d111dfeb9085f719ee17e4681877f1aa237345f14d51ae42468c68782f70efe5824aef8a7114de1c0434a87030bfa17ec45980b718ee00d46a8859f033235646cd81ab022e0dd41988dbe9b3717dc67b86a72e420bac1dc8b0e9aa3371c2d28cc902fa49023bfd71d2e4a0d8c6db8367234617dc67b8e0517c60b7cb92827706aa5c845388a6f0d261c04687877f1aa2067c0c688cf0b363324bb6973b1b36180c6ef573b8e024dc622885149aa30b7c1aa8a7114de17f42fd8d51130a3324bb68d829aa317dc67b86a70e261a4c38081b30b360464664976d26e11dfe353863d0e26167c0d3877f11ce20dc6a88d750a161eec9934e0597c6090c1aa8a7114de1c04b9d808f1c0a114c22c8513035a145a702d1a31a1e362c3498701034e0634702859b19925db62d18ce4ae770b2416c92e516f15c962fb8cf70bf2340c2a1864123465c92b8ec5f719ee17e4681971d2eda197c2a186412e755db6b8e83631b6e17dc67b8be30e265c845388a6f0d261c0434a87030d0617f42fd91a3050e343c0d780c1032e02dc0d4859b18ee00d466484f9194a2c3c2e89350ae771a4c38086950d065cecaef91a3050e343c0d780c1032e38142cd8c770b4a3322b9dc36307625c963db97d6ae3b5c842fb8cf70bf2340cb8e8dcd86c6150c320865f1b995c861ce96d8ae3b1a5434195df05095b668d18d0ead5f1d7422c92e6ac1b0434b0656898eb6150c3208e0eace71bd42fb85f90cbe08ec3ae965d88b2198aae2c68b0d2a083c160558f8bee51aaa4ec45723f92f765f38bd50c822f72944c4552511526e340965ca8d713b4a2c543b8d62194c30b5371a8d61dfa9b1c56f0eb148ce2e38586a4630e743be518bae4e462a8dbc4e72935373e35587090c8a567499d4c2b8d025a2243bc8771351) (q (ReplayFast.packedGroup 6 0x35144148d6902a208cc3ec4829866a358c14d83311ae1129621c882900921c042ac95710a2a35a4af28d61045a59e46a28331066a35c42528d629b83105c061868b0d2613342624db9818616ec6d04db7a73e36b638085f70bf64dc420a4da18d2617dc34185fb093e105403c973b1a9f04ac96648718d4e1c3c92847eb81be030c34586930bf24a1426384d90a8e21c4c6887ea97bb383c5ee8dfc8a3f17dc2fd844f2d11117622e8d4f0a3e14846a54d4f9bd614946a74d9782b220626bac7010bee17ec22998829ab71a4c34584c69a93112caee4d3b98a62fdc0b98acc9a4b014c02b8552941b283451485a314b9345e3808512900b0144a00437d8c3e1f32004c0091a7604d41be9609033e35d21bec0091a7606746ba41eb826a582208cc051319d01b62fc85fb06f901ae3f18d94801300240358db9023208bc1158dad31b6365a004cdb71bb601ac6dc81510012352407f81eb1a2e201408f806d01ca23546d6480580d636e418283031b2e09f46e041eb8012352407f8db71bb601ac6dc81510bee038c036811f05ee0c146cb91f5295101b607f804b1bb601ac6dc8151007217e42fd87f50ff620048fb8431086a3764217851d028100266db8ddb00d636e40a8803923aa07ac3fd806d0012349402487d5103a20146cb83052bfa047a402cdb71bb601b401c91d500d636e40a880091a4a01243ea87e303d61fec02981190e0617f42fd80431b420bdc190811f01fa040401a8d5b0136345c40286289b4301ac08c98db1b5a01246dc8151007217dc8fa95d91b42573c6f140099b6e376c03681eb0ff64754029806b1b72054401c85f71b8e36b40048d97008658346ad8101023e0bdc18191f52bb237046d08de304fa51ec68b87e3095900260f587fb1b6e376c03691d500d636e40a88039060a047c00480132555371e0358db90232636c6cb96291ab6371caff406d80d636e40a880d901ca037c0718dad1a4a345c6ba806d0132368415580d683d736dc6ed88211bba039406f81eb1b5a34946d092b3846e378615591e29bbb36dc6ed91d500d636e40a880390dea47dc027804d009237646d08d251bc20234225844d23c637746f1875f05561ce46d686d50a85378601c8db71bb647540358db902a247dc0248d25009e376400485f90bf610bcaee84bd0a3a37746f085e7259d47562188441086a63746ee4db780d6046438197211aea01ac07b8db711aa37de0ac81d49b6f36dc6ad810100d636e40a88df7023e1fec3f38dad23aa12b468b51d59b5a01ac6dc81a307b637026fbcdb71ab601ac6dc8df702a2046401c86f50e021c0c37d85f7060a0c0c6cb8dc10086636caec802523ea09f46d68de31b42345c070804d1b2a1f943ec94b931963764257932e9b6f36dc6ba4df78bee17e410f82331bc6379622b866280d735d40358db782321c046db40cf855e4da2035c06b0fc6356c0678d17095a61ec6d644ad81c23652067cd5b1aea033cc6c810100d61fdc08f82f7060e577c6cb40cf82ca033c079803f00d620740a9814b1bba352422a91cd2566368411f84ad1b2d033e0678d749ba711fc05a40cf80d620740678da103d61f8c08c87011ba6345c6efc1a50a31374e0568d95016a356cc52818f1bbd373604980ae900b62940cd8dde895b068cafd8dc083d7376c07280e31b5a345c6ba81a304e63704afd8d96819f07ac6ed823923c6033c07280df1b5a0aac69241eb886207aa067c0cf066a35240a5823923c60cbc40280390d161a548fb88072bea638416196991ae9033e11c91e3051e0cbc6e983351a9212b440387f11b9a36b41558d250392033a6e6c32f1ba617dc1148d9723ea0c6c1eb8dc0895b0cbc6e983351a9208e48f1868b0d2a57d4b008dad0586073411482311bc235d46cb8de301d212f40218dd923aa12b46ee406b82321c04401806b066a0cbc6a48dd32c0206fc6ba8d5b1b6f063c28c4781848e1d5ca4e41eb8bee17e46ed84411bee37743ab965880d7368441386f50d16521c198806b0f0237940f58de3044e373410381d91b2e36dcc274f6381c61f526e6cdd30dea1a2c3c083bf017d07ae3458de50d2617dc2fc87530f623734b2c406b8662374c41387010e061bec2fb85f90bf607ac03581531aea377415b96251bb200a47b18de30eae1164b2c4f63894a187c692820d01d2546a0f5c3311ba6209c01c81eb1ec6378cc65947b2a6a07646cb80432bbe0c6c1c98dc131ae349406e80db31bd635e02985f92c1a356c1b898d70f9954d6a9a820b1a4a635e30f84bd1bb13d8ec6b83311ba6056c029804d104e091cc718d9703b254d41038d25051e0a4c06b8dad00360264b328d1708623d8c3ea58e3848e010c6db808f293a10c46ed87d501c60394c6fcd1704e636b20f5c22703d6378ac6bc5f70bf2021cc6b822726c2378ac6bc0d9010e0cc46e9804d104e17dc2fc87d53196378cb2c8db70eae365c6ee81d9088254d46ed80ed1a49521e6d0804d104e200c01c86f50e061bec2fc8d49029603fc0a0851d30f636b411198e131ae021c06c98df26621f546928dd9052a1064a4358e1829603fc0a0851d0dea1c0c37d85f9011605a49988ddd095a3762c6fc6f50e061bec2fc808701b203b499898e10fa9635e0ea8d74b0f7527c6ba55f584860cbc8f183350556374c6a48d2503925802a3dc04d044e) (ReplayFast.packedGroup 6 0x351494995d9029e087c11d82451ac2358c6b2803b03b20394a9341198bf617dc059850f1afe114c20a84770bf2147c25787b11bb2344c3318d791ad2359410f804f086e055492c40b380a204cc22780ed08220464bee850f1b1602cc6b441198232358409984112566358c0ec85f9095e52046c58d79087203b428f95cd0d261c0438185153086121c19184b31786361c2ca81b3176e02842e182088823147c32841339b1604646b0822d0076014402286950d0635ec22181330a1e35fc2088d651016039439c96791a8a04149178099050d1ce6072850f1afe014402288750a22360c2f4812b09ba48bc23f80991a2510460998d7b00a201142fe85fb0822038c6898099006a041446a813300a217ec2fe80451af610440718d13013200d40828d450a1e35fc2888d830bd24acc07586f50e0217e412191e9088e35e4a4085530a46323a208c1191ac24acc6b181d901d604cc2878d7f1b1635ec221822d0076014402285fd0bf610446898099006a04146a2814f2a4d10466b1804d0a1e35fc6c58d7b08863584116803b082247dc44287391ad214441ff85e91b051ce66c58d611ac600ec20881d9048647a422396211af110462878d7f02aa35a412191e9088e5204208850f1afe17e42888d8308fe17a462c41339b1635ec2218d310266344c07187390efe05440a98d69308635fa3bfc1191ac24acc6b181d9009a362c116803b0faa1fdc3bf86251aa91dfe9598d6301d60284a9347398266194608c97fc826734c46bd8051008a17dc2fe85fb01ce026401a80fd026605240a8814b02a635a46a28d7f08a2142cc218755082a360c6b2880b1a7e17942bd85371b0d04ce02885fb0bfa011404c803501fa34c46bd8d8b02323584116813301ca35949598d6303b23c246988d61060e09dc6b641339b1604646b0822d1af6110c09980510bf617f40228099006a03f43ed8d30892f1c0428a41338e0217dc2fd804f009635e46a284472bba620a08ccd8b00a2011434985f70d0617e42fe85fb026635ec22184971ad208cc6ae81191a62636c6d6803902a23594405849f01ca039c04c803501fa1ce46bf86510e6e1f6c52a98d3148119462288d7b1aca03944058d8b088601142fc877f0ade15e4942808f1af208d402794810ca11ce66b48d8b0dea156439c875f0efd04666ae84971ad2362c09986f50a1e04646bf875f0e721dfc1398271036d35766c584971ad204cc37a850b1afe1d7c39c877f0a22636a3bfc80b0a85125e6c581331af6110c2fb85fb047e577caf282f7063634c401c877f1afe054c6ae8db7092e09cc20a8d65088e581407282311af2013cc204db78072110c34a86831a260a2407194e728f637846b14d5d8d2636da3bfc051008a1a4c2fb86830bf611442858169082a1dfc24f413380a2011438085f70bf6113cae680ed082a357411f95df011e05a40994d5d9ad208cc2578d790872013c2fb85fb089e105423b851f1a2602cc2878d3131b6054492c8d64816717dc2fd844f082a11dc28f8d132b9a360c3808d7f0a2a04646aa809501661f9444183ff0bc612cc6c3445d894a11746c74d4b848e47a23c0c51f089e37646898d6501c217dc2fd841508ee143c3c08d311ad2054405a87e50ff2048c17b95d9090d34fe23b8d7b1b16110c2fc80e509ba21d43fc811d210a05240a88d45011e35a4aee82392902336a696c4151a571a4c34180f72b791176004845d2ac21a0c285850f1b5a1a4c24f8d1981de5a0a22ec00908ba1eac38095cd255614523d5c4530f551176004845d1a5a2c2e074987d0f571a4c38085f70d0617ec20a94790b76346222ec6f50e0234b425984af0a9a17e40049285089e1c04ae68515214217dc2fd8415264e4d0c0ab8e0708ba1eac64381850b46329a3d5c6f50d161eac004844f214213342fb8b0b1c06178c7054d238bf2014402a8d271a5634a4691861f141934f62d892409a33067424f4cfb829652f23f5c19f03d512960618009008a1c042fb85fb094a34646bc8057088e105423b87eb2b9a147c2558d131b0e5a440e58d452bba51e49ec8cfb2c111fae2fb85fb088e105423b85f9250a015c061868b0d261c046bd84c72ba2151c6bf8d45088234f424b95b31b063ac42f487eb1aa934f623b86930d06344c24f86290a221f94b548d309a3300242fb85fb1a7e113c28f841508ee377468c80f71a7a37dc6a54d3d8c521f943fc9537210a35740c48d3c9bbb113c28f80f72b9a030c0228ddd1b73015c37a87010e061bec995812b0a2a57749974d3f8012030c6d08d3f034a03046d64d3f8186353469e8d3f01be17dc2fd8d19012636e420a8dad08a237ac0a9818f1aba51843124dc18fce02ba6a6c68b0d261c042fb85fb088e131c20a95d128f134fe061868b0d261c042fb85f90bf637a42239285098e1054ae8854708ee35346d08d3f2b66421468d87fb0fce18a2252c0091b824b342524da1833a06846d052cda59a1a4c20b868b01861312966c7012b9a03dc95596830a294aae07b925182be07528eac1592abd378e0a598329bbb1c040ea81891bb7059c28a4dd98bee17e49734dc781ee46ea414c4372c1d12962fb85f90bf635ec22795cd0a3e10546898477006e024c06d80b10fca1f8495d80cd051e12946df8d63052a4b9c6b244a58ff201246c58439094a35fc2878d31210a))) (q (ReplayFast.packedGroup 6 0x1784bba89bf030e483a48ac99b123e01f403d8041008a358c28d8d7f09de13b448c89150b86075449285bd126d35fe02080450a2e358e6b1807d010215ec6bcc3d12d4135d62ae871b0e7d16be27785af0a3135c62de85189adb15ec2de851a8fa71f4c9a24d63ae161704695899b123201140209611122a01f403d891f03aa249449b87b311c924964cd8043008a168c6b193af278624926b1c5a309ce266c4709271263a1614488816d0b765d426b0c6a30ef93576268889e9aab13449714d4fa43219f4c554d4d838a06f47ab499f9d56070473d499b933e266c4728d3f8b7a1efa69ecfd5060e402a4cfc99f2e15269e3828518933f0104022851b25fa266c4cf807d010215ec00e801b0bb6061cba8499f80fa01040228081133e146c4d394191a5b177c2bd49a7808201144d1c6f70a31267e1e782ed281d266e03e87231336481c1e7801d008a0104b088147133e146c28c87550e0a0d324cfd45113370114020961100fa01ec0ea88e50f6634b44cf89a7137626cc2e586a325c200fc00e801b008a061c4d192f90b461df447088eb24e21f3c9a285ef133613342dd849a9a5b01140209611003a006c69581871a5934c67ce87a31f4d34b61dc807d00f6075400e8147008200fc022970b07a238d4779902b1e96348c0a580ff097a12cc8169685205d34ae022804125c1348e7ce946d1e9534860b9898f931e161268bc6b7050d335638495a48193024c06d94f7019132669b28742976f4e3c28b4b0b8e6a0b94b09486990d217049a74a55860a1cf2520c3b111a922161d98a4090d321a404785c12e16221450e89190b9a280a46ac2e52f3d2216434808f110a2352520c2530d6a4bea46ac5c12e1624fc2e38a36910b174c2e2891e90d31704b85805100ae21a48d7846f144259b42e38a3890ff015402987050dee0d4a43ac05500a21a6c34782c690d3015c02880530b8246bc2378cdd10d217542e989e890d3245c2e7891a900b08ec22694e08ca3111cc0b462b855608dc66a4557aa6652fcb14412987820ee459e41178a061c1a04bc3051e3101b6a2187cc802700241fb8701002601b46a281a5033a1462036c013022e06740368d7b01be18aa036c013022e067432882731ac206446aa81030e061a540d483951ada1a0c0d5878d1b06016400483f70bf2147cc5a81291a42634404b806d1af20fa4402855710d2358ca4081d90f9a0e7cab94869807e17f42fd8055016e00d2402cd5531a217dc57f406d80ca01b4255851d298a361a2abc12b022d04a62fb827300120fdc0ce851f316a1c0c0c8869503520e546b6868303561e342fc92b30aae12bca4081290f9a2f341cf8cee8ca3004c08b819d1aca0374315cd210256155a08bc01300120fdc38081170332146208bc781002600fc03280d900120fdc3808703022e155c3158d311a4203fc06f80dd1af6359422a82730a3e19446b098b51ac61ce40d78d6d060e047ca5f96148e7300241fb96068c571c04009800907ee377a2abc03f0bfa17ec402401380120fdc380873901c2155c0098c271ac9004e2ab873901b600241fb870100264acc6138d208027235443a851f0aae576c036806500d2019c06c800910fe46ec6bf8d63290235e41f48523084218ac43480132c3d21fe46a80d9237635122abc55710eb1ce40718d7b01b246ec39c80e301c223546d7483b9a7204d4c6d455781b25a0c2ab477f82ce1dfa2abc73901c2036c6908d65096612bc28f92b32902362c6bc80511a8a115406c800907ee1bd438085f70bf2361c2ab8525193227c4a71926d047a636c0b19288901700241fb8d168f63148408181c110fd1eaeb4185508f0300241fb98808e731ce4689878100120fdc38081670a2d1e06689877f81b2075239ccd1301b24942328c05524da235228fc4571bb11446a2f96a2894b10e48fb40cf81d6033a24bc1010fb5121e123929288bb1a2c34a85f90bfa08e410e91cd065e03e49c444118a461592104c44109b24a8c2b241338d2a0a1a08cc04f009a368a059c83b06b90026059811900125a6c099819f033a1c049ec960882675a6c24b412d8f0a1efa004c0b3001257342858b0b0231049e04596988233046405984a500121a2c3498127025a57346a684c4825b049c09687011bb504b609681d4824f0684093412d8bee17ec0438d2c824f01143418da1033e062469e819d089e1e346a78db91a4504660598119024e4a2c6a74127801202cc09384530bee17ec20a870128f1049e22985fb0bee105428581671a56075208cc0b301d25a0c00480b30f56117400484530bee04b437a87010e0617e4ae684af0cc6197c259823b0ea2153428a8157069d02ce22e84a500121c0469080b308a604646ec812d024e57343c08514825b1d4cc254127801211742528d21023234c46b481511af600e42fb85fb0166114c20a84771aca0394117812723fa1d446bf8d750882344c0968d612bb20bdc0998d63009a1f543f187f7295504ce6b48d651b7e0aec1ec8d70825b1a543419748824f35a46bd8d3102a217ec2fb8453082a014402286930d0617f411d82411ac6358424381271afe142c24f8099006a03f408f96230ff9049e0268d6501ca34c401c844129fd04662fb85fb0166114c20a8051008a1a4c34185fd0a1e14446bf81191af6127c22080e7013200d40828127025a) (q (ReplayFast.packedGroup 6 0x11e614887930b3e2784bef93af0e2216ec02289cd278a25d2148c04513ce27d414888e927c64cf448f898d278a2912148c07b0102278423b84e3007e279c26887730f1e27d43da8e6b008a447423c804320fa37ec35e87930b3e27ac3518765003a226445486d70db618f43018619148a256c148896693eb279c4f086bd0f26167c4f5986309a21a8c00e8041008a58444a892eb12f21c44c2a49eb89a21a8c47b88f3113249fc36d877d05920e64b8649e793c21af43c78041008a279c649961113d61aa46958a0293cf00744ab87930b3e278438b87092fa65f7a3c9c79313fd27162d384d122711e4e4e28041008a146c2ac89e12c221464277879313ea61844f58d5d13cd27d647c921f0f9e551450149c593c21a8c020804513ea27244ff96110a32270c38284ef30c6271447995af0b4649fc388877d12ea0e64bcf49f5808a00fc1fcc46507f127864fa85430e121c5c00e89610d8a27ec3c78043008a28ac99e8a3b11c218f48ac86190f2228fc2e489e093eb00744b086c513f60104022961113ea1aa46958a10943b1c7c2e495ac93f723540208043008a274c4c48da90d6e28fc3538a1d13f61c5c38f85432c2227d250ec01d077e25824fdc711003a25843629433271626cc1cc825725f5238e12688e2931b1c24388898c91ab0eb446a49f1874e5c324edd2132fbd221651f888513a5273e8d691590b9a0f1ca49498391ee2264c08488580860114357861a8f0b1334c0845b98d7a1b622d7c7850f75007e0218045278500762dc85af008201144429611003a27ec38f801f11ee22644c18a3304a629a435e86a1139e18f431f8a1c939f00fc02186d70db213441648d1713b5260e00e804500864f0c525401f80fe01f403d808110d216bc3c886bd14d100762dc804500825844975801d139e1a8c4f8801f09de14642cf87770efa1c441cc898304a61ac497d401f808a16e40209611139e1a8c4f892eb003e0e6485a825325f61ac4958401f8ef21df4388897f0b4625ea00ec5b9008a0104b08801d0d4e27c49d793030b3e146c28c870509de282c00f8081085e0e642d7878f00f600fc02182532b865c3c97d84e30d026112505c729291a452c10d875729b60d3a4f8c07f00fa01ec04088690b5e23a4470889922b24a844f88a0b0d7a61d41da825324bd282e03f807d00f6020443485af13ea1c7c3ca83b5077624544d949f18b5e27c4c308a5293df168c50349cf808601149e18a3e927f012c6f1491f8e1e4cf23c9c79313d617144f347938b92173c50146a988be16949bb45b980fe02044f785ff0cd216e435489c913de1e4c38585af0e2e01f403d8041008a01fc0408869291a273c32092a111ea225439d86c30ab24c5c4e146a98d52247c31e89ef0f261904513807d00820114040851b127e15eca218a0a944f1e4c4f7891f0c8218f4354948d0b62282a4cdc04b2695247e4f785ff0b7216bc3c7807b00fe020433484e30f7a00fc0228e73224611f489e46a980fa02044f787930d52266c2bd85590e1616bc38b8a4f0e7623448ac891f24c6289a48fc5af2542174c48f4a4f8c7a1904a218a2693371c2c2d78041008a146c2cf845f0e2e145c272870509da27ac2e79377272a160c36088d1111e289c47c8795076a5b6a48ad40305da498c10d873324111aa62d789ef0f261714354891513351aa635486bd0c8e1344aa097da9337221453449158b5e17144f787930e161c5c2ff878f00fe020499a921f2aba4a8433489148f2716bc3c785b913de06144cd89d70bfe01ec021804500fe02042a1866909c61ed426887932279288e374928693df010c02289ef278629124f7c043008a27bc9e18a2293df010c02293c313dd28ee38b8041008a1c249f188e711c22254938873b0d86156428b84e509de13b4bfb89e6946f1344ace49ef947616e403f8081139a28dc332899b14961c249f188e7112a1b0c93189ee94831714bed4a3b8c7a28de02280430c32288c52285b9139a28dc4cd8a4a946f4f8c470915900fa01ec03f808110d216bc950948d14752876a468a5a93c318f43238641122b27d4a21953e8b7316ec4ff45af808601fc04089150b5e28744f08da90cd22edc53b85b9008636a4527870b00fe02043348a6f14ee29f46aa804100861ed4798908113fe167cbef88e7112a295451b49ff80fa0104022808113fd16e603e8041008a02042dc89fe943b2454537807f0b5e020450e97610cd229dc6aa8a41291a297c35d8bb7149e1c2c352803f0086094c35a828705920d6cac24a41922a265c5208a1c976f24542d78a770e32523452f4a378082011439d873d0ab20d5428b87053161287648a8a6f0b5e29dc53e87091aaa28dc50e845f0b4a306447388e1112a49c45db4d5580fa01ec021804500fe020431e86470c324a325dbc9150b5e29dc384807d00f60104022807f010221a42c184e50dd22eda51bc91514de16bc53b8a7d0e1201f403d807f010213bc6b197df11d61f3c51b88691aa9358e2d38a3693ff146cab38518933701f402080450102266c2768d6c933701040228d70927f01f402080450102146c8cd857a924b17cc95e45af922a0114020961113fe24fc51b85cb00fa01ec0ea85af1a5624662f087bb20c916be02280412c22245448c85af1439246648a8a37127e01f403d81d513fe172c00e801b0afa) (ReplayFast.packedGroup 6 0x13b426185c100a6081414c845f075221dc4f343a982e650e490c4299933a05ccbcd943927e2265a102c5a10b4627744ce878d0732222a101c003008e248c4e58a2d23362814028805713ea130c2e086bd04061b44b248875076a0814514871d0f32472c2768a350aa61ef43c342058e625d02101d19b140a01544ac8203249628a2101c3c90d4a117c2fa8bd111ee472cc048a35075226a2001c4ed0aa6119493d820500ae014426286c90d161ae44fa849907ee59248cd8047098617040018927126224a449993072ac9000e27685530a3a000c101896912ba5f6c9829564840713b42a9807900ee1994a1888f71156080c51e956514b1080ea1888f3230a48fc47b8899116222ac276855300a21c7414c8a09149245ac10142998d4218fc91a86d9052a3b62101d56528d626aa001c07900ee199402b805500a2014c50a89632a7e290c2ce83c90c8244b476c913721363e3446c843501be080c0a68002840b015c0288465098a1b244fa849907ee592402384c30b8208144918a2d12b228a41e48bd111ee22ac03a807300ee01e4276927b0aa64ab4ab28184840b015c0288465098a1b24b24919b008e08144eb8a0d0e3a13b493d855300ea01cc03b80790832168c50a8955140e0a6450b441992da29345368a7505330f24ab7420580a2015c4fa84650f0e1e3424f81a90f7a04ee276856f0a29011e02389e513fe1a3c9cf40c7a77e1782023c9ff0d92298453886d112e223f44a18a3900a2015c4fa84d10532466c50080470b4e29fc6cd9152808f015c02a804700a2014c7c29093224e3b4409c813b040a080c20c841b018e44aa14cc9ff14e21a9451c84d10d92298436889710d72014402b805514421d9c2d0845f2126449c768861f05325cb436b49ff817e250c51c805100ae27d426184c508b6119423789e50bc228842d089ff14fe280c53d93e311c249c4276921928b22702501c05700a61c9c2b7922693ff1e344a1807500e6008c010805100a60eac4fdc1871a1927d63408687098927c653693af148527ae0e48f508d5b1ab4be8455380ae014c2b787270aa5279e39a855293c301d403981d493af246c2d1893a93a70b945e349cd867a1c1a4e4c26b04fe270a2abc1d90aad270e25f84b90d3926feaf181d4937703a48dd49b382b65864a6c4997878e1ba4377943d0f29262617289889327006cb4f49898e6a56c2201c3e90866100a4bfc3e92ced1f2e01b80db0f9525eebe685e092f313b439392de92eb1dc417395b492df021c042866692d70d24a15834c92cb17348bb987492c31d2408a495788aa54124a9c43b088644624a8c039006e38524a6c71b0aba56524a4d1a316fd25163939362926f13449a285c324e2226cb634497845e054424b492da0720f6480c40bb8d6e096405d8286923f00eca324911831e06340868d972b76028485a919b030d241e0a7813e9203097c06a80aa91c719bc3be48d585060a240ee81fe910b49c48d691b28f27006c047926d048a1d6a040c01b01f246c4936875a80ff006c02992d480f700f423e843b26e9011634086910515006e46a801a8083307ca56403f8e220e7cbf3401f865e5c5200ec7112fbd006e00d801f14de0074483807b00fe0b6c00f801d12de238c53e94ad11c246b4b1889f1137d006e48388e3003a00fc442804112d62594480872312ae0e84a5688e124e246b400d96a12d2625444a985a3268a46cc4a687931291006e00e8041120e238c4b5890112ae0e8400d807b01ae1b340228081076a0f344a482df27be254c2ee96d31221010602082cf007d2216483803f00820b24471801d059e0d6c4b583a1295a23b43e889f112920074480804387720f7a01fc041059200fc021891f0506221448388e314d21c4400e8961007e010ca1988df0d3e1aac2cf828714c6274a48fc01d125a2582442c3a7136501f60e48f4480832214471801d12d624dc1de801b00f6035c03f82db120e01f4020804303aa3bb47fc8e9b23823f4c0e583051e8a0cc47fa4885920e2214a5688ed0fa20e8400e807b00fe0b6c03e8041008607547768fd3060a0f92442c90707421c4400e89611456247c442892d877a24b248fc01d00f601fc16d890700fa010402181d51dda0c147e9488587ba4bcc42798531109241e00f89970d9a247c483801b003a01ec06b8989128a0b3c03f82db00fa02044bf81d5201247043d185c70b9625ec4bc8a7917e2138a48fc01d128a241c1de807b13120b3c03f82db00fa07547fc485390a623b2471c01d00f601fc16d88e2922311bc27184c6812f025c86c83071e21007e00e807b00fe0b6c471801e85231a841df86c5253248a4926401f803e007403d804300fe0a4416d897520e10a461488a69059e244200fc29114d224441678975052229a4488801d00f60104021804500fe247c16d83bf1e1a4bac4c98307060a0f7400f88511496226435098a10b71247e4ba89c3052229cc03e807f2e1a247c4dd83a313260db41ad90aa9387007403d807f05b5263623f90c092eb1e3c3dd495b85be529a48fc7170732244414894a705be0eb44c94911803a0a448d1896a91c70eccb8640978602025a3c9c01d00f600fc021807f0d6e095c16d828688f30f14471429193c200740208045052211e447091590f2625344e49863138658444eb87172f4624423c9c5bb0f25)))) (q (q (ReplayFast.packedGroup 6 0x170439792a70ee61cdc3df4d378f922bbc527c5c11aba293c2e886c72b6e2acca8883b50d8e5c2c3978a8b1a6e2bc2527d511076a1b1cadb85f92e161cbc5278b4d17fa34dc6484d5d8b8235742e88d6c9aff13b42a64d71980a329c5a99765175d35b62fc970b149e358e8d18c949abb468c57a4d37849a0e7435f82cf0d464fb442288e930322a8e37398c68f931f2455185c10bf25c2c2e385c3149e34dc6aad1a315b534de2e385c30b825c2c36385f9149e2a1cadb8aaf1a6e2b5a551c5c10f92171c2e18ad50d9a56dc3e6970b151a1db45818d37160e619458297651546352e1d88df1131134de1db85a3073a2f423e4c7c90b8a171c5844d2b8e6a6122686d631235a21341cd83e0998b096451f4c93ad02024ca7b47c98f9217042e280bf051e293c2e18c2f8b8e2b72614d19d2d01307e8d18caa949f1ccc3649741249610b4a2182190476153437e89ff08e24e94265845701da023c051951326221abc334454da886492c11d8219085a1ccc3649741149e1534bf9814502ba275c53184ca8f93171c2e285c316122a549318adc844301343e4822097bf0e8cb66825705ce505c35881fd2e012f4635182cf10a61df25dbc0c12e1e4e7a5bed0490bd2411a53ec05101ce352a537c71114dd29de1ce83bb243623cc8c2927f14eb1dec373919e94e75fe4b244a6f807600e41cf97d494d30e9c85a445d87420e745c0401b80361172531c01b2511297e00d94c694b7006c5be428d80360a3252ac01b2315294e00d914e949f006c9f54a4b80366132524c01b2445291600d94ba9487006cb7442638036098a51fc01b2e4d28ee00d97c28b33006c2cc4a338036532a518c01b29c928ae00d926c930b006c4c24a27803646c2508c01b1d9914be00d852e941b006c9d54a0980364ea232dc01b0cb5281e00d946e93ff006c99649fb80364cba4f8c01b22f1279e00d92d0919f006c46749d78036495a4e9c01b247126fe00d9254932f006c877498d803647324c5c01b238d00d600d8034811f006c047496392c625a4864847d218525a6240898c92c73944727847b1c99257e0a6859c92bb1db4bd4495b80364eac38293a9071e05b41da93f2928f0b14b1d4943803662da49bd889318d19fe00d84550cfd249e75781c91eb504f60a6813c92471aacc2a491582ca26fa01fc2df007d20a6027882885d70e7c17543818e3e0e02480c5c518511bc638786f08d5b1a8435648fd8b4224da185c7110615237e2fe8cc491b3052ca92487f8202580a41fc4332d8114fe238890089ef0f2c48a4221844214fa275c4eb17bd109e27b8426903f177441f44f985e213e23e0c3c32e791bc63b186f08f331d9ca0346ad8d764a62332c70b2b1517d638888de8b671c2caaa40a98d2602a22cec03d103d154e02a8d3680f71714ad540118036116412292b6801711f400587e50162001c008807a883740e483281cf1d5d0d4e93f918505be552c338837885330f44367941e840b006cb6683a3026a05fc8d281f524a902e635884131b5207a40fb830f306a006c20980b884071c7cb4a40c78d2a0e5a023c35306960444b6e400380a2015c26185c113ea011c00185e108de1314b24868b0d92080c0638a2d12c654fc1e48bd111e649fc1028a6d0766564a102c20505321c24388854313a6262a14cc77313e24cf493d89d4840b169c9df89d4818f011c001805700a2130c2f0820308de131436486b90d2259244fa807500e601dc03c80c7040a27b44ac8a290f8223dc47988ab113249fc14c8a350d461de41cc841b255a18fc30385b903d2481220dc6a3083626a4bdb956d13010a664f687c111ee22ac38f8553144a1ab485d89810732256c14c4553a1660fdc277969d0f1a064c28c420580ae014426180030bc24efc028805713ea011c26180030bc211bcb2484c50d72080c06382050b824a8447b88f324fe154c8c288992d3a05b427781830b3a26f443b878d032614522cec3c70b662774352859c8b671e34be8839906f6469c16f89468b3b25b44ee84d12ec5154e38e86a3267a4efcb4e81833132267220dc18322a9081602380c70006015c02884c30bc211bc26286c913e6618c479927f040a297499e93bf13a10816023805700a2130c00185e108de131436489f330c623dc44c964912be62b410289d0818f011c001805700a2130c2f0846f098a1a2c348964913ea031c4ac841b146a1c243888a3113a6260220dc6e70dc21e341cc94a70533608c4d440c780ae014426185c1008e000c2f0820308de592406386e1250e23e43e786e705321c4420d894f12ee13bcb4e935d02da30bc4ce441b89a2169c2f7429985324ef44b64299a77a1b9c370969d02da060c61789bc818f015c02884c30006031a102c05700a2130c00185e108de27d424f96490b665e2c0cb83d310fe166a101c923122e015c028846f1262618c47b9649120a2264c5693bf1225000e8cd800304060814489891b0b4201d4039893103aa134482842058406000c8cd804700a2015c4fa84c30b8208144e384ed0aa6285c14c85a72346286214cc07500e6008c010805100a6106c50c829913f5106e38b8709272e17bc2688a14840b080c001804700a2015c4fa84ed0aa6081420d829900ea01cc0ea87b920c1106e2d085a30532277220ccf8f037a3b6a14cc3ab0f190816028805713ea) (q (ReplayFast.packedGroup 6 0xbe403d871f17263b645d2407b85f22bcc6f884ed0b7616c42cf807b174a2e542e48bb930c613448bb407b89da299c6f88af305f2171417d955d00f62eaa17dc4e50b3e4e5447085bb12ee2e74351877d0732256c22e407b89ca299c579807b0e1e16c42dd8dad1be20be417d86a92aba1b043628bcf164a464c1c442fb97762e7caae854285f3299c5798dad0b6216f494884ed0e0a13942dd859f0e220be47688ecd190e31442e486ab267a502447388e1076a45643c886730d8a23345ad82df281e303a17cca6715e616c42de929109fe13b437b84e50b760be417d871d0e3e0bfc2e28b35187e2d3461e42ff99062d3464042fb8e22167c03d82fb0b920bf4627933d11ce23848ac92a10f2219cc36288cd05be2d5c65c919316b10bf64ed986285f71c4403d8c39267a23846429159250e173456842f995e6299c2cf93af11c2456417c986311d2226435384ff09da1bdc2dd85bd0b620bec61c84d11ca10bee2dd84e509da2bcc533859f275e2384938915905f2618c35e97f72dc22b0217cca670b3e2bcc9d788e124e237c42d885bd252213fc28284ed0a0e1bdc27285bb05f21c7c64297f718810be62cf93af11c245642ff871100f61bc416f82f90ebe0d5464685c925420c443c886b90d8a2d5c31a91f50bc20bf417d82ff1e2d0bf678282fd20e90c462cf93af11c245642e492a10d4e1c44a0486f105be01ec4738797106e0e640d3819b17860c4450e86b90d8a2d5c31984170a56428c0df85e11f4d2d5e5ab94510f9932367018bfa97870bfc78086031de90be62cf86f1275e23a445588e70d4e1c4431e92d717860bfc17c8c8d034e3c0c3a98eee991b3c6c3a98f0e95e737c45338dad0b6216f427f84ed0dee13942dd8af303092f0e9b68924969b194c7264af3a522323457987bb0eb218f43298b4d191e2ecc5e18f11172d323e2cf871107421decc5c88e7196232bcb8c804105be2d54a288c08969b167c5d38c91191e1af4020871d14ee2d32646c59f275e23849388c8d187631fc22f8deb0b052d365a6945117f932362cf93af11c24564387871f0de25e54c5c8b551766514416f8c0895e72f046468cad18ae52645794df19b5a13fc2de8df11eaf3c240c24f118d821aa2784c7bb284d3b662e28b349be3299c6d68df10a0e382a768c6e10e3e321c766c5c51da137c628284ed09ca16ec2d8859f278a3b342e28df10e1e3b469ce95af166a310a6f8c5b10b7614149e28df09d9b321c6288cbb0e3e1724355870f28120f045734df19976319c48083c115f92966ba08a5894cf16f42dd84ed0b62139437b84ff1b5a37c47588a67188a1c7c63a859f18a61af49bb866f272a22f463c8ecd168e31d43dd93932de53b362cf8c5318ea1af446594511a753ac62e485c51911299e2d885bd0b76139437b84ed09fe36b46f8859f1d624d04447927111f2299c44d92a1076a3b3437b870525ea618c362953f16ee086c0234ecda4d2328a758cc891996331c38f86a509a24a1c47b88991ca3604431e8e4d8f761d62705c3ad285937c62cf8c95196a317c22f93770d7a338a6d6c5b10b7a37c42dd84e50e0a13b46d68e4f0b3e382c47988f9247e1f3c9cc8e4c9c9f17242e78cb49c9b32d49878c5e9c171c5c2cf8e0b196a173c97a87950d8a0ed45b3940f18365e6c57a4e0b8e2e167c2e487910f2a1b141da8e0b16ba503c60883c715d1382e38b85c90aba4e5444d85ec9b5b167c6448c45192a5fdc44788f914ce36b41da86c516a6503c602979b15b537c638b85b109da16ec6f88e0b18fe30e49f188e122b2380c5fd839d139e2b42705c7170e0a16ec2d8859f1ca2382cbca8b551c9e503c1da8e4c9ca31c24479927f26765f7c6274e4f8b3e382c38b85b118120eec726d7910f29382e38487170aba17249cb85ec9c072b44bd19451169537ee1d694149be31c242cf91b709da1c5c272807b276237ae2e98ad29bc7601c28a4de18776486c8c3945c9bbf15bc0c24ddd8e6a1ccc9424ddb812a05da6ecc243047e0a0a6dfc0ff2c0536e606d8d949b6f00dc07091f69b5f012c00a8437269136b638b85c50f210d4e1cf83529b5313d42ec854c9b475a840a34da18bee1c1a6c3c3a90b8a4e426b6c19b032604ea6aec5c507521e54935888f28512d8e29b81568753171447c87950b8a23e4935871f0dd6171447c987516c62d843c7953f108e19dc3628d5d0752168427b92631a96328c620837907325ada1d4c5c50cea357447c8b6130ea1e3ca9f86c50e3e13dc1d48d4a9abb171447c8b6130ea1e3ca9f86c50cee1c7c37585f9108e2d3c547919928d6352a5b1c8f911d617142d18b62875317141d48d5c9a6f1c9432b930896e71bbc1bd4a678b7a167c2e288f930ea23ac5338b730f2a49ac370866b0d8a1ddc5bb926319452dce2e288f9289d299e2e288f924d6167c47c88eb0b8a19ac5b98a670f292dce2e288f90f2a171447c8b61160e19dc42386eb23322dcc69b4d5d951e498c56b4d4b99b62cda69bd8751861336e9318c0096e751445b94b618d8261aa527cd5d1a6e1f2452785c12e161db466f8b6119b61b34adb8aef0f9a1744bb28c8f1a962f0a6aecd370f92293c2e08cdf30ca061269bc7c9149e170469b85d11aba1cbcb858c8f16c2336c0c286cd2c661a8cadb83b50f9a0e74a198bd11786167c09a813a9abb) (ReplayFast.packedGroup 6 0x454e225853b02ba15ea6e5c7510eaa36341198d6a9aef142c6bb4dc58ea21ed26e1c6970d1a13023d5d16b0f561dbc3b68c191c191eae3d5915322ba454c3d5876d0ed61ee46e18dcb033e04ea6e1d153034e370c2b78dc4a2a745ac3d59153034a455445c83990d321a14144516b8eda1dac3dd4dcb9b9617946e4515daf1a454e8a98e08a2ab1bf4379815902ce15428a9c5e51c1937d6b4d84c68f5737d43b7876d0d2e1a3426380e915a237dc37e86f30f55453e23d962a883b10ec20e512d8eda1dbc2f0434788760d1a895ce6f223e3f2c04a834787d20d1a88ec3452239449e34186930939447619e81169b0336242f38d80a1175af43f9883ea10f4aecb404e99809a012474c5083a10e420c11882232115420e8439083044e42a2843c225046608bc843508da11a088c8555119844e08cc7f44ff19fe2089480b50ef81260d1a864c69d0b264e9a861c15d05194306119974e99331c241d0835b193258ba85dc45f2e21353669181c3037e39ea4e6c5311399267e85d8d4d133d42ee7448f3303963e9a850c14b1dd9424ec2380aea0eb05443ed5049837a428a732d04920ea39bc23d8e64a0eb11f423f911ea09344747358481227140ae3d98fcf8b7a60aa7dbc43b00153eb62d0940a9f2b18f4bb84f85881600d27abc44f09c53c5e1fa80349e2305cc93891ad27ae4572787c6452b413c262fc87332aed3c160b280f713253bfe1298ee78bee1ac434e4a638b4218a20f8c05114c5019e46c87fb0fce20840f981f100ce4d6a76cc44f2a093b4638285129d9b1a3434b84c49ca31a4c34584c49c9b00a406b4e47807257ba70cc8590fd10ab60ed82ad00aa114c30897f113a60fb2701d52d2b4d37c63b197bc9bd70ee490c81732e5d080e16f839b0e22080a6d6c89530d134361db8d0c9a6f05447704d0f9f6e3b9c1828fac980f301c2e18c1299b311042b54c9b81d6023a64bcc971c3603847854c9781c6039470c4c8f9d2e3d048f28f9498332b4460c8af7192e174465b4c8d8d0218ea641ce1501c63be2640c05300aa0d22638c63f18b130fe8c39874985f015411d808e984b46acc3a4ba5984a17142e48ba4984b2ecc2e78ba697632f2c5df85c31761306660c979915bd30662e997be95bb3ed47e486d51f9d2b4656885cd0b96171c6454ad195a22bac2e18adc95a317242e28ad0978700f401d80371c8d0ae615c84a90d392dfe22f85a10b0d1dd633786e50eea160a5abc63d169b1c5cc344b358b9a61d2592c47308ea00d2579d4d528b9299e16f839b06f121062f788410ef924660c790088ce70d8cc1d466d87ee00221c4c9e514e2134451c4309881215dc28b42ff91c248c2105c01704150bee04593ce85f30904123832280f716ec2de859f00f60bfc17c82fb0ce631f217dc2f906120bfc17d807b0b7a141427285bb0b3e19b41c485c312320e744ad8c6b275e23844428ace92332fe461287998e1e4cd21c4c59f0b7a16ec272850500f60bec17f830905f219b46308c1d19b20e74387838926a119b63368c61183a1aac1ce891911c2221457b466d8b864f143368b9112b519b65fc845d17461c4416f879885f316c403d859f0b7a4a4417d82ff199e0c246098cb70b763154355923111ce23848d6866d177e0e7427f85050a0e1c149e28cbf05f21ee4666855d075a4402336c895073a1c14272871105be58c4378866d2e322d7c65f83b519865b6c8c98ccc8f331e643bd49db8d4a1344c0f495b8d5655f49a2430985fe01ec2dd85bd0b62167c1848ceb1472318465b86ab15ee614444788eb12320e841028bca92331df4675430985fe01ec27687050b7616f42d889190b860c2463e89e50bc208148ca83a71746063c1d0902492330bfc03d84ed0e0a16f42d88ccf144224641d08205177d246657585e10b9646541d3818f20490c2617f807b09da141c37b87050b7a16c42cf85c3268a223c475891900a601540398a7f069e1aac9f18a7b0bc246ec1b18eff13324cd4184877c92330bfc9a2888d1132514403d85bd12322dfcc568d0e92330bfc9a2888f11d6170c35584ed0b7a16c42cf877d073228240c7891885ff01ec2d885bd09da13942dd8c471916325c65582ff17621c444ad888f11d6306217fc4ed00f616c464585bb188e16f46558c9709ca167c17f88e124e2256e617934085ff1aac2768a012462081460342fb85f613b403d85bb188e16c464585bd1956325c6178b3485f701ec2dd85bd0b621c6c17d8185199a31ec17f8d1085f701ec2dd85bd0b62167c17d8c7d199e19ce67593450b8649c444d92691a1d0bee370807b0b7616c417d8c610ce632da3e4c5bd0f7519ce99a83898ba22bda17dc72105f61b8403d84ff0dee16ec2de85b10b3e1eec3ae87590c7a0e2462a8a2119861aac69b877713e2332447484d10082226436b8b5f2eae0b6412986b901a60b021c4c7210b861d6431e875d166a27946388c771a6e01044f88b490da2086c188c0d305b2522217fc5c316690bee03d84ff09da16f42d882ff06220bec6458bbf0e363c2466643119796325c38d8f5685ff32ac5f4871b1e12344217dc5bd0b7613b427f807b05f62e8c623871b1e1231ea17dc07b09fe14142768507166a170c5d882fb19521c643e442fb85f64f1464d42fb8e0a0be6ba983630c7a491a03dc4ed0b7616c45338df115e6))) (q (q (ReplayFast.packedGroup 6 0x4d417b8f31020204843fd882110ba003403f913d01ca451c7c9866d047e0a34899843512fe24fc891822308a21042336d1091e620c9484086498e0a57ec6f18411931a425a03fc00d05ee04d424880af1e62001c1648add020204843fd885d10420ec407781a3034a355c0298411228e01fc324823f2d92430c228913312fe448a324d1091e62420426cd5fb066a425a03fc43100fd104624880af2279003617b8135092202bc798800705922b7408081210ffe21e41d880ef034606946ab816527b2146c3828325047e003426c913d228e450c8998f930bd2054c220841089b3355c1d881a527b2014c19a91aa815f02bc6ab440985a61292057d1a31f15003e9f7866d0e0d003602b8447011d001e6ab83b102ca124409a818f03161ce4003800f0daa08c47928e6b1bfe03845b28f89127e424c21884390c92024c894800d1daa015c83e80e9047e023a007c73905ee39cc79880e1227a451c708847f016a1f943fc88d916ca3e4a003cd57209e136400786d5076210240c5818d031e124409a93d929e2146c27884f309da0b4c11882f7000e421449f87fb088a10e43f38e67224a02bc02b96570122472a003cf83000e388226cc00f04621b541d88d5708121244164904f026a062c70d80371dc6325c79084452cf21f940578093137639da007cd57209e355c24883b1001e039426c8409031606340c7813505ee4f646db84f109e61fec3f388bb009603fc6fc8e6d05a2592a6fcc0e5212602d4048847f099e471c49f8223213522ee0728e228813063c09a8d971f1a04ec3b587be801f13640c5818d031e059409a82f71bf239a489b8f8d01c23e1c84290930ff6024400780930fce208445d8ed3016a41ec02880e9090208fc047911b0862378c204893f09e6472c111909489b3062c0c6818f059204d464b8e1d1e523c64791847f016a1fa4435884b09b21d5472387bd0ee616ac2f283d71e5a1e8c78e44d9826a3ca479384410bd213627c6c135031e1ce45b2c9891b2d0ec624883b123891eaeb2a8b650f5626223cec76d028e1e74a964e239c46374c7c6506d847e0c921d8c3b11aae413e8d18e4696fb038449f43b1876216f42488d571f1647121d8c3b1026a0eb40dd43b1892247145be8d57076216f47c5c3630f7d0ec609a81b5076246ca5bec1350332065c04d93d909e213cc8e38f8b04621b549ec84ed026a53c428d96570922355c5b28ef9209e2df421c8f5105a624fa5becb7d22493e2e2488f8b27b213b409a94f10a36595c6ab8b6520d9413e7a8904723d6413c07f8523259d471e02a91caa38304d482cc3ad06493e2e07290549b6f048c46c81531f15360606e80e11c2512461d68490828303fc0a04d2d87e214622a4d1db1b6d124624880f72376355a248c4910b760bec2de8d57026a36040d8854908aa142c27180d901da34b472390591e0647441188f5b233a411282cc331083640e47578e4501930a5c0644e478eaa1efa696c455095659546968f0323b647441188db7927e3d6a696c7bb0eaa34b22a4cd81092216ec09a82f72382152472391c327de3d5c06c80ed12a23c0c6db9058a3871bdc953807a9c8f15248e081351b0212442dd8d5705ee470c03d93ef1eae03640768f0320ce08c402d905b1c8a054c2228e468a93470409a8d8109220bdc259854912a23c0c8e891c71b6d47467ac8ead1c8603748e64549826a06c42dd82fb103213b42a493ef05ca5734753cd910e0d36de1188db71d4e39ec71ec445127d36de11880491b6e111471e8f53239b024c8495059a0c641647ac8ead0a42072c67d51cb946200d40ed8324a3871b3419886609b6f46c409187fb23ee36dc06e8e12a38346dc24851b182a6052c7a9506da3a2416482584371761360624885bb05f604d417b81991dae360421884550dfa1c1437b870109e601ec36691c1254e1eb483685c10966419c118805b238646c48e3c0dd1d5d47062488ed708aa46de2de91b3aea61efa8d8c039127e3cccc208f52a3575b4405b89be8923355c6e38490a34f3cc48ae8f92892304d40dd80f3092211541afc0c109c501fe1af807e892304d40dd93d90a361c14278844f0922505c20a4dc18b86227a252c04f0949001e0a984450246391c3fd80071b81469636a82c91cd612b456e519f9c3e38dc8cec43f127d462eabc87baa2f303b47ab41f38c9207ca8bbc3db203d35f607b8d7ca1835054382956127b1372e3828dfa9afb138c7ab8d7c9b8b1ce43df87bb0e461d7c2bc813b0eda59fa18bc317028d370e51781869b1b1e84a814d8981da035a6c2c0f309c5360676b94571afb115428b4d1581c234526bbc2e5282935ae09a81a51bc65b249ec4d5785ca37ea6a3c095212534ce4c483451c0534566ca81010fca1fe40904bb19e0224fc7ac4ad1a1821f923d5cdc30f5636443b7876d0dfe1dac6be8d891b0217946c28ad11aee038c68a8199035606bcc668d571a6635bc1908d6b10fe0c0c3fa8801174a147429d88dd1a8d2e965d28bb095a31eac6c48d7d0bca36146c08dc30ede1db434c86970d1a1a1456884c70a76351c0e681c11ae6355c0cd80cf246d35de6c4876f0eda35dc6a3853b183135de6c68d7d1b8a10ec6bb4dc5927e14346994d8d88961db43b58dcb0a1a34cc8a98d4722ba05a46b582331b8a36328aed6ab0af5455646e94712109) (ReplayFast.packedGroup 6 0xc9403f81b083fb3e1c0578d570486000400681351fe20c6c0d881fd0a2e1bf403d88e505b601cc366807e83fb355c7f88f87015e00342dd83f70a0a00240fe86511fe63b34a6c4ff3826a37e41be4ff185ca47027c6c4530ca2128a7c3c00d026a0b947b4407f8e0209d40fa807e9e5324fc7948f83809239ea7b4c1af04e60c92519c7030dfe0144519962c9e5b1b349d34f29807257b26e5cdcb0a2d3c9e0df96009ccf3bb47f39007044e347a723c227127d382e0718e448a933c0c8338ff3044e1522336c66d030935de0a8814b1e8d048688c8ff0800300342dd800108aa04d400384ff1afa541409090088c87066ca164121826a16f470587be8003003427f85bd000e35dc7238f271cce3c9c00685bd1aee391c321818f034a142c003813505ee3c347298add020204843fd87e710ba00048654f279da6190a791d0bd219642ac8628f0d1ca63ed443f80e308fa144278ec14d001535de0068643034e35da321c007001a355c2de8e472012003428593c51aae190c2de8e4709fe04d478e91d91c8a3c0c6c890451b1e415c83380e329b2159c7ad864b127d3c867358dcd1da93c7609a83ad04e63c66172832486fb3abc722809306f9326e0288c9a9dc703646fc8051011d399ea608db51e11000686a90c5088611f400096449cb701540474e21a57652da6d8ce43046638c25b2cef923b23bbc7708e151e023bd40a68e668f5712dcbb8400d875a396c0068dc72181003672d800d27f20eb409a87ab27b2146c38284f1282a059445c972b27b610523d5ce5b02ce00349fc83ad026a1ce400380af1dc63c3478c81b91ca607540748d571c42590c0868b6529b61eac19a80051b6219b46ef4f199a32396a771ce5b1da7059c45c4e5b801a4fe41d681350376396c05b80c1075a04d49ec851b09e213cc8e3841500f246aa72dc3ad026a06ec05e80c1001a4fe40038ed31cb63b8c1398f13800e4022771c325064e1c140b48ebf8a32378c75f4e5b9cb64022769c0bd01820eb48d181350f7e391c2bb8579282a0c9c38281f90a323afea8b808e9c4338843f287f9210a3daa73bc443046624fa736d0850246054c7b44e699c8e3712733c23300150ec617283b09cb708f412183269c47421c3fa4e219d7a432c72590d09c3b38bc0718ffe9c37275c8d744d99d3638bc7a284d91ff137fe74d80db1c5d37e66ff8df893d727ac7524dff81c6037c7094df99c76036c7524de7a0063e5c802857f0b5136de7d58eaf037a3d6a6b5d3310989347e7ff90071e8a110c49f4ad1809200e470f8f591eaa3d1c725815115a127ae4f5902e99a3392c221804b029a08cc963428dac760a348c049e780723a747528e7b1d5a054402588d90466110c9e3474b8a4a58da36fc05101ce023a336c64519a113660e49690876304d4836941485f33a6c7a281cb200900360038135001a04ec1d686df037606e46cb82f90eae11643a885790e964fec193941504821c1433183b10022023c06c80e908133c347b58e532126024c75e43b1875a01cc33684d905b50be61d681350dbe06ec9ec851b29e21024382845308260be4a0a936107621d4c4f380f509b253d236fc3ad026a030405e84090eae11642bc93fb064e50541208705011e1464013957e881304d49ec851b0e0a13c4b298324801b04d41d6800d0812190c17294168dbb1b7c33586dc8a5f1a8c384922a881304d4a0a83270e0a1022003cd5706c6001a1d8c3ad026a4f6428d870509e213cc2298325282e594c33180c124ea1adc34897410a5d0df67228f0321263d6a04ec1bb01825602003c0071aae347c04e86430a024f1204ecd1f0e0a355c00381351ad601ec04e81a7034a063c192837d12de46ea1bec4f319fe07d41d889bb13ae42b204ecd1f1ad61414003809d278a197a04ecd1f1aae0df400383ad00f646a436386f70e0a04d419283b1013a183ca4b832f0c75027638086fd013a5ee26b5c007075a003268fc2e51ad6355c1be8007026a36dc2dd81a7034a35f419283fd0a2e116432194c129d217fcada8de71a3e159c6ff4db7800e04d428c83fd20b135ae0038d6b1aae53041be8d911e1135ae003813527de0ff417290589a7f30bc1a74d158b46210264bc6850d2e127a4bfd3030e1e525245dc0d301f519b609a80272e821a04348828924ea0694c0646498c920f6c78d8e611eea473476046499e263db472d91cd1d7d13663659740892340a4208c3db203110261fe8518876333fc0fa89be86fb0eb40038d570762001c1be8d568763190cc188e4686fb1d4c69f800c80ff540c4df400d826a4f6428d870507fa0c92003c2c9026a0bdc2488007015e2b74006807f0daa3c9408081210ff61f9c8d2407f85ee39cc68a8f30801b124400382c9015e2b746ab83b102ca04d417b81a5034603bc00686d504623c9401c810102421fec410807f1f12052c1be8411047e0a342049128882343fc79283250c9241f21bec00d0daa04d405784911e4a01fc7c4804b007208c400382c915ba0bdc89a844505a6610203fc2f7001a1b5409a80af09223c9400382c915ba040409087fb10420ec40d190ff034a03bc6ab805300fe104411f8331218635ac9fa910d22521bdc19a8371212e18e41be4411a1fe3c9426c907c80ff4f6427984ed2b4d00361d880ef034606942488007059202bc56e8d5702ca)) (q (ReplayFast.packedGroup 6 0x2d946bb919f127e209204bc1af01e20acc56880971dc23ba47788eeb03b23bbc0a683010a0a0d7404c951d1071025e6bb8850802f1ecc2bc87470eaa15dc3a88737012e140c287801686d331c462b40b3a0e608b48744017800e1db44f38619099a0da407582b315a25c5400b849b0166404c71890171faa403c23f860318ae31a42d18a2f189502ce30c8007016605341ac8c8e81672f0c266849b23b2186400380b310460f3c3218e1f104b002c7a648239c563f6c071800a8c87012c266849b23b20c041e78cd90fae01c43ec882510c21f94411901d0326190a411c00b08f638b42038e430c7e520a321ce372d4a3e7a1e7c0e309ae134c7218e370c06315a059c4cd0936323c059836b89ae134c5cb401781d613348ec81a9002e404c80b8fd51fd2403c301847b064f101c42f8823112d005e193814d002d0c9e26691d91eaa3d641938aa0802f026426691d90c320dac193804b079e3f7c7f18fdb1fa23f5c01e847b0992135ca93801726e91326264863f0742337a264c3a119ad0f3e04c84cd23b20c048138feb204640740ec860308f6547442b840686d713348ec82a701663d647a08f431e9a00ec0ec947b0c0620740f740b380960dac7ed84c901650dae26691d90c850da6003876d13ce0da41e7836b19a308ac1198fe293cf34e411e97af2d690dae6418619079e0dac1ac89e69907012c7c143cf899a47648098e31202e0f3c7ea900f08fe1f94301937886d72f0c2668df923b201c43ec88610fca0dac66c8cd11906002c7154cd99c7e002c81f4c839906334671b8e4b1d45279e5e184cd1bf2476464789e7009633424f3c4cd0936404c71890171faa279c8074cd1829a47e2647c4cd09363d5470f8f591e823d344f3c47f0c062e621b4c19101e209cc13b82b30c322b441b4832713ce3e6474e900b202e3f5480781bd0c060e8457f49e79d3213348ec814d13ce037c647803b060201c48139023203a2184641c60308f6101a4f3ce9706023a7a1b4c619000e279c1b44ad180aa08dc04749e7899a476415389e7029a3d547ac8aa19e823d0c7a681d90c0611ec0f79521080d0da67cc8f471d3a405c7ea8369201d279e74c84cd23b2323c01d86430fae3d647a18f4d1046180cb0a4369837a180c55040978af21d1c3aa85770ade1d4439b8097193608f411b8369099a3b847778f011dd23bac0a6803b03b2279c6418b652c42595c77b49e79dde09dc0da8ef1019e0f547794369993608dc11e821f1466279c1b48ad101c624fc7a383051e812b46a348e2a86d335dc01c81230ffa1fdc41e8ad101c60da2568c35d1c61279e6bb827710a3279c4284a33899a476422184352cae412a4f3cd3d11470c0c1828fd690a300e409187f7054e0da649f8bb128f63d0a04bc5790e8e1d542bb8751012e0da4090c1211dfa254473a8ee11c2a3bbc6688f0086d31cdc1398277036a0da410f82370a0a228c77783011dd1190e1a880b28a0b04847708eef1e023ba474c814d0886247c059412181be39d204bc5790eaa15dc3a88121012e0c262668df9061242143fd87e706d639dc1e7d0131c62392c74e436ba0be3ab47258e42861313346fc8ad11cf5025e078827304ee0c2404b436984e603c439c876d2416023c134827b018220bc36785530d3a3afc1e784ef0151025e1598327127e110c04b8fe2864f3d047a383011e910c2606f965106063a7a090c7550f6615e42bb8751061206ec0d984cd1bf235dc09187fb0fce279c56883271e5204841b484d10c5236c21b4c00706d20dac23b92d90c522f043258e4286d72f245cb8a2f153e2ecc0e485a520650da6100839905920ed41c282a907c22e1458f88510d7e4842193c4cf088618a4721430981e20a9c6bb800705663ca403fc4cf09aa01fa159c21f1cb60482153c00709ae134c03fc0c1172d001e0038505054e003e0748df6801b1bdcb194007800e01fc000800d026a141400783090566063c0d28f0d1ed6432c7298fb501c6351a184c5bb01da3d5c25991c30a2d0ace00782b282d712f4863400f8002003428287c9001e03b42dd9513236d003e00685bd0f7e04d400781a72859003e00685bd0f7e1c8c39b876d0a0a01fc0008007026a0bdc00786431c3a3ffc7768e6d0ff61ffc3f3887923623e5c71796a309a23364800400f80a204d40d780e7013205ac1b58369011e003c27884f3238e46aa007c135001e0c24518416b826a5054193816b0ebe1c140fc929327dd141628280af001a0a9c0c781a500fe0004003813505ee43346da8f0d1b663af47da8e5302a6048c71181c31a6642fa189c3131f62072479a4505815e0034153818f00fe001c28287af9d7a3ed40de8f6a8a0b02bc00682a7034a01fc0008007026a0bdc7868ebd1ca6388c7364313838606f47b242b380fe3c4a153c00700fe402400685bd1f16000409a8dcb000e01fc80483f70012003428285bd231507f6493903880ff355ca4f8d570486000400685bb0b6204d4057807f00a203ac16d83ad148a0aacb6881fd036202844df93ef1db2090c07582db05660aac7c6865107ee0024b688051014226fc15782a71e320c4c13a8ea70de65fc41f689d7138610c408687af0a9e3064797913b1f22427c8a48e0b1c8d07f609a8f6904f628ca03fc001001a16ec09a8f8703fa3b64a828517075a01e4b3886fd0e0a) (ReplayFast.packedGroup 6 0x8cc83f442f95fe2bf45708af90b4626821afcac506be2b7a202c64730f10e1e13993c286d700bc0c3435f8b4a2bd2193c4f309de5eea159c5a10b4e2ba2153c72f12d50a3611782231fd1092626a84cf158908d6b8595f683df06fc7cd41e59fde40447d085571fb9078e0f18034812f199c32f82412ecd01fe36684c7098611b421740718096025a033cd231a9a3a240e48f32807b3a0436a8e84804b0fdc004827d050209bc30b83ed0d39002ec618067004a08d40054017ad6a00cc0ed8eb68017019c012807100fe005c3aa875123da092400591d923b610fc25784ab1eb2390c75690630126072c0f294af1e02143482f400b800e1d443aa8067004a01c403f801723da09243a3876d007a002c6a28f471eb21b547a8963b010a03b46418e7b012607bc69b85030a1a1c1c7aa84812cc21f9442a84070bfe180c32a8f40801747b449f800b029a3bbc1b590110a1a58ec80980ed1d3a52bc80a81c90f464032005c93f0096002cc64828d2c7603b40f78e750a1a3aa2146cef90a1a414201ec249007a38c47218e1f0daa467c025814d1c7638543ec963b0fde03b4709964d1c4a064c1ed8e32849338dc7a69043201e012c0a686d5207a58ec0768ea3012607bc8ed84ab20825beca7c41ef812600dc964407f81b2039406e80e11c2638dc70f8e3b2c7611dc25984af1c821d2c71c4071804a019c0f7850d07f2005c3aa8ff50aee005c033807f03de143401287550ea2001c03882492c7603b47178ffb1e8a401c8018c831d3600dc0a6843f0a0909267178ffb1e8a476478e8ffe83df009403381ef046b16ec1fc41ef804a019c00b87550aee1d44003807f046a3c1c8528f61215235dc842843f00961fec49f891f03de41aa11ac577002e019c03f80250eaa1d4400380711dda3fec7a2919d200d01fe06c84e31c3901c60f7807e804b001c3a887550af2005c033850f0a1606cc3a3876d07ee0024136811500e20fdc004850b0eda4b6420586b7046a077c8fa80250692363401a42358d6e02ec14382552a2a00d403b805100e632043d1828c80e31d442bb874700ce143c28581b30eda0fdc004826d03760e1c08a807104d609fc3668a2f0c621a72038c82f082a00b46e14067802e1ecc2bc87470eaa15dc2b7875100ce06ac281850f035201c20f9c5fd0e0d07be18a908280ff08ac119906e80e347b4038836b03de4042038c071080a07bc8bb40718eda3d146b2900300960534383807f200e3fec21f803d000e11ec0f980710b3a4dd403288611ffa0f9c7e98407085e077c2ff86c72b9107ce7fb9007000e523c26b86df03e608d4b8a82a703f613220f9cffb200e18647e9860306022f02033c06703e6005c3aa85770ea209240f78ef8849301fc8f682d3056607be079835e80ff3ffc8dc835e80cf07cc00b85790e8e1d542bb856f0ea20dac266800723da47640f7807f00ce03942dd81af049107be77686d51e01019e266832700cd01fe2668bb10daa347a033cd770a3247b4266807f00ce065c04d8055114626fc09181d70ff620842028fd3200e3fec30181ee83e7005c3aa87510a16515c0f9901106d73fd436a901683e7515c0f9836b1ffe09f48bb436ba8ae0c9e00391ed04fa03042028eed04933fdc68f830306d507cea2b82491ffe47b47a88ef920aa3f7418295190ff60b4c41081f306a10926a2b807f032e515c12491ed064e101636a8e56864f3bb418282a71a3d01fe8f6807f04933f4c36a8fe280ff001c12480e50daa3c045d8830500fd09267768f971e8a546468f87f50ffe135c269880110963c9c6f387a31ff1019e8f6824914661b7ca478e670daa2ec2032c03b0c0610fca804017802e1ecc3a387550ade1d443b68559000e01942d885bb0a1a13fc285895713ce186477c901120aa3f7481e83050c062e645d48bc117a637045da4065802e1d1c3aa87510eda001c03280670a06143c4f3840519a20c9a202c40520210c9e033850f002e019419384051ea10c9e28780070eda1d443a3850313ce2f0c2bc85770096053430083268c8738843e54327864e10147ee460180aa08dc64d867f1dc63a94828903d23b238ec282c7d901261f94b304327880a0c9c82a440587f2255a193d051207a476471d8fef0c0612041934067800e005c03281bb036609c4202875119a2019a202c7551c6240447a38eef12ae421423b86cd0ff61f9c3148e9d019e12ccaf840678e721ecc2bc87470eaa15dc3a880670a321c141a78055046e2b4433f80d91df20ace8ec893f1ea1019e0b683990aee15bc3b6826d05ba0e1c417826704f20acc77c90551fba38ec1f58f512ee2019a1f5c65107d654c2159c76d1db21224a7e4067860a421403387fb0d42180431f882117b61f34462837e80cb15e43aa85770ea21cdc078827305662b44032850f032206a42828f5120aa3f7481e860320223fbc0ec901f080a0c0404c951d103607ba282c0c112ad10167d0901f1d4a040c18081bd101101962bb857901e22b443a8875505661d1c2b78065079f1464382834e80cb595ca2b90471ea23be480890551fba3fbc21c9085127e0c1420287fc802f15e43a387550aee1d4439b876d000e005c28684ff0a16279c0324097809e01347ae40658c3216ec26691d9012e01946689017045a3f52032c4cd23b2141403283cf1045141626691d91762)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e42fb965d17b909fe1af82b3159a168c56142079d7a394c7b581251f69075e0758792816b15e42bb872300161db436697cb016a09e413b88b92a0a06cc27f850b01a3384c64796af00a203ac51540b58016000410381af04fe12cc05a86830d2a2f74aec8286816b1c8c00597cb04fe12e4103850b09fe12f41fa81af03ae12cc3fe80510af215dc3b68bcd0e0e59d419d8a3f01220344b32821f016a1022251c4e71a4110267c48f25212639aa05acf03016a3cfc8498e28816b040405a427f800215dc13f8c8f2442138a13fc72300165f2c10381af0a1613fc0eb86cd0aee1db45e687072cea0cec3ad8e0b0946415a103c1d70e46002cbe586cd076615e42bb85c10eda1ce443081b3179a02dc140826f0d3a270c2368207264a0b04047823b131a1d6a103c723040e27c451f8d3f0eb5081e80492d3059e25b44ac85a7129d075e391800b2f961b3400085770eda068cb4181a7148e01cc06c80f701d22f344728409134e25ac383827f09e213cc3ab832f212e3adc11184c513ae075c1678207104e1f8c7904409979a0364039872300165f2c36685770eda269c136870709e209fc3ab832f1d6e132420487af0daa3cc4168893f1f2510266e182cf081109fe38384f30eb60d3c13f889715f22014262427fa3ea183c0fb827f23e5269e0398085134e0ca419d82f105de1d6c4eb96471f1a1314a1d92848947138c25384ab010a279c9e184a29c27099c138869d278611b423884b70e0e59d419d8a3f0eb601dc2514e0ba91e0df26f3c1bf1d85372e32c808e9b8b47148044dc39516134454247438e8613fc28591270e0d1d0e39c87429b8302a42624db38d761f3253cca790152131a4adc5a312b536c60508c8f2a05368e7aa81c91d5136368178f51037e3e826bbcff9037e3e5a6b2c645189912663418693093135361ec8ff69a931a0c34984a09a8f274c7c2879a9a8b28c41904d3d9eb2418c0e08fa89a732e042688b849a6f09a413d91e69a6707d401a4d2385520b6a68fc04f00963d3a677c27925ed2f360ae8bcc99b30234a834cd18d625b92662c245193509fe13f826b03b6281a42fc16910bd323eae88e50990700ac0ff4c718d061a541454c69a85a19548fa834e98c71a0c34a8288979b1db40a3872f2a592ec6abc95e297531a1c9f04b658d025f1a4d0c9bf13412bf6323864518c52be6358861b050e09b42078cc493cf09ac9e4474384da126a3a0d45b296615ea24fc6b7093d07763a086e10e85002e003800b03ba1d5448a41dd90a207724d0d8c10069228eb339665030d0c564d0818509a22e7a0eec00b02ce228c18a876d000e0774281850f033a279a0eec00b02ce5a640ee49a193422a865d084d1179126865508b9b062e26820eec00b02ce228c18a876d000e077427f850b034a279e02f960931861d1c0ea88b90e0e021432a828283bb002c0b388a3062a1db40038739318615dc3a381d51172021403980f701de0a0c0dc811513ce005cb5a89f503ba0a22550c4d1030a2ecc99b8ba693cf0a0c136865503be1ac42078035014e0a2218ac85106290c5e5d08b950b462e5a18ac00b02ce07541628747114603a407b8073010a021c0d3819f0e7222e40c681a3062e1db40038aa1062915a62b48b8117422e5454c8b9707724f7a2b4c4d117662e9c5c28a9f179217442d293fe862b1d1c36687390eda0c5402f882f0a0209b413581df0ad2275c773431593ce11c4236889707da28fc18a834e93cf1b3426284c70ca21e8c4f34aa1a5b24e7c24d88970caa09b2519c9d3273d279e4d3834c92d73c2c7d98ebb20923d9a44bc6872e7d1e76c14864717990c5e00581670eda001c3ce85bd034e1efc2b7960b062d1e76c6187510ade40ac0ab8dc486970b3c686400b800e002c0ae834b0eaa1e7429b885fabc215ea3cdc035137e0fd21a5c00b02ba001c3ce87a32caa1e6c3cf853710be228c44b83152c4a043c1a54897801605743ce85371146225a4a9c5a30b4e3142462d76b0db5228e3a896b8912f002c3ce87a302ba225c0958da2912f002c3ce879b0f3e1e8c0ae80530eda630c2bb87b32c4a530c73496190052043c34a8d490b76528444b88a3011e4e6c31748a3810a5c74b1d80d71ca1225e34992b312ae1312430c0bd0365217e0ae876d0a1e142c22881b3036a15ec3a880c1004921462b798c2907306cc13b81b48f3b468c3ce87be906b1a8cace8822904b20d4b7b8cee8f3b1d1c3ce963283cb079477c479d904a15dc2b7800b02ba1e843ce81470e021a4c6a4812b0a3216eca9e84c0904b1ecc3a8800b0a1e142c73448238e22631a1b5c02b06d5134e22c928e83e75ad432a81f285e70cac383869509a5004e0098df90e0e045402880a1097a61bc17984b91e2d20862598dfe903735dc770814d1ddd202670e8ff51fa638bc7a28ffb207608ac78e408988b219a49bd80890c050c26281967482430c2409044cf809a012c7a140b5816a3bd47708e151dde10ec78e40b59aee04743fd87e7101210ec26780b51c6d202649f87db009a3d0a3fece1d01ca038471d4665807200ec01b8e16885f10bc350866512fe2c423e5c02d2e091d2e0e08f508c631a8c64c45059d5a14147ac4405880a2bf43228af88c07112c990460188ca1312282c1c9206d134e16191e2899310d44a9442f885e2bb2059c0b30456) (q (ReplayFast.packedGroup 6 0x224357975b274d044e00980cf0b760094b2a800b0eda156408982452d7612ac0dd97710e721b342ee82a70f4e0e141fc835f891e4e9a153c399263e1eb438a89a307ee07f4202842e848b12740674113a5b2033e24582a70f521e9c0098cd9058a09144a380252caa002c3b685dd092a028406784bd30de035c15d87fd06be044c31d826d2a12152227fc6b1274d125601296550026122c4a38df90f490a9e009800b2352000466c80252caa0a9a249d1a10809122e0099616854f217c153441d9c8a418423f9056848b002ca264013804a0914005801308aa177439186cd0f5a3614249876d0e72361424a848b071a4e9a1e7c5a70b422d7213dcb6716aa16945a14245879e1d5c0098455001609eca8280f9048a107416d427b8bba002c01283cf0e461db4be586cd04f60a0c6318241079a04549d3818700021ac464143cf80161c8c3ad85790026115401283cf01f2090c16d96652cce17749808186879f00941e787390336318a1e7c00b0e46004cbe5876d04f629f428084ff07f2537cb1d427b80260094259818d1042002cb2a837c81e3093485d4013804a004c0cc800b004a16440098dc10f5215e422c87230eda1ce41e780f104f609a498090c8879f1644012800b0026065c0c58757134d004e24e876d004a16447098c6914be1c8c00583cf0b1a004cc378d8f0229004e3b680250e4631a41e7858d2caa13fc28580130f490f3e2ee8c690e461644012876d0e7204547098a5f0f521d5cb2a986f1c2a1f2c9d3865313ea55fc40283ce94bf0e2c1c281bb09fe54e49458a5e98d300940c685910af2356432c865311721d5c391965518d20a0a6acc00b11ca1c8c2c880250eda384c0c787390f5256ec6ac83cd1c2b1f2c9d389af13e93566391876d0e720454478968300e635640c082ef1341384e2c8875700160094348d6552352493c15345918b2200940cc800b0e4600942c881970d221db439c8e13079a0c9c53e449d88ca12722c8c691004a164470a858d037538562c8800b1c261a4401281bb09fe385464780cf17b93856391876d022a1c1c1c58e148b23002c391875b1c2600943b6838503361ce408a8e150b2259d270ac7230eb64c243d4986f01521f2c262832f1d6d384e0058dc18e465f2a348c691004a002c391818d02ce22e45ee87a90eda4c243ad969b14fa13c42c896cb065e3adc6e046918016009439187ad0d221a043ad949f031a4c626d5c4590cce09046d54e0b829605447b64d7d88ca592220ec76d2d5e54aa146d0451c8a40247d5828d0839009601280c11af9379e47295f69afb00942dd8d7d1b87143c1fc4d7d8b7611940d9968309c24e7a6b2c7030e0227ea3a0d52b0e8120866c08820893b1adc24f850b0939317635b8288979b1b5488b4649818206ca2b4c6b704aa0a1a110c681301507660ec82208923124479c8e8f03923efa248c4911bce3a02248c1c3037a3dda18ad7e50309081e89e91091e6243b41818314804b081c0058569040e0b14b41800110be009400589a6840f081c2bb850d004a19240d88ed70af21c8c0058c5d20ae402436a84910eae419a324c2070a1614340d284ff1afa15e4391802500161db4b4197cb2d3622e406c8c8f179a29f43ab86491e4529f6b3a875a92d7334432f482787aa42fa103c02514fa06d40ab820702c615ec9be96b90a1e251c005878912d6177466c82c500163714af4805f1aca10644134d659b6e09fa4b5c96b2dea34fe13f90609a4320944a985a31ac929f6b0b82078bba002c2bc8577004a081c53e81b71b0a1c8c62e860f0eae441420890d094fb081c2bc80251172002cb4d9683010a03dc077835f03722f342878e651db61064b488e6e840f15e42bb802500161e2410381b7036a1c8c0058a7d18bb23940784a7d82ae361413f8db71b8a29f44d34207804a15e445c8206948f1e4c4ee85a114311e4e4e58a350b4a2812103c00b0f1209fcb4d9683010a03dc077835f03722f3428789c311ca399410382cf168e2d042d18b4281e303c490580770f25270e76a8fc9037a3e2220cc4191f95269e2489008931b2b2c3228ac692d73eac7ad81bf20712186895912e904f10148a34025904e009205ace531ce61b547354025804a002c05a894702c65ae40cf8dc4854f2394153483980f201d42bd4025804a209e05a800b0ad323943a04025801602d4012894709fe069c2b486cd097a209c8d4872b237e0cec31d4827aa123712404c8091e1915a601281a7016a251c0058569004a069c05a8947035e1ff43d2c00b06f9009605a80252c2e20e2068c4b918b90096005982b016a251c06886f71bc653a44d1872b0f4a1db4a8480250365202679886d51e4903462ee80b5058a002cbe5968303661ce42e0876d081203446db856982ba5ae46e240d184fe4b4a05ac0b5001606b42b485772a0a140c28787230eda5f2c366827901a115a605a85690966129c255872300165f2c281850f0d9a58ec03980850eda635438383290eb6279c19d93c319e115a605a800b033e415c05a800b033e41848d1800b016a143cb7a81a9033e04d4281815704fe36dc0058d8f0e461db4383872300165f2c1c182dd0eda37143ab84bd2076347c3fe8399139215a440482d11c8a406473294d68c1f44e486886d5228d1326b488ebc881357dc140825313850fd616782a086bf) (ReplayFast.packedGroup 6 0x18f48a9815d0ab206cc082850f012e39943188d91223a24b464140978ed623bc04b95cb191909f642880cf016a14dc2b791531b8a03eeb4d84c281cf02d406780c10a7a14c40298c972a5a237c51940cf8ade02d48a9853701ce58ec0768afd10a2490c22a8d85019e466cab0805301f6043469f841b070a0f4c1b58e1a81f7558429880530e82109c24a8a5481cf03042b780b502ba454c073819301f655a43c340fb8ade02d48a9885101ce466cab080fb021a14dc29e853114be61bc57e8221939a106a07dc56f25b22144ab09443054d039eab0853100a61d040d98add0442041446f8d4713a6279c05d40cfa63e1d2cb1d40b58ade214406780e703465a6c0b39683033e06342b684ed000e021403995e3016a25bca2087310a320ff42168ecd15f1039e07d80cf0ade21441d9864908b215c4003865d083a065c0d484d51b6e0e1c0738c2f081209f46a18d5f1b7a369c2ab8d9e89ab13547c7915d1e5513568cd827e883b001c32e863d10a2257c0c9855910a219743fe863d20ae3d6c20e900920323c0c369822f127e1354404495f8ffa001c2ac81b30a1e399431883870a66257a404c18518be32645cb463195962b343188a988c1f42143fa8801028103ee067856f10a203ec0d1969b02ce5a0c0cf818d0ada001c04295e32ad2510405ac60f101202d44e140fb819e15bc32480c101f5192606788511b89033e42884552ac219246c2963b01da41848cd83b304fe36dc0c980ce8c9319240d48dc28c9315bc324878709da550a324c649032e21442b880cf03e212bc10f904d1eb6419c72290091e0610e45be4d81880a469a134c269185e492a3c3c65f288208ec925474b8f0e03b4615461b8b22186c36a874a9ab7019c25984af2c8125961e089649ab3038c7db49378d7a24da023c705008d29262dd8a489a9f038c6e94d23846e348a4bfc6a712fd34de1ce96d4991f323c6ad414182960502690c4f1318119763ab96be8917056445c446d8cba122a213c46d084d347e35f93ec810311540404d078b8e353a66cc6bb1b9d290e3988a42990742fc7da81c721a531a675c8e7d037e3a2a03ecff900fa3a6a614c3c718512f365e6910c93f727ec1c18066987f0f4c29f8a5482530ef40944c29987e0dea5c4d04d2c6e41125a1d15d1eb52c966ef982119e6317a57ec68d0d2e132a56ec6850d2e1282404c809016a45747c44ab78ca2130246ece6f1e563b6c7c78c2911b929f6496900894bf1dc4a0649a38d6e225c250495fa03240247ad904d208a08bc4af487d9d5e5a4472244979a3e4134781901920ae3eac21a8496816b202456e80b51c16189423f851181c6144241cceb1199d208689d94cd21a520165ff85e08f573e447388fcd228a3b74092913a8f535c6c30342b995fa0ae23d3d21d245216e23d2c5fb0bf21a4c3458ab68e83143ca2b81b28d23395423f848121bd186e83190050daa414a301d4410cce186c3428f088b2728fcbac45919f2e3ea436a8fa081f71adc24d951507fa0a1a009c0fb0025152616c82d7011d14060c185e089ff2c94b4e449588e242b2245c1fb105d078e02b809f0852078a000c001001653b2217cfa51eaa070482e438b9c4a387c0e08e40870f3eac7ad81c120c90c6620291471ce6448ca578ede861303b49b44301a95a4d948af42b9abe6319a153c40520cd09a622c96e50cbd091622c92b8840f0f6c876419181be039475e41639eb641940e58eae81470ae4051411381c2038c86540cf81120df2050c6a32916631a044cd811bfd0096977947e8027575c0474001804a00040c880250002004c0ca8dc28027004c4a380250002041c0b1800b0a061774162860301120284c3780cf01ad02262ee86cd020e1db464789f5098a36c434d8187032621f43d38088819f064c9ee40898eda1ea40444013804a00040c8801281131c1c1c593a6802700040b180250016004c3ab80890f52033c08986830d2a36ecb5796731a0e0a1a089c00b004a00040098089019e1d5c2bb85030a1e1c8c0ca81630b821db4383811303261e2c14195051172508c2ee8e6520c20c5c80c902906023f82089c31904821952067c7a9004a00042818723020e1db42fb8da10d620e2ca81927c8113004c3ab86908027140c28787230eda017c3ad819300261eb418495e518e1004e6ec868b008a1c1c18e86548003002c0678de7004a033c0cc873900160094009800108b2033c3b68089257209a4b3e91a90d8e1cac773859301520e1c1c5826c8113004c0008025019e065c04d87390eda20e404495090d621cac08a8b891341000601280cf0332000406080ce8003177406780250026062c00589470eda00043d597712e2a34dc6e240018026251c122876d004a033c04d88390f4e044c000818b0016065c3c485c10ab2217c10388250cda2714690906082271ce408a8112848b033c00980250016065c4a388392caa09142ee97cb0df21bdc4d193bb1bc61f2c20a424583161e2404d882f022609cc0be860f03fa09fa089c82f03ee2682067c013004a002c0678113054e36ac8d485bb1b5612cc24d82450a020e2c8df42a7819e16ec0898013019e12cc24d845129d20fdc00580090eda1d046e24113819e004c012800b0eda16ec08984591b5653a42fc91a90d8e1cac0dd838501124e1427f42459b561cac36385f90eda))) (q (ReplayFast.packedGroup 6 0x2fa49e88c7c85730ae4189d3d9026a0c9a15cc39b17ca15742f09140848b08a412282af8f764182122c5a3055e091415383a127a22e0a157c39d054f1eec81442298f7640a4114954d2f1d08a611487b9205108a62f082a704520e7496042a78f72419214bd78f205108a62a58c1c80cb0024032859d1b31088e1188229044641a2149c009090211ec68d428d99c632c42d28c5a84fb3e047c9861f1ebd09e689891490c3e427a13bc1c303923cea122cbed0b4e304211dc3cf1682168c5a341fda23e58dc897401b8b9a006a0ebc377217106ce02880570985065e10c8034824344bcaa3909c817f275c26340998b46026205ac3d12aa1029e1dd83bf150502863be87750ef50266bf583bb0b8a3574c6288f30b0649fc4714097876e6062016c8f31ab9006e2e28ae48027468c01686930d06006c00483f73146004c04b856f3151025e2fb85f90f7637f404b81212fad025e37a85730aea025c647401b802600b413883990036002c1cc8013005a09c46cd801b88aa54145f8851f099a00241fb85f70bf20b24921931f017e1af470798bf003619b441280a105261c242d18cba8037147c2fb85f900360a9c02b8da5147900b61d9802c812f01440eb402d80263b4c05396a10f7600b404b84bf097208ea04bc02d0bb214cc29b80a72d421eec0098ed3012e14740fe8099032e066c0c980b504fe237204cced303fa3b4c13b849d04fe09140d9850f013109166fc81ad06f908ee6c88cee805b029cb5087bb00263b4c04b856d0ae20914028802d0a9257fa016c0130ae215b476996a10f7609140758ad10ade001c8b2834900263b4cb5087bb048a01442b8856d0a9214ec00985710ada3b4cb5087bb048a326c11e8cc5288603ac568856f000e45949a795f701ae0e9c417849d005a105411d81ad04f20264732866d164908ee769823b02523c7c84890dd20f2155c7e342458ade004c261841b085a091411dd067048a101418a827904e2142c30c40a780263b4c04b82c90732156413e85c10a6e14d429985df0bb21eec05382af051a35f42b6856f0ae2091411d819b00060a5a11dcdb720ce09fc4c6815d062a134411d427d80263b4c04b856d0ade15c43df9243014e1b4415782a90986131c92580570a7614e43438697048a09f40b1838320ce09b424941218cda134415c40b58326066c00981971da614cc29a85370ade15c400391650ada025c05a812120ad0a5e1c2827c851b0ac4154863a84f3418482b85e520c903ee3519272812f0eccab0801308aa025cb5087bb051a541407c84cd073203ec2e08535096607f413c859f0ade15c4568924b052d09e61648559047624ec58a8af5145630941dd9467157903ee00984552a0a558404b828d08ca03ec13c42a78e4e15d40404279ad421eec232801303fa09e42b785710b760a5e12292d9052d09e621686c9099503ee25784b52c821bcc677409780261154a8280fb012e059ca2d8d912a5503ee00587ba812f004c22a950517e203e4691924b051a11dc28e95610ade16ec12292d904f20a9c29a8533052e364407d8b89070a025a13cc2af25ba12d413c94b0854f058c14bcd810352143c18c42938d46522c6b0428d8766558400984552a0a14dc14696a10f7611dc13c80c104ce3644b1e841b10f90a3629d853700261154a828465051a1db492187a119dd0a3605382af235d09f62a483d284771a8c3be88e911d622643e786db0bd61af457b412d8d7a1aec5844071838a3a82009c01300e215bc096401b88aa1bd42ba801b0eb501c60388013034e363a038c013034e01c2110d30d05260a5c75941fba6fe1df2086c10d03cb07940df81c31d0d079674a81c91e7d04367658f7f037a3f1a067c31318d101c6009819b03f6004c0d7856f021a116400984ed0ae2142c13e8013021a15bc06784590a1a142c2b88221051a25bc2698c2f04760e1c299807103c90a361108013019e143421687fd092e402211dc45905190886009810d0ade1164285896b0a6e35fa067c013021a15bc067823b08b2138c4b784ed0e62142c213924300e609a428682a71b2208846ad42a7821a11642b780130a1a0a9c067c56f021a13b400984590a6e033c271854d12dd033e3c3850b0d5e138406742a78ae20a365a18f0284fb091cb35831b0c0509a6076963a83cb199440d828d03c908864fd8c3e841f0eb48fa410d8026069c107823b288607ecb1d80ed01b2004c28585710ade11542868ed70a3a066c134827d22a60884202810c84fb115407d8d8084d3510c22a8cd0847716ec00942218a6e14f46c88220841f07ec00981a71b8907ee2b7812d00250576c0e8b10821b39cc89991231dbe20fc04987f3019503ee1c384b31b6d039e17b8cfa8027214400985f90bee039c5ee856f0cbd039e009800907ee214422a8d8f03463524a7540cf88b215c413440b5a9de55a4334865f047618ea04cd139225e10d4430409789620d7a009c56f016a014c29b815d22a6033c2b6801304fa06a404b84c30f0e57dc04c826f0dbe34840fd820f134228fc0f340a7874e0f4a04bc0130352065c27c40138ade02d429b815d019e454c298805304fa025c0c6810d0326004cbd385990d1e225cb6f84d2802715b43c3958f0a3261bc0c3860d014e004a04bc56f016a14dc067827d01ce15b48a9853d0a62214407d80070cba) (q (ReplayFast.packedGroup 6 0x360c6c5836905260c6c8d187bb000231d44ea85a314b6313a1b4c1a905850c6e2fb85f906d2316a161c1330e7107ce0d7813300120fdc24c86f50bee1d6c5ee8e0703e61ce40d48293063631920d7c1330bf204642fb965d0482350439c4133835a046409981af0b76255a0d7c5f90bf60464099856f135e11543458693035e16eca9e41af835e066c6c78119026615bc0f586f50d161a5437d85f90aa61e8c25982c30af216ecb1d8c07010a2be46b245538b621782099c1190ade1e943c081190dea07ac3ad81330e0616bc34586950f46154c2bb85790a925db4a50413382321bd40f587810eb615bc2fb85af0266083c3d287030f465282099c683035e04ca2d7c7810dea07ac2d7875a8f0304643a88d8e863700249748d9c83d704643aa8d8e823307ac405404980924acc08c41eb8f020c6c0d5c1ab03d50c6e0d6878083e700241fb86f50e021bec2fb823f063607ca179c32f05e5012602780491a4d29ce3688a72980f01e403984e297af00dc7154541888a59e211bc7352aee15048f7421d95ee0eec55941e18d3208dc15281e11e1208725e8c9bf0a292f363b791c88c9319248464b8996ca0a0c5d4921703fd2df66bb8f4483df406c0f78f4896d3441488085e921fd2d0e31795ca964b004c0004afd85065f841444af9828e00bc087958c95a32d945d484c48c6318c4722499b844242fc844829b1d7918b63169788850305540a88f1484df09bc140869c8ccb46c4332814f1dc125be07f899a8c17182c316896e94bf297cb7746538ca6468252fc6571b9528f612a89fe946719143238b68945734ac3df4a0d9772170c5d549fb97ae150a46ac6b711a9274e44a9160939b1c5c1ad82df0776561ca6747d38b8613443e948c5918a17ba4e1c6c319aa234c337982683af0f140eb9818934318fc65f498da5b2565cc1f49838a4617aa32cc6590ebd1ea635087a8864b139c192496b8e121c445d641978e665d5404f8429032d257e38497de925b1b2cba34927937e566a471d82f2ec52376a2d8a2691af2094b7c487d8e421882430c6f70a2d084610886592ddd0fd612683b707e9214636488398e4a347a40dc6cb042e18ea404c3b717a11fce36496ee8f371be43ae4787911e23ac8c64775826e51d2239c47508e621d401a476ba2023dd429091068e9b0fdc9c6474b8ede1d2a295c1370a551d2e2778f088e8b1c446f847418e221c3c5e047318d7a20d236fc3bb26ce49aa32dc4130cb51b4e8c3841a872f3824703952a807f0edc01f40c7872e1c0c06346438092190a34bc68d0d2e131a354c9d70f351a265e690be8cdb26bc9428d2c8ccb46c477d4649844a08bc844463181b63aba306c22f01ba41d21cbd59b05da0e5a305c44d2c4e30ba1cbca0d072d180e17d955e8b3b08bc11890d884ef09dc7628f79037a3f0213bc2771d2206fc741434986920e741d08a968aeb3e8c81881bf1ea515ce6ec8283063a0db227cc4f920b515c677f82531d9d15b67638fc3037a3dea2abd45b0da2516ca0e82fa8a971ca4abb45398e521d7229ac453185d147e35194048a3303e4a8945018e9a1c1a27cd0650bce415a08fc153023d0a36146901b1a9a402a26ac74902b659fa269c9bf27a600d224fc64726d512766d19032892f123c99444938d4e1c3c305447b8e220b7c1bf4427a27e3e3c291912e883b152c603441b878a4b0a20ac6b7175249d4250825904aa3e12208c899302510263688efe880b1d1438343cf89de14521e4c98330e90e0e31e88d686bf0d7c1c18abc870b1c24a22438387922cea1afc3c731390b0634482c0864f1c5caa7873c813b202c04e43258d7a5f642c542b98a4258d204ecfd901390a5e1dd8ab8813b027452983250f760ae414b4325813a294c3dd809d0ede0c948309029036a091425985a7064e54ac06083d3037640e40ab892710f90c9e15c845c864b1eec3b783252a560f4c8719038864b1eec12281b5095640a417d8325064d0d2655e839b15510c9eaac936f180a0e6c5d7432582ae5292122c24520c106d60da90608633095401a431589de0c4e4028596854f5364c2f428d851a0f5c1ea8ff4851b40341ed8ff8848b416c2f49056836b0c64832409d813a1eec098c5e11832451204ec09d18321eec2f09106813b04c404e87bb036a0914c10828d05720e8435e8317174e1aa45d94245818206dc2808229983241920dac7bb013a04c49488c95196a33ac67184e70e3e173c35e92f511ea23cc91f824518be0ae422f8bc90b1605b40db81b52a46465405b812b05ba3b4401a8925081e335a098c2a7013a04c43dd831920ca0e8411485a70b460ae45ca41318f7604c4157c5e120c9091683282298a024a5a04ec09d055d04c67588313195502761228229013a304461b8c050b42393c5fb82a7186e1c7c27380c1037606dc098816d2ff622f43dd8c310d7a4a1c479923f0b1619bc22d849f099a138426f86db011e3764208409d854e08a41228327013a0c4e2e1883885734f6409a8c6d0e0a13cc27881bb064a026c699409d8f7608a412282b9064e0e6c1898bbd148a4f6409a809d0a350c4e1cd85a1062a16841dd83a9111e0c4c273839b062e03040dd81b7026205b42c5845b0e52127c3ac875d09c2264a15cc3270f720c6415c432787362ebc64485a127a2311218cc5e320b50ae63dc82b8862b) (ReplayFast.packedGroup 6 0x273434783a7188609846338c6f8b764e7a633d27705620e9c12b88b3047a03e416d417b85ea05ec8ca4c4384ae0e9c0608a4929452d161dd89d9168a310c8d1871f0b9231e43ca8203073a23cc5cf927f260629146334b45877631bc5a288f31932296c5cf83531925326662880991927468c63c4c6f8b9a2b2a5a2c3bb24d649343628c6f24c62d12623c0070a8531162e981d0871b4c2c24e838d114531061de973c935b1b34b7a9739135930f62c68db698774c545ee4c39873a631c47687d10f812576276895c8983132c8bc84c0804b0edc012809696e746b40b983b916e63c425f5d1a319ad065ebaa8057032d2e4e38487172d2d2b062e683c7073e273c1a988e111e64622429c5a31a0d11e66498c3b2346214c6238b75172631141d08beb08f20b7c56083b927be32cc61c4b3f87a25a4a429cb932346311461d885317d60eec1a988f318822cd45604853a346311461d83a704ae2b042e682ed216a0e54bd98b3f02da30e4c4585a3114114be1e6903888f32fac59f83b7188a0e7423c8c3d1932214c9814479988a2cfc5f58479188632642979895172514be6218beb188a0e749fc863d18821afc2974c9999322cfa23ccb3f08f232661678c4088f332641ce847906aa0d8c9728b9299330e7431e929b18812a8e8c2927f1546025a23cd85f1932311c23c86a3188132660008c409927001c6204c8f85ca1c0a646c7270f4932262d1839d2672160a5b8c4e70ba23c42110c221217d1a2e650868b161d2dbe1da918e96db1c7c97a85cf09ce499a5b5c441086a10ec86690c7218a37741364a339466634c5b7864716e128ce5b68a3316d5320e930817d2e060c6612c83189903123c244869c98e3053c07f94c88d171a2c2e985d5190931b63948bdd2aa131a61d08b9484f705b413d4c63873a0e845c5453f816e14fa036c63d0c8a01b261fc3bb12cd30be5ae82cf198d2f36bc988bc86130c240b1400980122f3211bc009046d2d0e0048b4284df002413749278012249a2abc0090aad1406004850089ab002426a454b8012152a24bc009092d10160048404984f0024abb4c25801256fa5eec0092cfd028e00480a2978f002467740d1801203421f5c00907d52ec60048bb093cf00244f34bab80123cb2585c00921912be60048e02855b002415649b3801226ca4e4c00913912626004898892c300244b04adb801253624aec00912b9045e004811694b700245854a5580122f1a523c00914a92836004961293ab00249d349cd801249224e3c0092a05255e00494b091e30024a95483b80125c8a284c0090a11202e00493b690130024b164115801204523f5c0092cc51f4e00496748f4b0024ad84799801254b23c9c009288d1e3600495308f030024abc47398012566a383c0092a7509b6004826c8e070024478410980120422313c0090c4d1c0600492248a5b002429646fb8012477a34ec0090d391bd600487068d2b0024a354693849a4cfa17fc39d05fd186e37097de817f1b3405f436986d2186a345ccc90ba23292341c6c10c82568230dccab0ba2333a2fecadb0b9e2ba22fdc161063a45922fcc2e5069d17de388870f173116be16783e28b27174c0f545538d7a62246b042ff910a0bfa24ccf0f0f9911ee8e396d086d3174cbff43259a7a267caf5861b2dfd0a9e00482a6863f0d04a4483d280e301c418f81c7039e3a2218fc0711f4e070c7554071a06a01c47ce431b801259ea179c39b13990b0e2d087d28527173c192427b873e11ea0ebc6c503ad08ee06d8c92847313c49e94211873a460a04cc39d0131046635f8118808f1bdc02341f18d9608420f5c5a5243e4a1c370845f0dd25e742c141e384720bca0ecc14f1b5d06be1ce8808835732042c941a9847609ea099c6f903c504661db9200809300ec0ec40098092002439c819d0fd5012602481ad0355012602480090266069ca4f811882670694004cd8f0012630a032c16903e101262de8049035e069c024cd8f0f7e002600483f70d261a5434181a900ca012409981eb0942255c144404980ca1a0c099878d00ca01220f9c793148e4b142d389c6809307cc024800907ee12640f582c30312490418d8a47258a0a4c4e3431b83e6015c1b4806500a200246f68d291be634741f490ee8587019439c41eb80ca154c024406580ca1c0c02481eb034a068418d949f009107ce2d781f3107601240f982c302661c0c18f91dd0e7107ce0d4804903e616be16181330092318c2a9c19d0e710b0e099804903521c0c0d081a503d60b0c18dc3212c110b0e02481f38aee233a0f5c049035f069463141a9809200241fb8701184d04ce0248065033e1ce2032c1a7009307ac6c98065026a0124b0480650bfa17ec09580b700690466c6d8c7080cb1ce408c81eb00ca0124c6d8695116504668d18119026600241fb81eb00ca0124b0885b131b634d438183230bee1eec0008bb917c22f145e78bab141a1e645ce413380ca07acb5740658232363c02487551aa1012600483f702660b0c18d82c3026607cc8d18119026606bc1618d8f04e217e42fd856f135e01240d487550ea2255c6c18293026a0c5c6bd8d691b16344c071823306b201921b4c009086610ec6f441af823206bc099800907ee1ce418d8269180e635218dc1a91a9107ce0c99240835f06bc099800907ee126408c856f03e6)))) (q (q (ReplayFast.packedGroup 6 0x96c12f842b148628fc0a2943683232bd40e68ab315e2001c54f839f05be52b44709159235a58c4545833906e206442dd821d06f607b456f8af70f76623c2bf8396843b06445788af5039a2acc0038a9f295a23848d69631151608740f6c76d11e106465788af5039a2acc0038a9f295a23848d6833906e22b7cb188a8b03222b1413f81ed043a5d7c1bf41ed958a52b447687d111c246b4473883711d221bc0e68ab3073e0b7c0c886a312422474bf1837b0cee0944127817504920f8416982d109920c3418783590faa1f8c40e87c3095a0fec0f644c9a0ea0f7a124c249306e20d21bfca8b15ea4cd4bbe970a86e316c45ff433995e2001c54f81cd15662bd4a5688e1235a58c454588e9113222ac1cf82df03221a8c0b6837f2706092c33b83b5043a497c3b6872f11ca5c2c3678aef0016170458586b70d622bb463390b30b1a1d320e6d1a3074e2bc40e69190853716ec26942938d2a3062106c45f0525073657a8191000e2a7c1da83a1039a0f3457b41cdad2e1c7c34a8ad283231c440038a9e82ef0f6c00a416b80e601e4271800282832784757413f85b6005208fd4730281044e22081550fad03360269358802b047c8048015019a044c3d780e924a1005680480cd0226047c3d78f6b1f6a26ec85581c121a63c3409f8e53034612f485e90c71b7e1fd440080152d36433209fcf0d201203347b58113023e3ed40e090d30f5e03a409f81a72d06434486694dd0ff612cc3f396a7219504fe7869009019a044c08f87af1ed626ec85590bd1b7e1fd44009009019a3dac089811f1f6a070486987af2d36433400a816a823f402465d9009019a3dac089811f21a6072c75e8ca11e1a03fc0e690bf137642acadd82bb21120534324828f0316394c08e87f50ffe20043ee884b0282083428e85250b96174430e90c70b524a142578968823f40240668f6b0312062c7868e53023e3af404980db2125047e80481891e1a2464868813f023e431c0668f6b2d3612cc86690cb086e148c2f492ce827f05dc804411fa01224640bb90091956434480484bd1d7a06247869009019a3dac0a585d70671044e80480cd1ed6044c866814f02ee04fc786837121a6132429190c7023e43440c88fb5031612f4729829b1935064680480cd1ed6044c866814f02ee04fc786811d0fea4aec2648523218e0dc40c890d2823f40240668f6b022643342648523218e0dc4869818f1f6a064408f87ec832312f40c8411fa012069472981a7217a063c7da813f1e1a05dc08990cd0fee1f7c08f839b1bb5132609f8f0d2012044c86680cd18e23daa1b8c13f1e1a044c8669009019a148209fd00902be04fc5b5429ba01203341b8413fa01206240d090d10226433426685e919a9044e80481672abe044c8689009034a394c0c78fb503423c340d390bd027e42ac43f87fb0fce335a09fd009022643440d281a7031e03347b581a11e1a052c8dd80d90b7a3262089d00902ce557c089900914ca432c8048113237611fc80480e90991044e8558cd1217a40240668f6b053640240bb90ab19a203347b5814d0fe206740c48e531f6a0254409857f0b42434c2b8851d027e200c3f18a6301623af425981128ae315f42cf85e10f1600042b84813a012067472981891f6a02540bb816702f2204c28787e7218a59145b54cd1a01203347b590ab029a40240b3819f0346557cb4d8f0d1ca605dc64dd0cb0bae3af23f8d00902ce1fc45b5d55f21951fc680480cd1ed61fc48558b6b217a326c0ce829a993713342cf8e5308fe5ca45624b6b899a167c80480cd1ed606340d18fb51ca60254089847f01622b143f2849b0ff2326a3f8d009019a3dac3f881a3033e5a6c7298f0d02ee3af40a585d68fe3133480487f1158a11fc532c8271ca51fc62cf90090fe2209c24d850f0371209e07791ba8fe3167c804818b2e51045e19e81168ae3168c58643719ed612ac29190c6867312ac86541919d7a12aca48819121950a6e78683032e6905de0668f6b020603fc6688fb4819b0ce4786803902b236d4007805b1d7a03346fb955f01b203bc19890cb1ca642ac0a881771f6a063c8688341067a392c32487e516d61f620bbc00f1bee3af40778e5302ee1f946dc417786723c34066833121560544a8640cd801e3af485f83391e1a05640ea955f01b203bc8658e53012603347da8101038605dc85e81a714ca43420bbc1c306e20f540bb90ab10260cd43f8964f2111033604990bf031e063486890bd1c960f543f090ab25760cd4844829b01990e461418b65175215c219cc33921560e440cf90bd067a209a1c8c339215636d40828159072247c40ce811703420d0472990cd21a242243248155009a00dc0ac8df72abe036407490cb1d7a4bb47254391a17e0ce4855819f07aa42f219ccdb503123ed419890bf067206840cf832d219a434485e839106e233ec4d990d299f7071c2f18ab299333ed485e8e5319de1fe4b99887f05ee0c1c855834920e208fca918c9899df1f946ca4cd78226365266ad0cb08823ed40ce8e530226025423f8873016133460c48f0c9977063c86845d78bae392a655c18b1ca532860e081891f69326e28790851e1920462bf8095102114867b5852118e1326617b8b888673055c19c832d0a621bd21a8c0ff06a20c14af34c79848e262a633cac515be2bb48ff8af49887) (q (ReplayFast.packedGroup 6 0x148443a888d05921af402b805113ea06ccb2484f90b82116c1da987511ee226447786a5302616f46708a3491df23bc4ee45bd85921af402b80550db616e431e968b0b7a27442688a288b7b18f42e0805700aa1c7409085bd142d22361d980030d36104429087730d4607cc0d986d109f217041da83851516276243ac3b300ae01540288a728767000c34d84110a421af409f807300ee0b6c4ac89550b8a21d44a784d10b42117c0f585a912da0ecc5354875a4ee252c04c931f12d9000e34d84110a42000c09f805700a24efc4a7846f2c91000e34d84110a4204fc02b805108de000cb24859f12b20c344824601b05629fa290c52114da015c0288aa68a4329c403a807300aa014402981b30b82180492585d914ae24c40ea8003142a4a846db859f0a4118060d9807500e60144029893103aa000c61e85e089f3015c02888752c91104634d8ab3126253b42ef89e10002064467f805700aa014412284f90b3e24a448b86cd0bba131435d813f1236180422d89051226230c539888d05921042559c07500e6075454f80230042014402981b30bba061c6db427d80ae015402991332132148c13e4a9f8e5e0f3454f4aa793ea23ba52cc94b027e26da50cc1351e3d17e602a80530bf1285e50c83b500ea014402981f311724ecc0b68db71275276650b89d9243e4a843ca871514b1291e95087950e3e27ca34dca470ee61a6c3dd4a9f85da4afa3cfd283121d1a6e02b8051103e06cc3cf87a3148e01d403981d50d3628b450a85a3154d1a6e03a807303aa1dcc02b805100a6001c30084c503e621d454f80670d36127254fc1911212244c482871109a2248a34dc69b0046008454f460180ae01443004aa78046008402880531262019c24e864d030d2a7e0c3819b231d291e8d18a469517280c2f04a6b8d4a015c028886f11321214c0980ad05922b42532c5bf2779291e0d98a6d146a1eec3d1879f148e24ec03a807300a2014c0ea89ea948f015c02884d10c022772521c05700aa298436493fc947b015c02a86c9290927e64fb864513f117e61b185f89463492c2f0413f80e601dc14782cf027d16562378595031e568a511cba9098d097655281910b8228c4474889911c249c451e85c10322168c552876d04ba2a5c0d78a810d9e288c4ad85df153509762d186a312120e9c12e4a3d8b461a8c3b9890907320d2412ecc431532117c26885872ec605b412e8a80946306442d18aa50ee628c24c8c1910b462a943b994ed0f7e2644518cd6107320d841a4499191d21b34af88aa50b461db44c88a2394462a624c8c8991321288e4e688f1152e06bc540499189a21a941e89763150125a62988b428fbf2cc45968b2f0fbe2caa260d285098122a61a9884f07bd1906320935f06aa491a3b4c9b7103a256c99a8c630e1e2914610467b859e19ea1aeca6706b919ee1ce86a30ed21afc12683b70cf61de437186e7004a025c0618845113222a4bb1845b245919ee12686bf0ed223a44708831113246b415097630cf6030c266970890ff030c43f492188ca16ec9cf8c8107f12476386870b000e2f4a48cca310de923e635b82550d390fe606083f891c7014402b8c0a90ff1334989484b8d6e1a7412c8a3c903b31cc2e18c0c8fef42bc58e47df8b864cda297c8e32c610f26bc783490fba1f7c1cd89950a5e0e641dc8a2f0fee0f242e686bd24d6133440988f90b3e1f3c2f88559092e180c8cd809c8d3f1b1417443c98fba1f7c9df83c90a5e0e6c550452f87362f821e4c7dd0fee1f7c1a485cd078211bc3b787bb221a0f4c129883b08121a7c1cd852f17a60f2431f863d291a2f6a409c5cd28ed1fde3e18be88fbf1f744de87df092e2fda3efc7dd0fbe28bc61b47dfaf1e0dc41a487dd07320f042e6878f137a16c48cd8c050e3e1e5447c87cf0fe215643ef85f08fe302740c483ce8fbf134461847dd873a0e844b987dd092e2e023eeca2f17220d241ce83a12f1e169c1868b8a8f872e44c4247af97222fa23c3c45d17411d364ca839d12e519863e9875c892f11bc9a7876f2da64efc64184968ae303042dd841307f114be6318be0868b0e643c4978e84270d142108be5042623ba210c421171a06142978bbb154e15c40b6861f145e2f9a30fc5cd042115c62108b8d073a06142978bbb0ae22f9c4e788e124c257145cf45718a5e2eec1a296f48a5f2a9c2108b8d073a14bc5f381730ae22dcc4708a6b236a168c0c24571868a17449218bac8a5f10845c680990309134ec2885a50f0d10861d38421216a2c9a210c185084245d45f28aa717ce26442e6988b22ce310c0b6818312a64992210caa7068a0ef4297828f068a150c167985900290d164c884d3171a310c5cf8421068a15c2210cbe709a62dd45c6434589a62e342108bbb154e174c90f83448bd3211447b94928b53171444688f71446160a269c4d30ae3468c5f244d3873a134a290c16d1141134e2108bbb030a168c553843982e6171c8da8d07111e4f2a210d1a3145e1ee21a2caa728624a8459384f717b1082e21c861f0416108208bc345022d13261e083b917f110ae8b8917d0e5a25743409641067a19821fdc3b928b90e5e11782330db1092639a824886ff3df40de8ec8867340bc3d19056861b13444b2425b90923eb2124cd25148d08762b780008323468c0c841cd8e6a497c10d914b0d96) (ReplayFast.packedGroup 6 0x230cb8c8a8508b619d45468c6f099a12ac7ca883480a7064402885df069200042d1801d11da1f44167804100a60d541f240538c7a617a028caa904ba2642013c1910e5e1b3492192b5289623943d69787000217041da9427004e014412e8aa880a301445498a83150e1a8c2d1871109ce0bac33e8c8880a30d2c55e96b106aa1d72013cae915622a24c5e8a9c8047157c2f640218d425fa2002c5bb27b1000e8d18023000a00843c780030f76015449d40238006008c01080752abe015c00280210f1e014402987bb1b6d008e51e802306de050400280210006133403989811212009c1dd89870d82204a039c71105be09f438e969480af459c48740279302168c2d3897d24c225da011c16b00060084002878f004e1ee4011805580ea0144029955f1b6d008e0398005004e0b9402b805500a601dc1a78355004626a403c8184804701cc0138057000a01d401180990b8a168c48089b9070a267435381352ad226aa011c2e500ee0154029834f06aa01cc02b8023004e00144998079873a30b2011c877004501de03b82e5066637ea03bc073000a01443c780270f720bdc0108053021a3dfcb9a8a1880e700143c780270f72015c010805100a607941dd890e80af0084b664023aab22692010c1fd027e06cc02b81f300f200143c780730046008403b87bb08ca092416d82530da21bea124c3ad018249dca108a5883fb04fc0d9805703e61adc03c41f38492000a02bc1b3027e015c4c08973030625f42d185a1132a455c4bb405784f6015a03cc1f3030626f44ce85a71351015e002878f0f76000c039807909c606cc03b82c700ae1b4416d927703fa005202bc46500ae014438084cb137a26dc0a087cd0b821c4435e86a331750b1e23280050006133402b80550d921c0431b89bd136e050431e8730836705b4002800300e6015c02a805100f20eec0d9827b071251741bb88fb249a0b1c27184650d9218ec26587152f9d0e260b680051302265430f8908858f001452e898704fb28a4560892884f704fc2cf93bc84934eb460341b3836604fc002816d042234dc2e0859f075e01d4039807700f24d3c0f9919713de28920d9c13f0b3e0ebc0b5c00714d904fe0b5813f0b8205b4002878f00ea01cc02a807700f206cc451891b146224a495088f3114248fc49d85870756117cb5b8912836717040b680050306243c1dd8211127606cc1bb88fb30ea24c20d9d45d2f5624220b5c07500e6075409f85c102da00143c7805700a2014c0b5858d030612741da83d3229606cc2e08005000613342f7889b0bb2456452341b3800a26a4514821116c228d4479918528ba5eac4c0416b827e05b403a807300ee01e445181b3049201dc039805300ea014403c838d0ee200143c780030962129c830869d02d61acc3dd42498b8200143c78055146209245028a290e3a4fcc9d98a3508be16fc4e54249800a000c26689650c9906ce1e08004827f04fc4f0805300a2058c8de80050f1e1f2209fc07500e60754002813f076a0eec3cf413f82da00143c7807500e6015c03b8079027e246c0c1890f049206cc1e9914b10d224a41088b61127623cc8c286b528ba5f444844249800616d460341b380ae014c8888f79221614948cd8916827f05b403a807300ee01e42be88a3027e0e640cd974c827f001402b81911b0e171409f86e927e6245c501842b127504fe38f9796800b000c0d98005148601cc03c84e3027e299453f413f836629c430e8003099a1a8c09f92d914a21c3cbf4863f118222fc443927f0c0a4ebc1fb859f07f104fe03b8079027d00160d9984f000906ce54f8005000601d4039805700460084028805300ee01e427188e308ee207c36687a3030e06cc0ea8067120a0b6c0608931059e13620a0c74d02820e6c4de41fd936e0b3c4a541b380aa014412982c682830e843a640278e5217e2002c027000904866858782804f09ec67f800300e601dc03c80272486138c98f8a5d14da27f4000857102822932013d243024227b467f8a2900ae014403b8079103e281401392c5145a15c40008a250283198c31f827c804f27b40138001145904869218121028233fc4f9805700a201dc03c881f13d2199c4fc85a3228d0506090814108f2169c0d941418e46048467f807700f227dc2b8800126a90486001805700a2048440f80531f1e015c8978525099a148c2f5889d247e147403a80272cd208740288141142a24c40de95d48243147400180750b460484b34821d256a177450a413f8ae2198a090c00300ea015c029955f26dd009e02b8053084d001651c813f14423f3c53f85a304f6382400184cd0042009c0028121140213b41c481fd0ab209221c4c05700a6170466e41fd8b46015c44f89e5082607f2090c003027e28847e78a7f04f6001451c85a300ae44bc0298f8f099a170c291889f0ae22792002ca390b46015c89780531f1e133452893af11d61f3c0028a031402170c4c14005947201d403c8a7b000a28042bd9872800b01dc03c866900ae0154002812114c109ee001807300f216ec27141b3800601d4aaf9060827f4d3c00184b108de1dbc039807909c629c42da8601027e092c490413f8b6a1a8c00395492d3a266413d89c08007104434d8521027e000c4b8805100ea015c02a8d7d14e60e2445c90568007015c02883b31afa0ecc001869b0822))) (q (ReplayFast.packedGroup 6 0x1f9c43390ff01c65a8c7de974b031e2da2058c85d0fce038c2258447220243e423e88a70161013642e80e300e610c4083910102a6587448f8f75009a0cd484741078862112c22890fb21f20fa423e8400820b0ecc478851881cf603caad82ac805303f411e8dd101ea0044880843d020a3c6c01490db02ca0cbc63c90f521f60cdc08a87991f7a3dd429181bf01ce0cfa082c011220203d411e8dd102be0414083810b19ce05047ba8fbd0c5e43ec87f82ab0552148c760810d211500a6008910102aa0d5421e80fd005200c40ed823d1e360bac0ff82730bfe159c87f840708ee1462203d4fb080d159e73081db03fe17fc2b3456d82a600e42208f628a23144431244a188ae138401340f38d5e104cae392d908ca16ec250929501e6115c33380270af261b20e5c56d039607140e08e7e83973a340e58f36846f0d8c11b47dfa96a18a23e4c7330f870bc437a461b91d223dc30d92868f730d641ef47b38a7a1ca4b3447afa782230a334c5a10cd11eb627e80348f3f1b344e6449f8d42127a230c7c30f5d0296230846301491e763e395f88ed301ac3ea474d8ba2629a17ac4f305ea1bd200dc72d003632c2396c5c50ba6064238dcabd161a2a4cb598aa887070e0cb854499903a30021c1d1a311ca126438d83830f6630c238dca2f23461264608871b0bbe301238dc2c309321bee8d18c1a89335c2c37d84990bbe2ff237dd75f0b4e1264b8585dd0bbe30045fd812189a2048224cc4990b4e1aac517871b181a1bec55884d10742172c420471b85861da237dcc0d000e2e0a24cc191182e12645178c0889331dcc26980072f1d10863888709188e10821c1ca2f182230d460d85a1157a35e4602855d30fe4d12180d1a316762cdc598838309322cb42ae871b06021e7227fcb31070612645968b2f0b8613fc58b916111a648fc93f87b9074202862d180a089ff12645968b31165e0e0c2ae872d16761f7c2d184ff0c7a4b64599985711d61f3c37d472d89322cb45988383275a2cac47e8b36893312643dc454d8bbe35fa24ccb31166e1a8c1c1870909da1d3459785a30eee23a447388e1116222548ac8a41167a177c24c854d1b65126639685df0a9a12623a6c74d17e22caa3a6cb3107062cdc2d384d119b236a43e646fbab122a0a1c1cb390e9a0f4c59e86fb15060e0c59685d50f3e468c3dd91148f3f2a0c3a68b3d07062cb437d879f0e9a2cf438f85d50f2a23cc93f87ad0f73468c59d47ad89de1dbc3948c27162e52b459b479f8e9a17841c1c3830bb22cbc3a683d3167a1bec8d18b3d16622cec48085a3165616ec3dd911287071d341e98b3d0df62a0c1c1876f1baa174c59743838e9a2cf437d84ed0ade25e4695854d082e0a9c1c187cc8e9b1db43a696a10bbe1e0e27687828e9b2cc45178b2f165a170c59b879f0f662cec35182c30e991e7e3cf8b2b0e462a0c36687ad166e00045178b2f16622cb42e1876d0eba30ec98f8b3b0b461ee447092712baa05b42dd92d3137610623dccb31145e2cbc59d98570ae22cca3cfcb37145e2cbc59882c316591e760038b168f070c6c695474d965611943a68767899a31ba3a6c5a31a2a627c1d08b33232e2c5a369c7cd0e1a5cc2292c6d30a491cc62e08d7f18311c060fe826c8df704a4053407180ce01c4b0c8ada86231b4418846ef84aa5bf235ac25908e21a72359c6c70d535c54a4b94848d371e74109467f859e28ca334c4d10b8e17bc8bf8fac8cb7042408a81b08c7706dc95581b88c031a94268976330b6231a2fcc6bd0b8a1344a3b45eb85925dea14bc3c1052d16fe5478aa52c622ae22dec2e502ae5ab45ee45b58736406a051c0ed01451666bcd86ef078e4fa22c6c3b91151161e1ce83b7059e161c42783e08b0f0e7455145498b921b0ca3e92a08a4b1b14c4341d785be0e6c0eb4521881e00d227fc5a30e12270a001c003123113e6001884a89b3000c3f844978006125a0e6c003039912760018c428537000c14d44878006320a18cc003063102fe00180be8857000c782442780062f4220ac00314bd104600189268767000c46e43af80061aa21d5c0030cb5031e00180c6813b000c04e438d800610521c4c0030a910e1600184fe85d7000c6a242c78006121a102c003040909f6001894284f7000c33f40b9800602e2008c00300210206001808084c7000c4c9425f8006294a12ec003149509260018a488437000c13141fd800628fa0f9c003147507960018a448367000c2cc41ab800658fa0b5c003130905060018a26827f000c508408f8006282203cc003140d01de00189fe80eb000c4f840738006233a02bc00313ad015600189be80a7000c4cb4035800600d2013c003011d007638893350a3a168c1d0877b11c249c4028816d15921c442d183a10ef623848d688e7112a45845659271118619f402986750cde23a444c82f709ce1d8c3b98027003a1e8ca018aad05be5c64563914b24be523410d842904be1d4c0d540538d9a57c41da8a672b6e2ab2028d5d50b0e117c23c401d804e1e8c2ef81910b46014400e88e911321a8c02980572ec61b340c8802700a2177c3d1805309a201544e6847880ab000c0c885a3003a2384938805480af000c2d1801d11c249c45438055abaa05b406340538bbe06442d18051003a238493888e70e221d9c1a4805315062a1c16f895b09ce) (q (ReplayFast.packedGroup 6 0x12a42f19105001e1dac25784b521f6153c0858423107e187487c848d0981042e0078f7500523c6c07f814b10c9039e22780e6820f018488081070882082a083c06f00c212cc87f902916d2063c0748fbd034a3984093810700523c6c0078f75127e039e10f80e702ca009a083c00f1eea00a478d814b21f211f4288406f80de003c7ba80290c1e3c6a037c0612202003c7ba80291e3603fc025876b0a4643ec037964b045901be0078f7500523c6c07f814b023a1ffc43c80612202148c87d876b00de15ac39b90292146041c86d97ad044a182c8474107843e03f4884823107d103f60b2800f1eea00a478d80ff029610ac22690ff097a06ac7608e61037a175c08540b1801e3dd4014980480c30184814969b1d8200a478d800f1eea5a0c07791cd1cc101863bf9028809b069402640598052455478d4029a05200a495590fe805340a408b8fbd005203640748ec100b244040078f75029e479202cc1171f7a40a401480e901de398476084cd001e3dd4287850d1cca54da014d0290342441481480291d82045c7de800f1eea049402c40298052003c7ba81171f7a040c266806120520684882819d0a1e398487c849b1cca0254071843b2c8a11e43f087e3101a02c40bc857d0f1609fa058d029033a398401b815f001e3dd402581390faa087c45c89bb004e005422c859c805340a40d091010882003c7ba814f022e3ef4266902902be012c8828b690052398401b847f01c65a8c3f287e911061f64435821f09ba009c2b2856b0a46193c87d844d221101868148189016243e40879101087a003c7ba8fbd01fa441c3d8810f220203f488390290bc6018207ec00f1eea3ef4081810f016243e428e902902be04440ce8e61012a03f48829101001e3dd448388030fc6041cb304111834240a2087c0b121f240a42869105021e14cc87d8189033a3ef473080950902041c1569660821f40a408891070a1a441405890f90a3a40a40078f75033a39842408095020607042bf96388163143c8148059001e02c488391010a3a40a47ba81891f7a01840e08810816300a473091010a3a40a4087819101620444814800f1eea053c081890710061f8c0d084b3220a3b045319814822f0624814410fa052043c088c1891f79043e814815f001e3dd407ec1bd2d323b02058d02903422da2018c18b1f7900a60ce9028801f40a400781891f7a00c488091d521fe110401491070bce06840ce91051cc211fc07188732d45003e01891011e36054c8ea90ff088200a488385e7001e14742b288810fc602c47de818b1222063c7308ec11c964412058d1011e36147487f8441220e179cb0d406b895e43ea02cc19d1cc1013e1688768801f365c7de8031220200a488391d521fe179c0c881c5001e3b02018cd1900d601647de8e61012a00c429d90fb0a3a013c87c883f1c325912027c04f0a16441202cc04f031e4412027ce61009e167c0dc8029220e01640c885e500d7558487f4059809e3c6c018853b21f614f401491071ba2244476081cf21ea0cc419e83410916436c84780150c92054414a8643086609b487c404f806214ec87d851d0052441c6e881170312068487a8fbd2e2e1e242879105038e0644159963721f100c60ac81471b2e3ef401491070222346401880e91c9a23942ca8c188063398476081c52d02398476080db00d61fb2014cdd120520564b0c834721b601645b196251e3600c407e810f02a20adc87d804f016243fc21a8029028234647304029a1b6089411782330456039c84790bd221241dc01490f88283038c3ed40b18a6e59a43d987070eb50166814814100b2398407180b080b30504104805921f5082625e8ec101bf037c116405980b243e4814834721b608240d2819d1f7a3c6c880910502aa453c058d1d521fd0166814834721b608240a081a5033a3ef478d81012202016485e94dd0ffe21e40ac91d521fe2da406f83ff1d8244242298cc480b33c6c02c80690c1a0394058420b896643fa0a0d10120520504730819d04123ef478d8101068e436c0aa820b21f6013c21b87db045e08ac85e827320ed082e1048fbd020240a4077834721b605540ac84bd0556016c3ed821f0466262c8844141868e436c880815504123ef48148159028243ec2a382ab1f5e055c07e8f1b095643fc288847d21f2082c07387da82830d1c0a0820905023ef20a0c2091f7a02541a390db20520564117823301ce42f4884833f028243fa140d101006e436c4148cee84130d1c86d90291b2e59540c4851d0502062c7308911031e3b0406d91d5220a440487f8b6908fe08221f4d49f21790d1e6e889b2867f0d1c87c42eb897a3b02073d0db0456039c83b42ad8fca21541a142ab888208b625590fe81cf436c6e88225045e08cc84790bd01ce4422105c04f00b612f487d410781c6036c058d0ff09663b02026d0ff1cc2059407a885d009a442463c82c7055643ea030c1a12209013642e885b105643fc73080e300e6018483b822d020e01348808f1b2c3a3dd40c48fbd012a02c487c844721f6055c28e83350416423a058c7e72c89018673090ff00e602c442e90ff1cc201cc87d806108a20aae87c847d0685042e154910480c343ec31e807300c23c6c2fd87292611018688090ff1cc2038c01b8153094a042c23f910500c20aa60c78fbc80c31f9c0308e608217) (ReplayFast.packedGroup 6 0x171c64340cda92203343f7440197ea04a65a28c7a814f029c09441418b5a05021c2c5b114aa0bc4177838482c31c740b043ff83fa29521fec2df078e0dea024c0490c450fc639a87a487db0ef42d740438736010a1f5c39b02e60fa61dc8af287570eec1df84fe872b1af45e686d687231a4472c90e0871f0fdc26695652ad61b721c6c7290cc107360c291a316220e34589838f08420bf456c81cd0b820e420e6c38d162606148d18b11071e1a8c3bb88e122b223a444c82fd15b21af4950988d30ea2c1454883b503990e4637684f514b611bc10997a702c90e3e2d185a715ce2b2c9a192612a9217040b6821115750e36003818523461efca768b110d46084c36685dd15ce168c472944b152200fc55d436d875a003a1b4c3a106a30e9c0074347a3462c421a0c19f034e145219fc74d229a0ba219bc6cf28220112183c6a90cbd0bd61c1830085d71db44c442c183ca32e215cc1e515f50ade608978517050ace1d68bb8855b2ef45ae8ccb2eca3042155c4412cf10aa6227882f07d90a963928638842f05a43ab96b88117195c04580870d9624b420a8425042e00d2035c19300d50a561808cdb0f990a4e3988ae2850317342e48ad884f3296c2de4273a68a170c44442339f8a3efc36a8fb0845b1a34bf6422b88ea00d2114c72300021d62112c3c11669087e0b6821084374e7c06088968297309439484050ebd00e60a58038841703746e6420987ae408208dc4b3095e153a01cc04b0072046a103cf1f060e41e20f1c40f016e00d20edc2ef2f89073e94f83d2838f4e84921807e825304a4bae8abe838b1a0416041c184c22e220d5c25305121a141c840dfa19e440c1ed90e6813b095cb618029831600a40c1821a8053037c8d1836100522ea45b287bb013a419206fc36105250276ab08df48053095cacc82830356596c1ca80290312063c06f8c5d17522d9455b851a8053095cacc82830356596c1ca838f01be00a41b08c5d23462d943dd83312cb60cbc0c187711a560a4c04e819500f6145c28086512dde208413c953e835706ac1b091a30f76269a0decbaf17d2175455441ab80520d8412b91a30f761e6c1ca92cb0312063c28a40df81be00a41b091a30f761ca43ac40df80520d8412b8c5d23462ea45b2959905061dc412084570cc61c9406f87bb2a7a10b404e875d2cb601ec28040df88ae53aa035c195013900a606f81ab279a095c01486f9072a0d848d187b700d506ae141959923ea00a45b281bd035609041fe949719e221820d5c36123461edc00a800f0052037cacc836f03560f6c87590b50e6a1ccc33f8c730d1506f61b0825723461edc06f80290df20e54035c189134d00a606f83610506468c5b29599038201ac0de91f5315e197c3db81ab005106f606f983880d72d94acc82830ee218f40de98af0c6647d40ed96cd101604541f8806a837b037cacc81c5307206f20e2c361234656640b288d6838356641418b6501be4f348fa98af0cbe0d848d181c10f6e06ac00741c1850656645b280df279a47d4c5783612346235c0de8165874205e206fc2572b320a0cb2d838f1bb21dc419980df02ca07041b640dfab32095c1b08dd90506596c1c783950662468c06f83330ee207140e09202838b1edc0c181bb00f6154411441c1840a1faa0dec69b13f506ae103801481ff03fc15c41a5b04238148eb8c7c833b0da42fe8b1482f31ed400741618c7e1e9a0afd2191092506a0acd1b511c249c442941539aba23cc8c283a9111e16620a3c71f09ce4e54470877d0cd619bc9bb40f3a74603ca0a0c469075615e49a64139a0623d2c291902c824f055c40c81b0824b09140c8411d8b4217e208bc7d3285d04461cd858c821f0e74c4740db8182036a068c4bf01a1042e3b987dc820f1bf427c40a78782029a07ec77105e9039e19b81e281c71db45d540df82c215ca06dc5bb0719034607580d081631bfc4f340a3888e0faa037c5770af2009a035c17f006901a637e87050dee13b457c834c80b313b4023404d896a028a018c76d096a03b47ab848f0145003e81480612202003c7ba80310ed6148c87d82eb00c244040078f750062148c87d876b01be0132018c04d001e3dd402c80691d82036c0de80311cc101a6026806900c244040078f7500523c6c07f806b0316063c730910501c643fc96784b30bc6441a035c059009a01a4030910100523c6c0078f751f7a0704883806b034a12cc5b4961a80d7013473080e30415016600780591ee901360078f7500523c6c07f814b023a0184880800f1eea01ac29190fb00de039c87f85e7220e11040148f1b029600e40258dd10ff647dc02690db06a20894117823320ee423c85e910903b618b425d8275096e0a9434e404d801e3dd402580291e3600e40a580612202039c87f84410ff647dc10f87f5100201ac29190fb00de179c8838b692052013400a8231221203f4b00406b80c2440403780e716d240a40358ec1001e3dd40148f1b01fe02c43fa8801120e06f415440e7801e01848808f75021643ec29180291e36041c81480f701fe052c02587db01ce43e4432883e821701ac030800f1eea00a478d84ab0ed65dfc8aa410780d601bc030910100523c6c0078f750ab610dc87d915509565dfa035c06f00c2440408391070bce43fc085843700d5042e030910100de041c88385e721fe))))) (q (q (q (ReplayFast.packedGroup 6 0x32a4c46940316a10a1612683c50d8a4a9213bc5ad2d9a25ac99e849d08f1097e91f927f014109460c5818d16c9093e19b8b6483bf0c241c341c38b62097a085c10b17050146388870f170d00f65f98aad007a2fe4226800717021c445f785cd08ba132449b403d889a2ab401e847900a22fd43848bef0aba06fc5178bec837f168cac4889d247e49fc3d74157af0a2394180403d82ae2fb40df8bf5007a2fca0dfc15717da1db42268bef0b465a841da8989089a1c245c0845d06b65e0a0abc46f0b6242c2028cbf3000e2ab42268b81295a23b43e8803d17da055c31e83c90e46310418097b1000204ca01ec007043a11340ef8bef0b461c8c3b686a317021174a5688e911c223ac476889924e21f3c3e886cd155a171c62085ef06025c2c1e885df08f20144461816d08b619d401e875f03b6189c31e86d905920a64129853f1dfe0afca9480d3097a0ebc6978534807b13341aa875309aa0f7c1f281c3037e1b5401e89bb1eb1077e391844d043a5f2c1da875d06aa001c5c0845d24ba52b20e5c0f529e9055e0208cb3060104ce21a875882234e34207816a817302e45df80b3094a0404609839d01720db45df4101817209f45df40df939a0ac493b40b981be129417b80b9093a0e840d28101074e1ce460c85e100f6440a080c6950171037e05c83a702ca129205cc4a5182602e4666835b02222baa05cc4a5199252b4473883711d222644558c13017209345af824f04a219dc338824b05be0e843888a1b143e17f406f815702660c2c1aa83590396366c007856f04e2322c00a83d9270604040ef863d247a32fc8c98cc32e3213a43ce41df8e521d6a0e5c1cb094a1b6491e82c9197e1ac44178287050a1d440d18fe48267129466494ad11d2226405c86770ce2092c1d081e9026607a46648c13017209340e58b5e82af129466494ad11ce20dc4748899182602e41268b5f0cee19c412582df07421c4418781e902ae072e31e948d105e26846614157894a04ce41a86d90592485462a84d1196d037e25283a101be3324a5688ed0fa250d43948d9b0eb902e660982df094a0e8438880df14ce210c1bb88ed0ef24c0c3bd86ab197e167c62a88370171037e60983b915d5033e0bf8410817f306415740b387e6613a04ec5c719c90216b4180f701ea03a40e3850f058a1d540428189013a055c1da83d507ae392475a90a7214a033cb43409d810a0e64b4181c7058a1d1c286850304ee04cc1c8850f01de03dc24d87510eaa03a407a8087031204d40958157013a037c60c8697017e1bd204ec39904fe0c5c0e583a1073602742264085ad06071c16287470a1a140c13b81330722143c07780f709361d443aa8085033e04d40ab80b31b36000424840b39b9202cc37a81df2d6909de0ab8391038e143cb4180ef01ee143424d80e91b3600043d1818915920fc4248827687235a0c0e3850d058a1d5428780f501de03dc4b1839107b60f642cb80ef01ee366c3d1819f1cb9165eb4181c70a060b143a8874701d203dc04386970dea042405f8d9a82670624b3740bf898602fc03f802b0265071eb4180f701d2055c09a819f03121434077850f0936140c0438e65001e071c4028001282611a20e3c597038e30643d54681a25a1a5a059c0b31ee243dc87e8e5f21ae05346ac467f84be0f22248cc5b189e168c234441d974a193c1cd841c88b3130ca4d8079135d05a64e381b8804f11640b4802686ff0e0c5f942338922033c36a823306fe3a4c0df803c86ff07240e18f3c8467033c24886d506fe08ca001c76f0f5a000a335d1a31ae10ab68d182ac856f468c15b4667a3461e1a0ced1a3033906f68d181bc82f3468c0bc4165a3460592331d1a30e3519868d1891c88c3468c23043c9a3460f2232fd1a3185d195e8d18a2a8ca3468c46b435fa3460d7a1a4d1a30691193e8d1978e82bb468c0ae41a9a34606a20d2d1a3034919268d18824862f468c18b427fa34609fa321d1a3154118e68d18d3a8c5f468cc4b462da3466092312d1a33005188e8d1923a8c1f468c999460da346438a305d1a3264517fe8d18c9e8bfb468c94845fba34624e22fcd1a31269179e8d18cfc8bcb468c5ae45e3a3462ca22ebd1a316a516f68d18a928b5f468c67c45ada346329a2ced1a3186916668d18ce28b1f468c65a458da34630122bfd1a3171d15ce8d18cca8ad7468c5744567a34630422b2d1a317c115468d18bc88a9f468c66f4547a34633aa29ed1a3162914ee8d18abc8a6f468c5834533a346341228cd1a316f5145e8d18d108a23468c62f450ba3462d9a280d1a3161913fe8d18c3689fb468c68444f9a346328a26ed1a319e912fe8d18b768977468c63e44b7a34630c2252d1a3199d123e8d18cc6891b468c680448ba3462fa2240d1a3155111f68d18bae88eb468c5de4473a3462f6a234d1a318e9115e8d18b4688a7468c5664451a346314a227d1a3174111368d18bf68897468c65e4447a3462bfa21ed1a317a510de8d18c2285df038496441f38ede094c2398bc7057d06ce17797a72f8206cc2c781f2886b28bc6cd43ff83020ffa1f8d1a30bba1eea093c3f1024d02768d1809d0f461eea1f9c3631aad08ae1f984fd045510ce1779736885b27544cf442ba34617342ea8c94884b05fc8ca420984124002211c23d0ca9105617a8bee880f1b3449044058b96) (q (ReplayFast.packedGroup 6 0x1d4c3aa8961200e082422280cf011203fc80240cf8ea6401c6b38363239e089c7f3832b23ea30945d48b6500be3b9c1f78318811302247a290a11dda2544067896e81131ff42598088819f3d142918ffd019e12f404440cf9e8a24fc77640c79c663fdc7a48ef101c2003c3a98755204e08241188e3c812b049c0318039051a1ca40678d6f1c663fdc7a4803701c2003c3a98755086a409c10481090462150406387e5012a12b474f986f1f35033e093828d00720d8c02880c703561832063c261019e031a093c30b00720f5c064d8c3002902560e480c880ef046429e40638072018c1eb801531860a3401c806307ae005421a80951ace0cd4093826102fe135403b8738824f0144c388b652912183204ac06300720f5c6b3828d036206dc2838ada80c70a346b7815b065a049a02cc7533185012e1238391004d00e67fc9039051a0f543a9903704621d5481884351c6a038401b80631ae6376414180591e96012c0a782ef012202547ce8961007207040c3403980c60bdc18e80391de5016614687550ea60a346b982a7066a01621ead8c320710e860288350862750d4a1742b180a2003a103c207001d09962d885150626064c26c406b831201aa08cc1910742188c1ea88990a0216f435f981308a60fc41f288b110621db436684650f3e101c29d811907ea080406196f10a6e020c31e86dd099a1314158841710fa3552041c6af0c2e4fe48d0826513ce0d24206808306310fc61d0862307aa226441885010b7a1afc22386a10d5a1b6429b863d2e2a080408c853b0322604c3cf845287cb0e8431183d5113214042de86bf068e0f94ac1844687cb0e84c6183d5106214042de83e50c7a0574b8a86c704020464a25853a87cb0e841a383d5113216f428096f30d4a114c36683a10b7a14044e691970a765d9424043d5908a0e842de850116ea0f5429d43db8f06630a1eac007078b58c424043a1ae16177c2808d5503da114c0c8970b058617742b5439da4e2226c9cc4393a5b2111a18ac051318d0a1602885c504be02644799150850306443c7873124c61e3c053802d15620a14544402d80a2097c01642158d9211ca0fdc5b1062907e635585a703f507d6a0183cb216a064c0bf8047042a109a0f5c8ed11f64622050c89111da0282080c4d70bdd03ee2e0934281bf05b41c240d982da167c9c0405181be036402883a1020203ec13e831681f70e8402880d901f6037c1ea8101073a084c5cb8b9517461c2438b85c522d245b2080c05104fa03ec1ea80df01b20e8410984030e124cec470915902022f2c5d987172dc60642080c0fb0742084c384933b11c2456406c8051073207ac08087172f2a42d458e41eb81f60e841098709267623848ac927100a20e648c89167076a05b46ae82811555037e028839903d605ec12b88b303ea0b9c212803503f2273434792750726037c35b82db081657020f5c49d00a103ee1e28051093a0f1406c805107420e641f8816d07ca095c5b7840307b61cb407d81eb17390f6e1d080d9078a100c1ed83e488070c5c2d285a717650fc68b3805087cb0f141ea80d900a20e840808bcb17462aac0908be287b731a45dc8bb3061a2a720f5c1eb12022f121ecc07b0e710f565ba80508243171c2d181208563177c26341f7a16a0bb4158842503ee10421e2c67300a10e7613e805081b301441cc81c280a30e6402880d9052b04d42d884ef1bc65564172812f14b629542bd40d9873a014406c8007181903661e2805103ca001c1ce80d90b7600f460b8c210b8a2404387921f077e56bc950829481b30e7402880d9000e07941e28d9b182e30842d1870f1c1256bc4c48c00878b0e7406c8051000e30ca1d7c6a7059e5b1442887cc873f0a5c61942798ede04bc13c4289826a13c4279847b00a9036606c8051073a305c55c83af05120e7c1e24289982e126460084cd2ef200f414483c5945e3032144d3350e1e0a221d7c2eb00a10e7e2e385a3313e0a260f28c2082d3030437785bb026a05a402a410b86c6505206cc00700a30e841ce83990ec6042c63186a3073e00f422f85a5075e0c0435f82cf1a721b6c49188c1117e1b9437086e300a21c3c38488af247e21b445b86b10426162467494d3049611b405683f70512468432982db0c7a1f3406c86211b2a542c20143af873a0e84085839f007a318c1c1846103d6174c54b439f873a0e845c2839f17221db406086b718c61a8c1ce83a10216168c4788a970602171c35f82cf118a13342dd9706873f0e7c3c7839d0742042c3278d9b0b4623c42dd8e08873f0e741d08b85073a0c0463186a30742042c2d185c50c36226423287672ec500ee01d8bd687231d54b2f8bb1309d0da62e7814686c3003c7b787a31ee50a161ce86c5050a29dc47086e10ef50cde4278c40861f28dc99e430986a623cc1cf949324de4622158c2570d6211b490696ce83433b940d08f8e84b7096c8cc428188be48ca13bc0070426630c1b4860e821f09dc60185ad0612084c2a190af11c245648d682b1195209dc60185ad021e0a040c2430986120eb4185d8c3001d0c2613b8c03073a16b2006c5dd001a5c4a158cad9030a09dc60185ad073a28bc64382af8b4610e213bc3a706c209dc0c28ad9080a16b464385a30bc2613c8b380bf031e451213bcb75030609dc2e0971684ef061413b88e122b2) (ReplayFast.packedGroup 6 0x1594060977b184e00141d8812f04f6325a058c073018a1e3c14783d280e7031425b8501077202c4c61806900e65a84b6c4073811e123c06284b70a0205cc44580731f8d02c606284b7011e123c0348123016214041dc81731f3a3ee40cf81a7027502c606284b7016201a41cd8565024e5b646cd83bb222a375c11b41238a02031425b80690772048c276856f026e167c09d93d9031216d42b24137818a12dc1dc8599011e123c09381532db1049eb508068824735b403440c596ea0312085c073001d0316062916702da166428080b1011e123cb6c83c10752223c5bf849d08d103168b385010ee201a41d282e7018a5b646cd83c1001e01cc27687d328290316173895d00d102c6047848f0a02171c2cc408f81625b640478c730b8201a43b78a5b0aca5ec425f976f0a861e0cb5040b1811e14042e68598811f01a42ec808f2db21404034917b1afe05b424680b1096e0f1c5b088f3230a296ca2e856481635e84034408f80d2466c8bd85db09ea296cbbb83c90b2a066c81240698a0201a427c85cb0b3101a605884b700d205b427c808f091e0314b6c876d0e5e1b3428083b902161594a2e8847111e56e422f84690d6e2752085c0b100d2023c06296d90d9a1cbc3b682e513aa0fcc2a198c32f020eb435886b7282a60f426e846906aa0cbc0f486b32ac61232062c08f091e02c425b806902da13e41dd838105ba0b7c2b283ad021601a40b680b1096e0eec27c808f091e0e0416f85650a865154bfd88f511e623443cb923f2b72117c2349197024e1662047c08f075a0a52047c4f9145e5b6438f80690a0202c425b816d0aca0f2416f808e816301a40588183091d02c62808b752db20f0427c85d10afa01a40b685991b3617841d480bf222a223c40b818903160f2cadc8c4503a63cbc73884bf08c6031484940698b3201a424781232db21cbc05880e9b1865e1a058c069070a123a057c40b00aa07f48df406982465b64280806902e62dd425b406981d2140427c85c309ce048cb6c872f16ea02bc25b856507720fac16f839b28ba0d54a1f898f108e2054427859f0b42223c0e883e108d21d3409b82c908b61b34698813f069a01a47dc80b10682558410d413f8eda1e8c7dd819f13ce343a057c0af01d3140427c85c309ce048cb6c872f11ca512425f860d096e05cc7d5813f0aca1e041d6812f03aa5a3c0748495051104fe2808173049a0facbb782df07360d542a1825b131e4914234859f08b64e7c957955e824713e43c785990b92366c280813f091e17840918fcc827f1e3c0fd412789ba13e42a185270e161b0c20b863d2eaa1942091c17322ce12da084c2e50e52152c1b184e50a560d3a07fc78f00a201da07bd2db2ba611e2075c5470d3e358a073c0eb29e903861768702819f01441b6409d94aa1782039d039073200dc02d8189031e03d48dd8ed324f20c8202dd0390312016c03983c906d501ce78f8037073202741038303047a09d40ff90dd207201ccaf087290c29027602d83c900a202740cc80c10126444a04ec05b1e3e398c81c809d21ba527c01b409d806e375c0a89039031e444c04e84770d6e048c3fd87e70c52353c765910d2b7612a4404409d87920144049405b8732464201bc015019e398c04e90390022443c8dd8dc701d24434765820b0fca1f843f487e3257621ac220805b002a038401b94b7059e0b2c4cd84db0ada0aac19a847f0341033e04e8827207102760bb90dc812b0e6c1804093889e11d42d08550811f0f1c9b38794810f61d4a2a854280c34c0c4118bd480971c140d9402992a615cc2d08c928037006c664809d161d0046ab08010802f178460c88208023012cb0b874f209e5a6c3408167011e004445c802906c6005c36496ef0656039c10c870309e613c42f0831908b1005eb4d816703aa021c431968f11720184042866d250a005c0d3828280c3018426184c508de25ea030c4c300c225ea047c04b209e00a4b0b874f2f95018627785b10d1e09442cd404b82ce22e4014969b00960184116898880c3059c45c904f00960bdc0088029011e0eb40b388b9002a5a6c431968f00c20f5c00a81671bae445c7318ecb0126082c41980510fca088428087f912d204347bf818911b23c7a047c01500261a241eb8060809715bc48a402780a21442008c04b005253048d48247004e03a410b80110cba26244ba8dd7045a029a014c029011e0254197924a811f00a43ab832f0fe500a601489bb011e1d543a780610ade068c0e380cf01de09740d3808d0cda555c615813e81df021c07b832909861a5c99840cf811e1d5401480610ade071c19881a30e9e26ec0b3818d034e557c3408805065226b410e874304da399456484910831023e01483b506aa023c3c78179012a004c3c797a52a7d025616291ba811f00a41da83550ab2413c030808f012a004c063c00710bd02562a1953f2db21c2438c83df11b61cfa047d2432c2d00a68dd802901ea26ec1b1832906660cbcb0b965f10161e944ae868d0d325c92014c08f00525a0c07a8014811f0e44b414029859219741cc89bb2d06021c07b80ef2bc61d3c194832f012a1e4c2b796cb14aa023c2f08028812b0e645b28ba929125bbc1e9876d268e14b46b54089886a2584c3740638cce0e6c01e4039812a049c39b806300720a340d880c707ae00546b38f451dda))) (q (ReplayFast.packedGroup 6 0xeec08384530ad604740c84107828616f40a486b7019a01dc083853b0ee2095c8e9853705220924223410788ca188c2de86b7023201dc1b783d3029a14dc364924b0c16366c08381d7002a375c24081e123a5053603b8291249a111c4799185232e0f120a1c0cd24c614dc0a1863d0c7e0e4a0a1c8f10dfe03349318537029201dc22482010622050c08c8d9b03aa36420a4c077076a0eec941853a82031a5429d40cd8ad601dc6aa8149029a19f4337867508be4bd4465845311ee20c400281190ad6355427380770e3e06749ca88bd113617e40c885e11b36008c0808e0d11e216f431183bf2de65d8c8fd82a1088603320a6c1491aaa15ac03b98670009052613f81490a760fcc24e41498ad6355427380770e3e04640ce83bb0f2a23d40a483f30901052603b8d550e3e1d9416f89250ae2111a0a3c49f088d05061cc85b10cfd04fe3848711042504ee2e48190826f406c30190f0815f1b343b686b707f223e435a80ae8247014415741138d420582084c3c7067d03fe1e3815281fb014497f40938806024a071c489055102c63848660814b0144438408f8eda101a043c78f183101ee028962e80e705049c240698e161a0a021c63106f9006eb4980e2800b01a4043808f00f6006c0218005014a0ef407e871100e630cc180837f2e1602c460b85c111d6168cc3b407380360ef4047807b16ea2de40399451216a063403d8043000a366c67285a320c103f603d80fc814b023c03d80a501fb2e2c5ba8be2814b023c034807b014a30cc062cd9b06a102960028711016223b43e888eb0f9e023c034801b0086029428e80fd018a171cac483df07c217bc1ac835706b603942208b75136226d4a2940c5811e031207ec0050086168c062cb75182d02c60348043000a1dec3bc85a3018902965ba80050e2201a400d8043136226d460b8c010b46171c12f81bf09a6213c44e83df07c217bc2ad855f06ae039494e408f8162023c05240b180d2006c021800505be02c4338866f018a168c0af40b185be00143888043003605cc03493b4814b01a400d8043000a0abc5e2408f80d2021e09a83ad001e50b4c61407b8036010c2e98005078201ec90f87950dd2023a03dc01b00f60f0402185d3000a01a4445803d0ae23084981887111c21f348ac94312502352a03dc07b11e649fc00280430036174c90f805126060e9c13e849d001e31940fb98c280f70bb400d80430ba61e3c002943125420f04b719281010e1c5434a873901fa2d3c64e807b141607d2047c5a522de223c987402d80a205e200dc08f008615f401685c100361db405896a0805b001402181910b46023c276806901420ddc05283b5005a2c3c1e6878107a216fa052c0050086097c4798043000a5a8458780992542623455c8b0309ee2a3a047c043000a2b5c0c880a5161e56bc388870f011d029656b819102262ae400280430b46170c273876d01fe256c050825f15920ddc3e8887b113a15c457d870f30ae322447092710b0a048c05286eb012e23c454740a5808605d400284e7159215c457d86a70be624ac49787450de22a9416e82e106e604d41b18323014a0c4c0f4820f10ae42dc1a181088247001456b80430b46170c9cc85428227064456b80050086168c2e18b75161e01440a3408f85722a92021c08f0b6e023c34a8c0d15ca0ee4276811311e6010c4c487811992366c9268dd71982498c1e94043811e1a5460683b90226213c002805117721c4409188e1235a58c409b854300860d5498d8d9b0bbe5d0a09bc3b922e5049e3678bc70531048e00293030ef232e43558126811f00140918051196204ec5ba8c0d026e49fc091800500a232c409b88e1235a213c44e88d3011d044e002805124fe0d4c98182c11771023e0918cb115ca32142e5800500a2283c50983b907be0f841648113189e15c465c86a7011e167c0a6814f02a2052409f41518aba45842f8981b1771053e3b68123059a23c45ac414d8ab6053c2f841498e5e1db40028051029205341ac8bdd05660d8209fc22f027e1f5a0a7c43b088625fa09fc22f105a20f41ae824d05a9023e11780511082023c2f64113845e014435585a703f22104047c023273211040728113107a023a09dc005196201446428cc9026e23848ac928115c904de00293032b8a32e4093c571189d048e00284ef0246014456b812724c211e464885a7231a238423797172e26166c652864d139e3002093c16d15ae001464881831802187c5178ca4824728bcbda81231866001402884ef0ede04dc67b930311ce22540938be305ca1d2c2a581351a0619042a14127800a014498188e1235a2c3c1dc812728b904de58783b9000a01442b88c770d5607945f1871105be4e0c093c16d03f5048e0028051052e048c55c8203154a1d2c58188710571048e00280510baa4a04479927f2606049c09192610ae205b41088c20824f001402884ef0ede1aac8b187790a861c442a58385043e2e2a091c00500a249fc9818bf318ca080c0f28b9d0ae22f3a062c0050d4e147c2b88cd2811f08bc1ae824d2a1d01ce1cf940316f101a60288005800a01cc1da8501011e123c06284b70b3211a47d6845f0b4237ac2b28069111e0ea417596d8800b01cc03480052db21db42ef80b187b6490a002c08f091e031425b850100d213b42dd80b1097e222c39a83990736) (q (ReplayFast.packedGroup 6 0x5544c61404f807e0644397970b009e01cc3c0809709ca0eb4001805101420ddc2d1876d0d9a58cc1da8a7511c249c49a08a850d6e05a204bc00300a20eb41db90f30f42025a039c0772e162a040c880030b46014402782df01420ddc9f388e124e25094474886f0e225c2c48188ff04be22fc427872f2c660ed43dc8a67049619dc33e808f014e2a12027d70b0322000c2d1872f00a258cc1da8073013223fc4818a810e220b7c1a993e72702213c45f88e911c216043dc886f235a299c002824b0cee023c0278a8481331b3404b800280e71cbc0c886cd2e16000c1728073012f19ec00240738b861db43d28a86807f00fc0018051001e0eb44728073150201de0028587000501ce006803f11ca000c028800f075a01ccbe683b500ee1d8c38882df012e2a1c2738005318e239c470971924e246b45278379263a092c0478a84812f000c2fa85a3032101de0018a9d151250cc351800480e7490c01fc00d00060644039803f01322bac2d18131001a01cc04c8aab15d601dc04f82df000601440c885a327ce23848d68097152a23b43e8927111d222644378711127a25043b1942511e2498c5678b090d56117c98780a50f7262cc053c04f000902961ba88b50009027e006807301322aac16f800300a2064457585a327ce23848d68097152a01dc01f800f0b8223c456780050026271430181b48133064400180510776026454e871105be0c24b46871d052501de01f800300e606440068e0904fe168c0608add01722a7420983bb06122b840528292807f000c028800f034e36440018051001e069c00680bf00060144039859f001a16ec0538aab159e027c9f386ab191a239c01f889500ee2a52053c19100060eec04c8a9d15861c4418492530525027e0018051001e01cc2dd81ad0b3e2aac56793e70d56239c01f8895152a01dc98d89452c220d9c1958311058d01de0018aab0e222c4cb7580052e62498c5844073819e000a029c05107762e4a00cc4d1108100361b7800300a2003438882df000a1a8ca5688e1235a58c40398019014e2a549c18b9300ed00660c8876f11e2000c028800500e6366c0078253001a1dbc1b7846f0da210245e389e7002a5b5c04f8019229654a421481cf097a05ac06a80528033000c3518711025a0064187989b159d027e00194ad11d2226435187110c7a1b54a4680190042626c580401985be000c3888b0904060eec00c8ad480e71cbc59f872f001a000c00294ad11c246b4b1888e7106e29bc47687d111d2226443786a305be1c44028890300e64e0c533816d0cee19f40c887b9009e4984542404f8d46169c2689813061e120c24282d3009d01ce1da9692801b001400680030322169c00384971531003600181af000601446b088e1235a01cc00686e70e120dec03bc0df039901ce0018051076a0eec039876f14b60eb4007812f00ed003600180511ac223848d6800d02da0dec3759697000e01ca03bcc6d318501ce5408cb3155500360c8800300e60bf40038a8115560f440064073800601440398a5b075a2a1c0078279016602d4c614073a2f62a6a027c43f009d00668bd80d92335000e03b8003068e1c5c03980190292486a00cc003013e18f400c944302b9027e04f84810157001c002409f80ee23d444a8003169a0d1a039c01900ee1b1436085bd24c614da00cc07700321af400240199aaa01cc229807700060d1c38b8119003205b4055879111e648fc1b8856b268a0642039c01902da355403b8003068e1c5c08c85fb0bf211dc03984470e1602ac3c888f711ea226444a80052b2a191c4a686a10ac6158439e98110b720e5cb76407388ee00640b68d5500ee000c1a38717023201cc05592d9082615ac3c881910bc218f447a855d0f2e22545b6852903ba040c09e88030f7a203c1a19120803335540018347023202dc47b88f511e620c444c923f019a03842b5819d2ba656e4275859f0cfa19bc33a867908be118c22980190e16111c4c68004803301dc3b28003068e1c5c29d856b09ce22543cb85fb0bf2233417182e10f8a1f1c00c87ef1126201c42c81010c3a1ccc083863d291a027c2de835f04020a7415180dd0195041e39e873b027a107a080c07700060d1c29b81010a9216aa080c00302b903866aa80e102021d2c24041019aaa02dc06680e10a7623cc8c288f5112a01dc001834705be106c2de8b5729190386001834700ee14dc002815d000e12040c8870d0a91033605b80cd000a0bb447a889500ee000c1a3871702ba61a42408bdf0746051a066c771019a081478440cd816e23d444a8d5500060d1c2409161032102de03b8003068e1c5c066853b016e4a843c885370d8a13dc2de40cd816e01dc0019893068d02de6aa813b00ed02ae2e097170339000e066876f00ee046400180050d7a02dc6aa84f50ade366c1c64003800a04041aa80e106de000c0558077077603343b787290d7a198c05b8d5509ea15bc0998a0d11be2b6c31e82f10656496c0f986cb0a6d040600280770d7a02dc6aa8101263502de055848100ee0384066871f01be3782055c729191e0332001c0e106de03343b787290232041c240836305ca309c13c9423069e13ec8f7843302d6000c11583d305760ad405b80aa823b13bc132410781c20dbc17b8349001e040608c8d9a81c314ec39480e1019b0014066810100ee) (ReplayFast.packedGroup 6 0xc9a017cb75093a0e9c5d18165097500ae4f5807d0daa1412004c5bb010600bc01582c900120e6424e80530d4200cc31e897f0afe122c1dd85b90f4e230437088870c0900ce015802f008a013402c82d705b201bc01940598056011402685bb01821adca2d806500b2002c040939f093611ac64b84670e01019601585bb01821adc1d9970680b3013401780450067366c3ac402f801200ac133808e8057016402280090732014c350804d0ae216ec06086b700ca094c0f886cb050e07fc32a81e9041e00cc015802f103618d4045863d00d60fdc2498609110e2304046876d192e1e14245408d991a1e32035c5bb07f1019602c804500120e6402680530ae216ec35b8065041e09ac1fc81e907ee124c2f182cf002a002c035808d0c7a5bbc152868d191a028a046c6a10c1255acb79406b8caa596c32c40658b7603044d18d170ad202ec2058699063201543e44059808a16ec06080591346345c2b480bb08161a6418c80550f8501662dd805907f1002e0058d9a80b30fdc004857103d20e6402986a10b76030435b849308e6025c35d8609110e230403286d6808b1ca40264009809a1ca424e804d00a6007402c806b05921a842b880c10012011421187030119002635b809109de4ee49a184870011024624e804d00a61a8400e8059059201ac046cd9b001e1d641a284610c7a014435e85b90afe11d445e91590aa901ae16486a10af215bc2bb8d9b0712003c0a08461083a01441d598750afe178c08988f7049a085441c847280b316ec0608c5d01b6095412c95150256109cab081ba803b15c40608723043a016400e828311aa08fc3af405980b216ec10e82390e461db424e80c10d6e03d4127806b03720f3c4ea406b81821db42b885bb0d6e04ac0c483190516108c284863b093501662dd821d04721c8c3b680c10cb60c6404740538ae210f424e8b871782014c5da81230005014e02684ef27725c0c1ff404d8ae212740268b87087a084c0298bd53186161c4728b20809b15c410980b10b76127432386a100d6013402c81e90c0e221c460808d0426630c007814108c20eac2d9408d893a030435b942131860b2400785b908c101ae35082130c8e15c405885bb093a630c035937301070fdc1fc406b87321a8432388a5110e456446088e70ef215fcb79862511ca30fc2454059842615c405885bb01821adc026805900cb1334b8340598426191c35081e90c0e221c46091f50f52008436e86b90d7e0b24183977b2e2a2c8a026c64701820a0cbb98bb705920e3a018cdc7003f019417d8059003e01340018163070e12bc25a84a9023654f4046803080cb013427084df00e90166026845500b2138403a4059803e11541348d8502c63abc11d8e44809b000c002801f02c60e1c0ef84af01da013427696410de61f4a026c0072bc2217c1e884e300d616ec95488f080634ad425784b5095203b403291792a7a098c03588612611007ec61916b0e921d5421a8059000a195c00f832f2ea6020c6cd82c916ea1b3404c809b009a00c40719657099501363aa80591b360f440018dc7065e088c3e98435013e267c26780ed009a08d406b80750d6e0e2c5e1809108620bbc3328507085e0b3c0d4409f8eaa064c0cd851a81371b347f68283046a03047008d848133371c0018def00560dac4cf83d11b11007e02c92d90cae366c36680990c2e1864343801f098102666cd8dc700b22dd43a4843500be000c36680310c2610b204bc4730c7e10f2023c00309561d243aa8435008e1e8c91385e0808f12cc03389611b3601cc25980670e9212c402c84ab0c661d5421a8b750bbe006c0c3809b06c6011a039c4b10956129c25987551b3603e4121876d16ea1e8c2ef82db178e000c6e389b300ba23c405a806307060ee41cd8051027211f202ec0732035011e5ba8dc70006019c1b5805d2dce2dd46e3800300ce1f2c1b586b10d6e54bc6f78283008e066c28940839b36371c0018b750eda630c3a4963301060be404496fe810703e41e894f280ef508414197c9038901cead48f4880db2d941418ee703fd013e2a385c7094900fe391821d0eb9008e2e381591ac1007635b80c10b762bf4978400d870607b401e4003800a00345ba8d9b0006014400783a7001b000c35180ab001a014454b87110322008c55f8d9b0d7a28740078aaf003a004c01f8abb00da33ca01fc4ed0006014400789450c7a0d0441a84cd0249008e006802305ea00f40f683008047003400180ab152e52b447488990d7e06441679813007a1a8c23286cd2ec6135c02084430c7a00fcc6187230eda23ac3e788e124e220c4485890d011e092c0418ab50d5a192c1d787cd2fde0ed4a889715155e5a4c2e0820115620a7c2d195d52922008c9f2403f8eda064400180ab001a2a5ca5688e91132014400788e506021afc1679813002a00f41338406803b06442cf800d00062afc2d88ab105020a12006c03f1b36003400180510eda064400e80050d46161c544970b0b8223c413f801915850076001801d09ce013c2ef876d00ee2a1c47884790d5606442e08051000a134468a401d809e177c03980770b82064400185a30eda01440028d6111ce238493893410b06116c00e88f115022a1c16f87110eda23c400187632e322a342dd80ae803b000c54c801d08f101ce01f804f0f460eb43c0812f2c32)))) (q (q (ReplayFast.packedGroup 6 0x28bc1cd802b11e2102422884d1026e2f1c09382bd0966034c69781d52b3d00ae1cd8003077205cc5b9957b109a211c1f088170592074c0619800801b5a840038a2f16ea1db400685670afe1634161803d11e200ac180400d80062dd4028800d06024d5c8f08c40804b006c00e87230eda37043a986270d9a57c42e096a10c7a001c5178b75004a2e1437d8043008223c420a40258c9e000c1dc801f0d46009494d803a804b000c1dc81db004a2e9c5d984d316e22e5c470831501e61d02012c057051e1a8c00183b90e224e1caa5835302da05cc0b7817111d2238445688bf18fe22ac8d68a67049619dc204853f24be32b401a8caf0c0e0f9c3908048803f0ee42a8858f1ac655ec2738847111e1d3433e866f00b223c402f401d8c7a001c5178b750d9a000c1da83d1003a00fc3d1801f0c9e010c022850b0aa2017c35f82cf2ed20b7c35286dd004a21fc28840458d4619ec01d404386022e1402086fa803f28bc003863d076a0f4400e803f0f462dd400f805100860c04464935680871a8c36680030cf6048c58e87112a9600c647091ad14ce092c33b808f061e2d0200fc003145e001c1da83d1003a00fc3d18b750d9a1c8c3b68031003e171c334804308ae0d2c22740438006007c0b980092af60d2c42388170d6e03040e989d50fbe389a018ca2f000e18f41e8801d007e1e8c5ba876d0ace0c042bf802b07b61632015c2c3007a15c42dd84370d421c4cb7988c107f2221cac8401f8cbe17946868474803b0f441da8007145e2dd43b6800306aa0cc4123875306ce0ca419787d324864ad427285c1003a00c41cc802b003e0f7c00a884f059e49fc12f87f7060100ae01586a3002a0b3c180803b963e2d540b980398e224e1a015cd630aa21bec2c7802b05be1194250939f0b3e128a018c2b1003f0054167865f06020fac2f1401d8ea64ad42e084e5048e19745ba86cd0eda000c07381cb020a482c00f82b1003a00ac1228507008500ae1a2850b0df6163c0788510803f2f1c138826708e2079c02a401b8e46007c2ef80010eb22dd400d801f0bbe000451786cd0e461db400187a3006226cc01c802b1b8e26ec0c6823280570d9c4d98003008e00ec044802a80772df46c680710aea0b4c16886d5097a12e44e4826f007616447ac81d9209500e60018bc7293e12e405480668037007c2ef80010e46011400d9745009a1d8200dc045003e001c5178b750e461db41b2836700ca1e8c00d806b00720172035c0031b8e26ecb47823317521f2c1b58115063201b201ccb750c9e1e8c3b68039008e030403184d11ffe0f5c19c401b8f462dd4391876d0006527c039805d0c9e01ac03389eb0036134435b806280d7000c06880890d6e3634268806280bb000c0f7808900b9019600f85df0451011600f876d136600c600f85df00021c8c3af401f945e019402287232c661db400f833106361d7c2988000803f007c39192a72c662dd43b68031043a1d7a018c365006201dca4d401f8e464a9cb198b750d9a1db4001806b043a1d7c4ea833106ca0d9c00f803100ee5a3c511406b843a5c2c3b686cd12ae52cca688723254e58cc03580f900ea1d7a035c76d07b601fa022cb75164a019439192a72c661b343b6806b06620cf4022406ba9a2000c035803106ca01dc53c899f2376067c0d393d501dd01de00180891376007e00f832480d75d141a740658e4658cc19d876d0dea1c8cb19832f043a554a02fc5510a164d4c37d40598a22193c85d4023804600a6c619242804701640c280290b46000c02f817300a2008a02fc059030a000c202802900be00365ba800c80bf168c00186a316ea014417f825f066e0c02014c05916ea303c014858716b500a63b688f100b201440c28c5109a200a4001840500b21a8c420405996ea16742b9800302e6016435b805f0d8e1cac3b68465011e23c42a686b511f2092c28c810f07860194109933f108a211c447874d0cde183c68f406580aa1e0202fc05f3186239202fc57300062dd42ce817300b21db428c86b70d9a119404786b511f22dd42ce83c30a6601543c08213018215c42dd86932a2a16bc42284cd1132008202cc003192615cc5ba859d0cd20612029c13f0ef501363d1834c808b554c0a5403384fa00be00283a716ea00cc0b2803316ea12741d397b5008a00bc0d284bb0a8e013402984fd16ea151c1d390b50e6218044a4405393b61c646d688c0809b2dd425d8547094a23f460f86472b1e179a017c3a7093a5ed4022802f074e127401997b5008a1c5c35e804d25060ed490d88f5112a61a40bd82570ee218f4323864517d6153c358951f00f101361d3919109a21a941d3849d2f6a011438b86bd02f60ed490d97f5072a23dc31e889930260b2402685a10896017cacc951f03c501362688965000501165ba85170ae6324c0c286bd08be168435284d126ee16a4087886f113260b4aba9813015a18f416482772b322d9403b81ab0c920aec9fb4033874e070c0228213093a00cc2274045874e630c158403396ea12741d3825708ea122c22f8717231e459c00183b502da174c04993b2805f127401787090e1a113a017c02f093a00cc022835b19e6113a019cb75093a0e9c0198b9502ca1142019c02f00660116323863d16ea12741d380450c5a05945cc404582f60bb402f951f084a1482019c6bd0e5a) (q (ReplayFast.packedGroup 6 0x18447091ad2af6005460e40278002069401340198d46000c2d8849700020dc40b6818d00522f2c60e8711003100a62d39060804f1a8c3be88e1110a048460e401396ea366cbda849d00660694009402386aa0d6c98d802f0b3900765c1809314ed006e1dd837a802b01442d18d6111d61f3c00185c7002a617400040158242000a009c69507b204c2008c00d09fe00740088015023a004c00040158022000400e84d1001a13fc6cd80150ede13d400183b90036180c237917b0bb2466c81c81952f4e045c018401ba0ae296c230801b001d00560068001003a13fc009c4a50cd2000a008c001003a13440068559002200b460f80130051004601c800d003a1ef400084d1004e00440098015001d00463de851700225aec8728007004500e6013800d0ade021401c818d070900e6012942d08c100c66cd8461001d009e013856f001a009c009801502f1009e000801d09a2003401385170f7a251c003848b018e0d6c8724027801a366c013402d800212940d28272804f00340138029802a0092013c00d003a000426884ff0d4a0eb4245852f1292009c1b383650aee01bc1c480bd1176094c13486d12e3e0c42013c02720ae29f4134963b0da20c4418f8003067602740b1402785ae0b64037401d801a151a00ac00708c1000600a801d000212ea00ec01d00525ed401e401d801a00540d2800d002a315400e8003001a0054630802711c249c4014803d0ee2171c1de8b49280642d4a2882ed02da063407b9061191a613a00ec00d002a318401388ed0fa223ac3e788e124e23154014803d13be278c02880032b12171c1f083df0bde08bc0aa80e5088200b423c801d17460d6ca29402da2d2575200ec00d005200f41d2802d0e4e0072014c0290005009e006801500a24f9c9818027174500a61b7800d099200e400a803118aa07ec0b68005001a00543518007005100e60068015006216dc62a4031801a00540918c60805300e45d1402783ca31aa00ac027002a1e3c6cd83a0804f00f41dd80ab002a00f40148309172e00ec018802708f2010427a876f11be15bc2d88111070900ee014802708f200f401f8a5b002a01440f58377311e23cc93f9303007629d201fc015007a0c245cc805103d64c0c1bb989111c100c6018803d004e11e439a801500520c24109945511e649fc03182130e2e005409f80532d1a0c5c16e8a0c80630b9400a803d00520c2401384790f1e00fc4c481350062613ca2a8dd71a8623cc93f811f1aa605141989625282a4f541cc859f28c501065ca840301fe000a01fc989309e3832014c02708f21cd401e85c1005200fc0c280411afe3162020c4ed002a493447b88f511e622c444a835300d22e5c0f28c56805300a401fc5cd000500a60138479007a00540148c59249a23cc1a9803e805317046bf4027804e17042e785c9269e3122013c04107e6010400a803d0612009c37385f70086100c0148b94808700f43b7846f070a10240b685251631009e00a803d06121c7c02087290f1e009cad78b950e060b741e4968c80831e3c00a803d06121c7c3ca802711ea22540208213027e1b0cad7863d172a0dc40be8181032e2e6c322800480831e3c00a803d06121c7c3ca802711ea22540204027972e0fcc1d6802702f1010609a80310e1235d41aa83ad285d00fe1f98b968077315c2d18c4a806304a40c240158f1e00146cd803108ae0b3c00a803b05da5eccc2c8695017d00ee002803108ae0b3c055844f1a1a00f2018c0030f1e00146cd80ab0a220f0411288fb0fa200ec01e803122ce0f2c02d83e08077001428885cd0f1e1af4055844f06de0b7c1cd82f30dbe10040b683850c7100c61678a6908ad00ae001860b009d00a60288368804b366c007402386b6122a00cc3b9270d003600680190e5e630cbe54019801a0004014872f01d201441da83d1004a006400298c3004653b44af85c111d623b400387cf0fa24e641ef973d06b62c6a00cc00d00020f441e6872f0032000a012c00d00020f441e6872f0006009400cc005030a1c24074805131860c5495388e10b82001c00c8b7318722d5200cc019170900961e683d1076a1cbc07485a3004a0c046078005000e0ada012c5a307a200a439780e90006001401186a3000e108403d8c3911ce2d2c4e98b1c803b13b44054001801a630c006872f01d21b343b69243254e512c47285c1003a159c37d858d0b3a0c042ae8025007a11942dd800500020b3c9cf905b0192155caaf402589ce16841ce930e803b003439780e90d9a512c4728005004600742859765000e154200ec01d000e0ab200ec003000e00c41ad83ea803713bc1a040198d4601ec47388950e122dd41ad97310f9a46a41da8156801b0014391876d000628bc003801b0c7a00746e087510ea6189c012800d003200ac0188475182a2c72018c123007500ae1dc86cd0eda0b7c1cd834b00564f7c334845708ca23e40478259053500ae1cd85e50d461c4401888228033000c31e801d001a0ee436695f10b825a840038a2f0eda00ac3518051024623c412980190e22208c1a988e1109e22b48d683e114ce0b2433b82bd057e0c3c62682011cf211e200cc6a3172a024c00c402b8c7a00740068007145e000c0158475007719a401ac009089d00ae00e87230eda37043a9862703b6015c001863d001a0ee436695f10b82) (ReplayFast.packedGroup 5 0x4416798130b1e1af493588f3247e1ca422f858b09ca1e4a008c5d7041a1792005c00d0d7a000c1e0801524d623cc8c288f71132003c003878f001618f40098011002e0b246cd80210bc2383400f88f10001007e35e83c124d623dc44c9575003e1bea010c63d00420004aba8551004e1bea010c25300424852013c0df07f9008612093bf0a8a5b4c3088de4802f1af400183c1002a33b493540158856000a008c0130016003c0038003001a005c16780152452004200bc5e30602175c44582df0baa179406f8c28802300343c783d30c7a16e436e86a5099a00049df80108027002c31e800f000e003435e800307820f24043926b11ee22641cc878f1b36193c008957507a602fc00080212ef5002e0078007001a1e3c00583990792004c00c82531b3602fc01092750c06005a010d49f1da614e200cc0950bc5004e00383c9001a1e3c14783d30023000c006808707821e3c6cd80128017003c001800d07820044167801511f61f441ee83550e52002c3ad401580060f043c7822501d500460068007001e004400186bd002a523431783010e3e222c6f080df0bc90056001800d001e17fc1e0921d11f61f44394878f07be0d546cd875a8017002cc2f401180060f0435e878f0afe11f40de888b05d217a423a88fb11321f443e085e3291a11cc008843d004213349df86428023094c358883a801f001c001800d078200bc0078399002218f400a89670c8a23ec3e880190afe11cc3e0948d0c4900661e0896711f61f448b940158426167408782df1116175461480190ae500461e086bd00220054109859d021e0b7c2ea8c29003305b41b8401592ce23dc47a8899112a2d3400480012aea1542008c3c1010e49ac47a88950022222c23a8b4d0ae500462ce8b4d0afd003e003800d005e630c00183c10d7a003c1e4808724d623d444a8019002218f45a6857f08fa11d40b9820d0069004600680070f1e00bcc61800f00321c5c35e800307820f24043926b11ea1e5c00a948d07a619ac15684e72eaa1dd40084015801a630c00780030782001c3c7802f003216cc35e83c9010e49ac47a8895002a0f4c013857f08fa11d423981090c8a10f422d8e110811009e1cd835b0da50066109839b0b390056001800d000e1e3c01798c3001e0f2404383c10027178488a40118d92000c00683c1001e00dc88a810b021a18ac25e8636801b001c006801308c2005424584ff0022000c1a58949004a366c2b885e70d421c4c00c816d032606341fd83e91e0621141aa835b060a22ac28b86070e5218f43ad40198006498405c81731abe23c200ac0131b3611840128003003202e401385710012))) (q (q (ReplayFast.packedGroup 3 0xc00580010b261af437087110039002e008800b000e0034009800f0b6e11d2009c00307821e3cc3a85c1269e00aa007c003001e23cc8c283fb02da23ec3e8800b001a1e3c1cd8d9b00220f041ef82f306aa4c6c1b88572801f0044007800b000e000c00683c10f1e15fc2b383c91b361bec011915b166900460088001001a000c35e96e111f61f444799185001e002c00383c10f1e366c00980092af6008a009c3df07da0f8c1cc85eb003100460068003001e00442d0830c8023001c00680030c9e222c37d400f8d2a002e0038003001a0f0435e800f002a49ac47b889900160e9c17690b52f6612748ca800102da) (ReplayFast.packedGroup 2 0x60038001001e002c0288003001a0f0449b855303d61b9c388813f0b4e0ddc5c280df0035003e003800b00a2000c00683c1001e002449b85d30d46014400480fd078224dc04385cd0b820042004c7110011003e006800b00a2000c1e086a30002003c49b80fd010e17342e08593002335fc657400f801a)) (q (ReplayFast.packedGroup 1 0x1e3c0058051018a001c007800100160144001800d078203ec00489368003003c0058051000600343c78001004a01442e685c107822e4c0c2804b14a9) (ReplayFast.packedGroup 0 0x5001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41469 : (runProg 6 (evenMask 217) (s41469,get4 s41469 0) p41469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h64 h78 h79 h86 h91 h96 h103 h106 h112 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41469 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R Z7429 u16 16),(R u1 Z4 1)⟩,⟨Z917,Z4620,Z917,Z917⟩,⟨Z1735,(R Z5555 u120 120),Z1735,Z1735⟩,⟨Z2575,Z6678,Z2575,Z2575⟩⟩,⟨⟨(R u68 Z167 68),Z3726,(R Z7566 u64 64),(R u68 Z167 68)⟩,⟨(R u86 Z1122 86),(R Z4921 u79 79),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1942,Z5790,Z1942,Z1942⟩,⟨(R u117 Z2737 117),Z6911,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4054 u79 79),(R Z7762 u64 64),(R u1 Z392 1)⟩,⟨Z1299,(R Z5046 u79 79),Z1299,Z1299⟩,⟨(R u106 Z2164 106),(R Z5864 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2942 121),(R Z7080 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4288 u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1473,Z5328,Z1473,Z1473⟩,⟨Z2310,(R Z6332 u16 16),Z2310,Z2310⟩,⟨Z3198,(R Z7277 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3493,(R Z7448 u16 16),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4648,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,(R Z5573 u120 120),Z1789,Z1789⟩,⟨Z2634,Z6758,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),Z3762,(R Z7632 u64 64),(R u65 Z212 65)⟩,⟨Z1153,(R Z4946 u79 79),Z1153,Z1153⟩,⟨Z1975,(R Z5811 u120 120),Z1975,Z1975⟩,⟨(R u53 Z2754 53),(R Z6937 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4095 u79 79) u112 112),(R Z7816 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1337 u122 122),Z5202,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2196,(R Z6042 u16 16),Z2196,Z2196⟩,⟨(R u57 Z3013 57),Z7158,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4388,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1513 32),Z5361,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2350,Z6418,Z2350,Z2350⟩,⟨Z3246,(R Z7301 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,(R Z7465 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4679 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R Z5676 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2668,(R Z6790 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3828,Z7661,(R u86 (R u78 Z274 78) 86)⟩,⟨Z1178,(R Z4993 u79 79),Z1178,Z1178⟩,⟨(R u103 Z2024 103),(R Z5828 u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2817 53),(R Z7000 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4119 u79 79),(R Z7847 u64 64),(R Z517 u27 27)⟩,⟨(R u91 Z1384 91),Z5250,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2228,(R Z6166 u64 64),Z2228,Z2228⟩,⟨(R Z3077 u64 64),(R Z7188 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z718,Z4420,Z718,Z718⟩,⟨(R u32 Z1563 32),(R Z5397 u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2401,Z6538,Z2401,Z2401⟩,⟨Z3317,Z7366,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3641,(R (R Z7485 u16 16) u64 64),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),Z4708,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),(R Z5692 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2714 u120 120),(R Z6847 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,Z7708,(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),(R Z5030 u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2060 103),(R (R Z5847 u112 112) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2914 57),(R Z7038 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4238 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1423 91),(R Z5293 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2250,(R Z6294 u16 16),Z2250,Z2250⟩,⟨(R Z3104 u122 122),Z7227,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u65 Z849 65),Z4510,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5413 u120 120),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6618,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3372,(R Z7408 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3428,(R (R Z7433 u16 16) u64 64),(R u1 Z9 1)⟩,⟨Z940,Z4628,Z940,Z940⟩,⟨(R u106 Z1740 106),(R Z5559 u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2583,(R Z6700 u64 64),Z2583,Z2583⟩⟩,⟨⟨(R u68 Z171 68),Z3733,(R Z7577 u64 64),(R u68 Z171 68)⟩,⟨(R u86 Z1126 86),(R Z4929 u79 79),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1951,Z5794,Z1951,Z1951⟩,⟨(R u117 Z2741 117),(R Z6917 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4060 u79 79),(R Z7768 u64 64),(R u65 Z421 65)⟩,⟨Z1307,(R Z5050 u79 79),Z1307,Z1307⟩,⟨(R u106 Z2171 106),Z5868,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2947 57),Z7108,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4298 u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1484,Z5335,Z1484,Z1484⟩,⟨Z2320,(R Z6340 u16 16),Z2320,Z2320⟩,⟨(R Z3206 u122 122),(R Z7282 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,(R (R Z7452 u16 16) u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z4656 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1803 103),Z5578,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2647,(R Z6778 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z219 65),Z3778,Z7641,(R u65 Z219 65)⟩,⟨Z1160,(R Z4950 u79 79),Z1160,Z1160⟩,⟨(R u103 Z2007 103),Z5815,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2759 53),(R Z6942 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4104 u79 79),(R Z7822 u64 64),(R u78 Z472 78)⟩,⟨(R u91 Z1368 91),Z5206,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2212,Z6086,Z2212,Z2212⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7168,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4396 u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u86 Z1535 86),Z5384,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6454,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3257,(R Z7305 u16 16),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,(R Z7470 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,Z4684,Z1018,Z1018⟩,⟨(R u68 Z1851 68),(R Z5680 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2678,Z6818,Z2678,Z2678⟩⟩,⟨⟨Z302,Z3832,Z7674,Z302⟩,⟨Z1182,(R (R Z4998 u79 79) u120 120),Z1182,Z1182⟩,⟨(R u103 Z2028 103),(R Z5834 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7007,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z546,Z4198,(R Z7852 u64 64),Z546⟩,⟨(R u91 Z1388 91),Z5257,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2234,Z6202,Z2234,Z2234⟩,⟨Z3085,(R Z7192 u16 16),Z3085,Z3085⟩⟩,⟨⟨Z722,(R Z4486 u112 112),Z722,Z722⟩,⟨Z1573,(R Z5401 u112 112),Z1573,Z1573⟩,⟨Z2407,Z6556,Z2407,Z2407⟩,⟨Z3325,(R Z7387 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3649,Z7499,(R u4 Z154 4)⟩,⟨(R u86 Z1105 86),(R Z4714 u120 120),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1905 117),Z5696,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2718 u120 120),Z6872,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u68 Z365 68),Z3877,Z7728,(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R Z5034 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),(R Z5851 u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2921 57),(R Z7068 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4244,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1435,Z5298,Z1435,Z1435⟩,⟨(R Z2266 u42 42),(R Z6306 u16 16),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7233,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z864,Z4592,Z864,Z864⟩,⟨(R u1 Z1663 1),Z5417,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2465,Z6630,Z2465,Z2465⟩,⟨Z3380,(R Z7412 u16 16),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3445,(R Z7438 u16 16),(R u1 Z14 1)⟩,⟨Z950,(R Z4634 u120 120),Z950,Z950⟩,⟨(R u106 Z1749 106),Z5564,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2602,(R Z6712 u64 64),Z2602,Z2602⟩⟩,⟨⟨Z175,Z3741,(R Z7604 u64 64),Z175⟩,⟨Z1131,(R Z4934 u79 79),Z1131,Z1131⟩,⟨Z1963,(R (R Z5798 u112 112) u120 120),Z1963,Z1963⟩,⟨(R u117 Z2745 117),Z6928,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4074 u79 79),Z7791,(R u65 Z428 65)⟩,⟨Z1314,(R Z5054 u79 79),Z1314,Z1314⟩,⟨(R u106 Z2180 106),Z5872,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2953 57),Z7126,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4304,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1496,Z5339,Z1496,Z1496⟩,⟨Z2334,(R (R Z6348 u16 16) u64 64),Z2334,Z2334⟩,⟨(R Z3232 u64 64),(R Z7291 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z7456 u16 16),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z4664 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R Z5582 u120 120),Z1818,Z1818⟩,⟨Z2659,(R Z6782 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R Z250 u14 14),Z3789,Z7645,(R Z250 u14 14)⟩,⟨Z1164,(R Z4971 u79 79),Z1164,Z1164⟩,⟨(R u103 Z2011 103),(R (R Z5819 u112 112) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6958 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4108 u79 79) u120 120),(R Z7831 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1373 91),(R Z5228 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2219,(R Z6110 u16 16),Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R Z7172 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4405 u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1545 78),Z5389,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6488,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3263,Z7334,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3617,(R Z7475 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),Z4692,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),Z5684,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2691,Z6825,Z2691,Z2691⟩⟩,⟨⟨(R u103 Z311 103),Z3858,(R Z7684 u64 64),(R u103 Z311 103)⟩,⟨(R u32 Z1200 32),(R Z5021 u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2044,(R Z5838 u112 112),Z2044,Z2044⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7023,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4218,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1392 91),Z5282,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2238,Z6222,Z2238,Z2238⟩,⟨Z3095,(R Z7196 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R Z728 u16 16),Z4496,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u91 Z1597 91),Z5405,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2414,(R Z6568 u64 64),Z2414,Z2414⟩,⟨Z3339,(R Z7398 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3689,(R Z7511 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1113 86),(R Z4720 u120 120),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5701,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2725 53),(R Z6882 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,Z7735,(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5038 u79 79) u112 112) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5856,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2929 57),(R Z7072 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z613,Z4252,Z613,Z613⟩,⟨Z1450,Z5304,Z1450,Z1450⟩,⟨(R u106 Z2272 106),(R Z6314 u16 16),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7253,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z889 u22 22),Z4602,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u65 Z1700 65),Z5527,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6650 u64 64),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3386,(R Z7421 u16 16),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R (R Z7443 u16 16) u64 64),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),Z4644,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1773,(R Z5569 u112 112),Z1773,Z1773⟩,⟨(R Z2610 u122 122),Z6736,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z202 65),Z3756,(R Z7626 u64 64),(R u65 Z202 65)⟩,⟨Z1141,(R Z4940 u79 79),Z1141,Z1141⟩,⟨Z1971,Z5802,Z1971,Z1971⟩,⟨(R u117 Z2750 117),(R Z6933 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z440,(R Z4090 u79 79),Z7801,Z440⟩,⟨Z1322,Z5196,Z1322,Z1322⟩,⟨(R (R u106 Z2187 106) u122 122),Z6002,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3001 57),Z7135,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4312,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1500,Z5357,Z1500,Z1500⟩,⟨Z2345,Z6374,Z2345,Z2345⟩,⟨Z3237,(R Z7296 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3581,(R (R Z7460 u16 16) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4672 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5672,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2663,(R Z6786 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z263 78),Z3806,Z7649,(R u78 Z263 78)⟩,⟨Z1169,(R (R Z4975 u79 79) u120 120),Z1169,Z1169⟩,⟨(R u103 Z2018 103),(R Z5824 u120 120),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2806,Z6973,Z2806,Z2806⟩⟩,⟨⟨Z500,(R Z4115 u79 79),(R Z7839 u64 64),Z500⟩,⟨(R u91 Z1377 91),Z5232,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2223,Z6130,Z2223,Z2223⟩,⟨Z3072,Z7182,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z703 78),Z4412,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1556 32),(R Z5393 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u106 Z2391 106),Z6502,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7353,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3633,(R Z7481 u16 16),(R u4 Z144 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4700,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1864 68),(R Z5688 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2701,Z6835,Z2701,Z2701⟩⟩,⟨⟨Z334,Z3862,Z7695,Z334⟩,⟨(R u86 Z1211 86),(R Z5026 u79 79),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2052 u39 39),(R Z5842 u112 112),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2881 u64 64),Z7032,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4228 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1406 32),(R Z5288 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2242,Z6254,Z2242,Z2242⟩,⟨(R Z3099 u122 122),(R Z7200 u16 16),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u1 Z814 1),Z4504,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1611 32),Z5409,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u103 Z2438 103),Z6602,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3353,(R Z7402 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3696,(R Z7538 u64 64),(R u68 Z163 68)⟩,⟨(R u86 Z1117 86),Z4727,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1931,Z5705,Z1931,Z1931⟩,⟨(R u53 Z2731 53),(R Z6900 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3885,(R Z7747 u64 64),(R u68 Z379 68)⟩,⟨Z1290,(R Z5042 u79 79),Z1290,Z1290⟩,⟨(R u121 Z2125 121),Z5860,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R Z7076 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4278,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1469,(R Z5309 u120 120),Z1469,Z1469⟩,⟨(R u106 Z2284 106),(R Z6322 u16 16),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3180 u64 64),Z7261,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u86 Z901 86),Z4612,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1715,Z5531,Z1715,Z1715⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6668,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R Z7425 u16 16),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R Z7430 u16 16),(R u1 Z5 1)⟩,⟨Z924,(R Z4622 u112 112),Z924,Z924⟩,⟨(R Z1736 u42 42),Z5556,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2576,(R Z6686 u64 64),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z168 68),Z3727,Z7567,(R u68 Z168 68)⟩,⟨(R u86 Z1123 86),(R Z4923 u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1945,Z5791,Z1945,Z1945⟩,⟨(R u117 Z2738 117),Z6913,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4055 u79 79),Z7763,(R u1 Z398 1)⟩,⟨Z1300,(R (R Z5047 u79 79) u120 120),Z1300,Z1300⟩,⟨(R u106 Z2166 106),(R Z5865 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2943 121),(R (R Z7081 u16 16) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4290,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1474,Z5332,Z1474,Z1474⟩,⟨Z2316,(R Z6334 u16 16),Z2316,Z2316⟩,⟨Z3199,Z7278,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7449 u16 16),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z4650 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1790 u39 39),Z5575,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2635,Z6762,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3763,Z7633,(R u65 Z213 65)⟩,⟨Z1155,(R Z4947 u79 79),Z1155,Z1155⟩,⟨Z1976,(R Z5812 u120 120),Z1976,Z1976⟩,⟨(R u53 Z2755 53),(R Z6938 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4096 u79 79) u112 112),(R Z7817 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1338 u122 122),Z5203,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨(R u121 Z3026 121),Z7161,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4390,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u86 Z1531 86),Z5362,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2351,Z6422,Z2351,Z2351⟩,⟨Z3247,(R Z7302 u16 16),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,(R Z7466 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4680 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5677,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2669,(R Z6791 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z281,Z3829,Z7663,Z281⟩,⟨Z1179,(R Z4994 u79 79),Z1179,Z1179⟩,⟨(R u103 Z2025 103),Z5831,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2819 53),Z7003,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4120 u79 79),(R Z7848 u64 64),(R u91 Z529 91)⟩,⟨(R u91 Z1385 91),(R Z5251 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2230,(R Z6168 u64 64),Z2230,Z2230⟩,⟨(R Z3078 u64 64),(R Z7189 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z719,Z4478,Z719,Z719⟩,⟨Z1567,(R Z5398 u112 112),Z1567,Z1567⟩,⟨Z2402,Z6548,Z2402,Z2402⟩,⟨Z3319,Z7367,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3642,(R Z7486 u16 16),(R u4 Z151 4)⟩,⟨(R u117 Z1069 117),(R Z4710 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),Z5693,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2715 u120 120),(R Z6855 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3874,Z7719,(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),(R Z5031 u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5848 u112 112) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2916 57),Z7047,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4240 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1424 91),(R (R Z5294 u112 112) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2252,(R Z6298 u16 16),Z2252,Z2252⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7228,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4511,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5414 u120 120),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2455,Z6622,Z2455,Z2455⟩,⟨Z3373,(R Z7409 u16 16),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,(R Z7434 u16 16),(R u1 Z11 1)⟩,⟨(R Z941 u27 27),Z4630,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1743 106),Z5561,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2585,(R Z6706 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z172 68),Z3735,Z7586,(R u68 Z172 68)⟩,⟨(R u86 Z1127 86),(R (R Z4930 u79 79) u112 112),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1954,Z5795,Z1954,Z1954⟩,⟨(R u117 Z2742 117),Z6920,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4065 u79 79),Z7778,(R u65 Z422 65)⟩,⟨Z1310,(R (R Z5051 u79 79) u120 120),Z1310,Z1310⟩,⟨(R u106 Z2173 106),(R Z5869 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2948 57),Z7112,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4300 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1485,(R Z5336 u120 120),Z1485,Z1485⟩,⟨Z2321,(R Z6342 u16 16),Z2321,Z2321⟩,⟨(R Z3207 u122 122),Z7285,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R Z7453 u16 16),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z4658 u112 112) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z5579,Z1805,Z1805⟩,⟨Z2648,(R Z6779 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z225,Z3780,(R Z7642 u64 64),Z225⟩,⟨Z1161,(R Z4951 u79 79),Z1161,Z1161⟩,⟨(R u103 Z2008 103),Z5816,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2761 53),(R Z6943 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4105 u79 79) u120 120),(R Z7826 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1369 91),Z5223,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2215,Z6094,Z2215,Z2215⟩,⟨(R u121 Z3036 121),(R Z7169 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4400,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1536 78),(R Z5386 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2374 u14 14) u42 42),Z6456,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3258,(R (R Z7306 u16 16) u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,(R Z7472 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z4686,Z1023,Z1023⟩,⟨(R u68 Z1853 68),Z5681,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2679,Z6819,Z2679,Z2679⟩⟩,⟨⟨(R Z303 u39 39),Z3833,(R Z7677 u64 64),(R Z303 u39 39)⟩,⟨(R u32 Z1187 32),(R Z4999 u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u103 Z2029 103),Z5835,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2845 117),(R Z7008 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4200,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1389 91),Z5277,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2235,Z6206,Z2235,Z2235⟩,⟨Z3086,(R Z7193 u16 16),Z3086,Z3086⟩⟩,⟨⟨Z723,(R Z4488 u112 112),Z723,Z723⟩,⟨(R u91 Z1590 91),(R Z5402 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2408,Z6560,Z2408,Z2408⟩,⟨Z3327,(R Z7394 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,Z7501,(R u4 Z155 4)⟩,⟨(R u86 Z1107 86),(R Z4715 u120 120),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 Z1907 117),Z5697,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),(R Z6873 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3878,(R Z7731 u64 64),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R Z5035 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),(R Z5852 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2922 57),(R Z7069 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z595,Z4246,Z595,Z595⟩,⟨Z1436,(R Z5299 u120 120),Z1436,Z1436⟩,⟨(R Z2268 u42 42),(R Z6308 u16 16),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4594 u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1689 65),Z5523,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2475 u64 64),Z6634,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3382,(R Z7413 u16 16),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R Z7440 u16 16),(R u1 Z15 1)⟩,⟨(R u91 Z952 91),(R Z4635 u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u106 Z1755 106),Z5565,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2605,(R Z6716 u16 16),Z2605,Z2605⟩⟩,⟨⟨(R u1 Z176 1),Z3745,Z7619,(R u1 Z176 1)⟩,⟨Z1134,(R Z4935 u79 79),Z1134,Z1134⟩,⟨Z1965,(R Z5799 u112 112),Z1965,Z1965⟩,⟨(R u117 Z2747 117),Z6930,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4076 u79 79),(R Z7793 u64 64),(R u65 Z430 65)⟩,⟨Z1316,(R Z5055 u79 79),Z1316,Z1316⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z5970 u16 16),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2955 57),(R Z7127 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4306,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1497,Z5354,Z1497,Z1497⟩,⟨Z2336,Z6358,Z2336,Z2336⟩,⟨(R Z3233 u64 64),(R Z7292 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3546,(R Z7457 u16 16),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z4666 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R Z5583 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,(R Z6783 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3799,Z7646,(R (R Z253 u14 14) u22 22)⟩,⟨Z1165,(R (R Z4972 u79 79) u112 112),Z1165,Z1165⟩,⟨(R u103 Z2012 103),(R Z5820 u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2787 117),(R Z6970 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4112 u79 79),(R Z7832 u64 64),(R u106 Z482 106)⟩,⟨(R u91 Z1374 91),Z5229,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2220,(R Z6112 u16 16),Z2220,Z2220⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7173 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4406 u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5390 u112 112),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2382,(R Z6490 u64 64),Z2382,Z2382⟩,⟨Z3291,Z7337,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3619,(R Z7476 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4694 u120 120),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1860 68),Z5685,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,(R Z6828 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u103 Z317 103),Z3859,(R Z7686 u64 64),(R u103 Z317 103)⟩,⟨(R u32 Z1202 32),(R (R Z5022 u79 79) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2046,(R (R Z5839 u112 112) u120 120),Z2046,Z2046⟩,⟨Z2875,Z7025,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z561 4),Z4222,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1393 91),Z5283,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2239,(R Z6232 u64 64),Z2239,Z2239⟩,⟨Z3096,(R Z7197 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R Z729 u16 16),(R Z4498 u120 120),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5406,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2417,Z6570,Z2417,Z2417⟩,⟨Z3341,(R Z7399 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3690,Z7518,(R u68 Z160 68)⟩,⟨(R u86 Z1114 86),Z4722,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1914 117),(R Z5702 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),(R Z6883 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3882,Z7738,(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R Z5039 u79 79) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5857 u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2935 121),(R Z7073 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z615,Z4260,Z615,Z615⟩,⟨Z1459,Z5305,Z1459,Z1459⟩,⟨Z2276,(R Z6316 u16 16),Z2276,Z2276⟩,⟨Z3158,Z7254,Z3158,Z3158⟩⟩,⟨⟨(R Z890 u22 22),Z4604,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u65 Z1703 65),(R Z5528 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6658,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,(R (R Z7422 u16 16) u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7444 u16 16),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),Z4645,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1779,(R Z5570 u112 112),Z1779,Z1779⟩,⟨(R Z2611 u122 122),Z6742,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3758,Z7628,(R u65 Z206 65)⟩,⟨Z1146,(R Z4943 u79 79),Z1146,Z1146⟩,⟨Z1972,Z5806,Z1972,Z1972⟩,⟨(R u117 Z2751 117),(R Z6934 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4092 u79 79),Z7806,(R Z461 u14 14)⟩,⟨Z1325,Z5199,Z1325,Z1325⟩,⟨(R (R u106 Z2188 106) u122 122),Z6006,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z3002 57),(R Z7136 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4374,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1501 32),Z5358,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2346,Z6386,Z2346,Z2346⟩,⟨Z3243,(R Z7297 u16 16),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,(R Z7461 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4674,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R Z5673 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,(R Z6787 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u86 Z264 86),Z3823,Z7650,(R u86 Z264 86)⟩,⟨Z1172,(R Z4976 u79 79),Z1172,Z1172⟩,⟨(R u103 Z2020 103),Z5825,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2807 53),Z6976,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z506,(R Z4116 u79 79),(R Z7841 u64 64),Z506⟩,⟨(R u91 Z1378 91),Z5233,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2224,Z6138,Z2224,Z2224⟩,⟨(R Z3073 u64 64),Z7184,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4414,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1557 32),Z5394,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6530 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7359,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3635,(R (R Z7482 u16 16) u64 64),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),Z4702,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R (R Z5689 u112 112) u120 120),Z1871,Z1871⟩,⟨Z2706,(R Z6838 u64 64),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z335 4),Z3864,(R Z7696 u64 64),(R u4 Z335 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5027 u79 79),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2053 u39 39),(R (R Z5843 u112 112) u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2883 u64 64),(R Z7033 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4230,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1407 32),Z5289,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2247,Z6262,Z2247,Z2247⟩,⟨(R Z3100 u122 122),(R (R Z7201 u16 16) u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u65 Z840 65),Z4506,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),Z5410,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2439,Z6606,Z2439,Z2439⟩,⟨Z3355,(R Z7403 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,Z7555,(R u68 Z164 68)⟩,⟨(R u86 Z1118 86),Z4728,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1935,Z5706,Z1935,Z1935⟩,⟨(R u53 Z2732 53),(R Z6902 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z384,Z3886,(R Z7753 u64 64),Z384⟩,⟨Z1293,(R (R Z5043 u79 79) u120 120),Z1293,Z1293⟩,⟨(R u121 Z2126 121),Z5861,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),(R Z7077 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4282,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1470,Z5310,Z1470,Z1470⟩,⟨(R Z2293 u112 112),(R Z6326 u16 16),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3181 u64 64),Z7262,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u86 Z903 86),Z4614,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1718,Z5551,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6669 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R Z7426 u16 16),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R Z7431 u16 16),(R u1 Z7 1)⟩,⟨Z930,(R Z4624 u112 112),Z930,Z930⟩,⟨(R Z1737 u42 42),Z5557,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2581,Z6694,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z169 68),Z3729,Z7568,(R u68 Z169 68)⟩,⟨(R u86 Z1124 86),(R Z4925 u79 79),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1948,(R Z5792 u120 120),Z1948,Z1948⟩,⟨(R u117 Z2739 117),Z6915,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4056 u79 79),(R Z7765 u64 64),(R u65 Z415 65)⟩,⟨Z1302,(R Z5048 u79 79),Z1302,Z1302⟩,⟨(R u106 Z2167 106),Z5866,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2944 121),Z7092,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z645,Z4291,Z645,Z645⟩,⟨Z1476,(R Z5333 u112 112),Z1476,Z1476⟩,⟨Z2318,(R Z6336 u16 16),Z2318,Z2318⟩,⟨Z3200,Z7279,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R Z7450 u16 16),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z4652 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1794,Z5576,Z1794,Z1794⟩,⟨Z2645,(R Z6764 u16 16),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z214 65),Z3775,Z7635,(R u65 Z214 65)⟩,⟨Z1156,(R (R Z4948 u79 79) u120 120),Z1156,Z1156⟩,⟨(R u103 Z2004 103),(R Z5813 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2756 53),(R Z6940 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4098 u79 79),Z7818,(R u78 Z467 78)⟩,⟨(R Z1339 u122 122),(R Z5204 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2207,Z6070,Z2207,Z2207⟩,⟨(R u121 Z3027 121),(R Z7162 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4392,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1532 78),Z5382,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2356,(R Z6446 u64 64),Z2356,Z2356⟩,⟨Z3254,(R Z7303 u16 16),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,(R (R Z7467 u16 16) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z4682,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z5678,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,(R (R Z6792 u16 16) u64 64),Z2671,Z2671⟩⟩,⟨⟨Z289,Z3830,(R Z7666 u64 64),Z289⟩,⟨Z1180,(R (R Z4995 u79 79) u112 112),Z1180,Z1180⟩,⟨(R u103 Z2026 103),(R Z5832 u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2821 53),Z7005,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 Z535 91),Z4190,(R Z7850 u64 64),(R u91 Z535 91)⟩,⟨(R u91 Z1386 91),Z5255,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2232,(R Z6174 u16 16),Z2232,Z2232⟩,⟨Z3083,(R Z7190 u16 16),Z3083,Z3083⟩⟩,⟨⟨Z720,Z4482,Z720,Z720⟩,⟨Z1568,(R (R Z5399 u112 112) u120 120),Z1568,Z1568⟩,⟨Z2404,Z6552,Z2404,Z2404⟩,⟨Z3321,Z7368,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3644,(R (R Z7487 u16 16) u64 64),(R u4 Z152 4)⟩,⟨(R u86 Z1103 86),(R Z4712 u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5694 u120 120),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2716,(R Z6862 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z353 4),Z3875,(R Z7722 u64 64),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5032 u79 79) u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2083,(R (R Z5849 u112 112) u120 120),Z2083,Z2083⟩,⟨(R u57 Z2917 57),(R Z7052 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4242,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1429 91),(R Z5295 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2264 u42 42),(R Z6302 u16 16),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7229,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4512,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5415,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2456,(R Z6626 u64 64),Z2456,Z2456⟩,⟨Z3375,(R (R Z7410 u16 16) u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,(R Z7435 u16 16),(R u1 Z12 1)⟩,⟨(R Z942 u27 27),Z4632,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1744,(R Z5562 u120 120),Z1744,Z1744⟩,⟨Z2598,(R Z6708 u64 64),Z2598,Z2598⟩⟩,⟨⟨(R u68 Z173 68),Z3738,(R Z7587 u64 64),(R u68 Z173 68)⟩,⟨(R u86 Z1128 86),(R Z4932 u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1961,(R Z5796 u112 112),Z1961,Z1961⟩,⟨(R u117 Z2743 117),Z6923,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4067 u79 79),(R Z7786 u64 64),(R u65 Z424 65)⟩,⟨Z1311,(R (R Z5052 u79 79) u120 120),Z1311,Z1311⟩,⟨(R u106 Z2175 106),(R Z5870 u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2950 57),(R Z7117 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4302,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1487,Z5337,Z1487,Z1487⟩,⟨Z2325,(R Z6344 u16 16),Z2325,Z2325⟩,⟨(R Z3209 u122 122),Z7288,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7454 u16 16),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z4660 u112 112) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1808 103),Z5580,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2649,(R Z6780 u16 16),Z2649,Z2649⟩⟩,⟨⟨Z228,Z3786,Z7643,Z228⟩,⟨Z1162,(R Z4967 u79 79),Z1162,Z1162⟩,⟨(R u103 Z2009 103),(R Z5817 u112 112),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2784 117),(R Z6944 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4106 u79 79) u120 120),Z7828,(R u106 Z476 106)⟩,⟨(R u91 Z1370 91),Z5226,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2216,(R Z6098 u64 64),Z2216,Z2216⟩,⟨(R u121 Z3037 121),Z7170,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4402,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5387,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u106 Z2379 106),Z6462,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3259,Z7317,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3614,(R (R Z7473 u16 16) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4688,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),Z5682,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,Z6821,Z2681,Z2681⟩⟩,⟨⟨(R Z304 u39 39),Z3837,(R Z7681 u64 64),(R Z304 u39 39)⟩,⟨(R u32 Z1190 32),(R Z5000 u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2030,Z5836,Z2030,Z2030⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7015 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4206,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1390 91),(R Z5278 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2236,Z6210,Z2236,Z2236⟩,⟨Z3087,(R Z7194 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z724,Z4490,Z724,Z724⟩,⟨(R u91 Z1592 91),Z5403,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2411,Z6562,Z2411,Z2411⟩,⟨Z3331,(R Z7396 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3672,Z7502,(R u4 Z156 4)⟩,⟨(R u86 Z1108 86),(R Z4716 u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5698 u120 120),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2722 53),Z6876,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3879,(R Z7732 u64 64),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5036 u79 79) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5853 u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2927 57),(R Z7070 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z599,Z4248,Z599,Z599⟩,⟨(R Z1446 u96 96),Z5300,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u106 Z2270 106),(R Z6310 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7247 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4596 u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u65 Z1692 65),Z5524,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6638,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3384,(R Z7414 u16 16),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3462,(R Z7441 u16 16),(R u1 Z16 1)⟩,⟨(R u91 Z954 91),(R Z4636 u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1761,(R Z5567 u112 112),Z1761,Z1761⟩,⟨(R Z2607 u122 122),(R Z6733 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3749,Z7621,(R u1 Z180 1)⟩,⟨Z1135,(R Z4936 u79 79),Z1135,Z1135⟩,⟨Z1966,(R Z5800 u112 112),Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R Z6931 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4086 u79 79),(R Z7795 u64 64),(R u65 Z431 65)⟩,⟨Z1317,(R Z5056 u79 79),Z1317,Z1317⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5972 u16 16),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z2999,Z7132,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z685 78),Z4308,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1498,Z5355,Z1498,Z1498⟩,⟨Z2342,Z6362,Z2342,Z2342⟩,⟨(R Z3234 u64 64),(R Z7293 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R Z7458 u16 16),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z4668 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5584,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,(R Z6784 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3801,Z7647,(R (R Z254 u14 14) u22 22)⟩,⟨Z1166,(R Z4973 u79 79),Z1166,Z1166⟩,⟨(R u103 Z2013 103),(R Z5821 u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6971,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4113 u79 79),(R Z7836 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1375 91),Z5230,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2221,Z6114,Z2221,Z2221⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7176,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4407 u120 120),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1553,Z5391,Z1553,Z1553⟩,⟨(R u78 Z2383 78),(R Z6492 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7342 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3620,(R Z7477 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4695 u120 120),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1862 68),Z5686,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2696,Z6831,Z2696,Z2696⟩⟩,⟨⟨(R u103 Z323 103),Z3860,(R Z7687 u64 64),(R u103 Z323 103)⟩,⟨(R Z1205 u22 22),(R Z5024 u79 79),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2047,(R Z5840 u112 112),Z2047,Z2047⟩,⟨Z2878,(R Z7026 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z566 4),Z4224,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,(R Z5285 u112 112),Z1394,Z1394⟩,⟨Z2240,(R Z6234 u16 16),Z2240,Z2240⟩,⟨Z3097,(R Z7198 u16 16),Z3097,Z3097⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4500 u120 120),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1607 32),Z5407,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2420,Z6592,Z2420,Z2420⟩,⟨Z3351,(R Z7400 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3691,Z7528,(R u68 Z161 68)⟩,⟨(R u86 Z1115 86),Z4724,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u117 Z1917 117),(R Z5703 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),(R Z6886 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3883,(R Z7740 u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z5040 u79 79) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R Z5858 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),(R Z7074 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z618,Z4266,Z618,Z618⟩,⟨Z1461,(R Z5307 u120 120),Z1461,Z1461⟩,⟨Z2278,(R Z6318 u16 16),Z2278,Z2278⟩,⟨Z3175,(R Z7256 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u86 Z895 86),(R Z4606 u120 120),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1706,Z5529,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6664,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R Z7423 u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7445 u16 16),(R u65 Z21 65)⟩,⟨Z966,Z4646,Z966,Z966⟩,⟨(R Z1787 u39 39),(R Z5571 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2613,Z6746,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3759,(R Z7629 u64 64),(R u65 Z207 65)⟩,⟨Z1151,(R Z4944 u79 79),Z1151,Z1151⟩,⟨Z1973,(R Z5807 u120 120),Z1973,Z1973⟩,⟨(R u117 Z2752 117),(R Z6935 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4093 u79 79) u112 112),(R Z7807 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨Z1328,Z5200,Z1328,Z1328⟩,⟨Z2189,Z6014,Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7143,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4376,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1504 32),(R Z5359 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2347,(R Z6398 u64 64),Z2347,Z2347⟩,⟨Z3244,(R Z7298 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,(R Z7462 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4676,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5674,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,(R Z6788 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3826,(R Z7651 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1176,(R Z4977 u79 79),Z1176,Z1176⟩,⟨(R u103 Z2021 103),Z5826,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2808 53),(R Z6981 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4117 u79 79),(R Z7842 u64 64),(R Z514 u27 27)⟩,⟨(R u91 Z1379 91),Z5234,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2225,Z6142,Z2225,Z2225⟩,⟨(R Z3074 u64 64),Z7186,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z716,Z4416,Z716,Z716⟩,⟨(R u32 Z1561 32),Z5395,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6532 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7361 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3637,(R Z7483 u16 16),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),Z4704,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1877 53),(R Z5690 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2707,Z6839,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z340 4),Z3866,(R Z7704 u64 64),(R u4 Z340 4)⟩,⟨Z1235,(R Z5028 u79 79),Z1235,Z1235⟩,⟨Z2056,(R Z5844 u112 112),Z2056,Z2056⟩,⟨(R Z2884 u64 64),(R Z7035 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4232,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u27 27),Z5290,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2248,Z6266,Z2248,Z2248⟩,⟨(R Z3101 u122 122),Z7220,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u65 Z843 65),Z4508,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5411,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u103 Z2441 103),Z6610,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3357,(R Z7405 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,(R Z7556 u64 64),(R u68 Z165 68)⟩,⟨(R u86 Z1119 86),Z4730,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z6905,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,Z3970,Z7755,Z387⟩,⟨Z1294,(R Z5044 u79 79),Z1294,Z1294⟩,⟨(R u121 Z2128 121),Z5862,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),(R Z7078 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4284,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1471,Z5311,Z1471,Z1471⟩,⟨Z2295,(R Z6328 u16 16),Z2295,Z2295⟩,⟨(R Z3182 u64 64),Z7263,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u86 Z908 86),Z4616,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1724,(R Z5552 u112 112),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6670 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,(R Z7427 u16 16),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3427,(R Z7432 u16 16),(R u1 Z8 1)⟩,⟨(R Z938 u27 27),Z4626,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1738 u42 42),Z5558,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2582,(R Z6698 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z170 68),Z3732,Z7576,(R u68 Z170 68)⟩,⟨(R u86 Z1125 86),(R Z4928 u79 79),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1949,Z5793,Z1949,Z1949⟩,⟨(R u117 Z2740 117),(R Z6916 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4058 u79 79),(R Z7767 u64 64),(R u65 Z418 65)⟩,⟨Z1305,(R Z5049 u79 79),Z1305,Z1305⟩,⟨(R u106 Z2169 106),Z5867,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7107,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z651 u79 79),Z4296,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1479,Z5334,Z1479,Z1479⟩,⟨Z2319,(R Z6338 u16 16),Z2319,Z2319⟩,⟨(R Z3205 u122 122),Z7281,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,(R Z7451 u16 16),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z4654 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1802 103),(R Z5577 u120 120),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2646,Z6776,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z218 65),Z3776,Z7637,(R u65 Z218 65)⟩,⟨Z1158,(R Z4949 u79 79),Z1158,Z1158⟩,⟨(R u103 Z2005 103),Z5814,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2758 53),(R Z6941 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4100 u79 79),Z7819,(R u106 Z470 106)⟩,⟨(R Z1340 u122 122),Z5205,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2210,Z6074,Z2210,Z2210⟩,⟨(R u121 Z3028 121),Z7165,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4394 u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5383 u112 112),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2362,(R Z6448 u64 64),Z2362,Z2362⟩,⟨Z3256,(R Z7304 u16 16),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z7468 u16 16),Z88⟩,⟨(R u68 Z1016 68),Z4683,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z5679,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,Z6798,Z2677,Z2677⟩⟩,⟨⟨Z295,Z3831,(R Z7672 u64 64),Z295⟩,⟨Z1181,(R Z4997 u79 79),Z1181,Z1181⟩,⟨(R u103 Z2027 103),(R Z5833 u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2843 117),Z7006,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4192,(R Z7851 u64 64),(R Z541 u79 79)⟩,⟨(R u91 Z1387 91),Z5256,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2233,(R Z6176 u16 16),Z2233,Z2233⟩,⟨Z3084,(R Z7191 u16 16),Z3084,Z3084⟩⟩,⟨⟨Z721,Z4484,Z721,Z721⟩,⟨Z1569,(R Z5400 u112 112),Z1569,Z1569⟩,⟨Z2405,Z6554,Z2405,Z2405⟩,⟨Z3323,(R Z7369 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,(R (R Z7488 u16 16) u64 64),(R u4 Z153 4)⟩,⟨(R u86 Z1104 86),(R Z4713 u120 120),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1903 117),Z5695,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2717 u120 120),Z6869,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z361 68),Z3876,Z7727,(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z5033 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z5850 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z7065,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4243,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1430 91),(R Z5296 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2265 u42 42),(R Z6304 u16 16),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7232,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z859,Z4590,Z859,Z859⟩,⟨Z1659,Z5416,Z1659,Z1659⟩,⟨Z2459,(R Z6628 u64 64),Z2459,Z2459⟩,⟨Z3376,(R Z7411 u16 16),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3443,(R Z7436 u16 16),(R u1 Z13 1)⟩,⟨(R u91 Z948 91),(R Z4633 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u106 Z1746 106),Z5563,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2599,(R Z6710 u64 64),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z174 68),Z3739,(R Z7596 u64 64),(R u68 Z174 68)⟩,⟨Z1129,(R (R Z4933 u79 79) u120 120),Z1129,Z1129⟩,⟨Z1962,(R Z5797 u112 112),Z1962,Z1962⟩,⟨(R u117 Z2744 117),Z6926,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4068 u79 79),(R Z7790 u64 64),(R u65 Z427 65)⟩,⟨Z1313,(R (R Z5053 u79 79) u120 120),Z1313,Z1313⟩,⟨(R u106 Z2177 106),(R Z5871 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2951 57),Z7118,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4303,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1495,Z5338,Z1495,Z1495⟩,⟨Z2330,(R (R Z6346 u16 16) u64 64),Z2330,Z2330⟩,⟨Z3211,(R Z7289 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R Z7455 u16 16),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z4662 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R Z5581 u120 120),Z1815,Z1815⟩,⟨Z2658,(R Z6781 u16 16),Z2658,Z2658⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3787,Z7644,(R (R Z249 u14 14) u22 22)⟩,⟨Z1163,(R Z4970 u79 79),Z1163,Z1163⟩,⟨(R u103 Z2010 103),(R Z5818 u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2785 117),(R (R Z6945 u16 16) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4107 u79 79) u120 120),(R Z7829 u64 64),(R u78 Z478 78)⟩,⟨(R u91 Z1372 91),Z5227,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2217,(R Z6100 u64 64),Z2217,Z2217⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7171 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4404,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u86 Z1544 86),Z5388,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u106 Z2380 106),Z6470,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3261,Z7333,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3615,(R Z7474 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z4690,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),(R Z5683 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2684,Z6823,Z2684,Z2684⟩⟩,⟨⟨(R Z306 u39 39),Z3854,Z7682,(R Z306 u39 39)⟩,⟨(R u32 Z1191 32),(R Z5001 u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2042,Z5837,Z2042,Z2042⟩,⟨(R u117 Z2847 117),(R Z7021 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4208,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1391 91),(R Z5281 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2237,Z6214,Z2237,Z2237⟩,⟨Z3088,(R Z7195 u16 16),Z3088,Z3088⟩⟩,⟨⟨Z725,Z4494,Z725,Z725⟩,⟨Z1594,(R Z5404 u120 120),Z1594,Z1594⟩,⟨Z2413,(R Z6566 u64 64),Z2413,Z2413⟩,⟨Z3337,(R Z7397 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,Z7510,(R u4 Z157 4)⟩,⟨(R u86 Z1110 86),(R Z4718 u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5699,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2724 53),(R Z6880 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,Z7733,(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5037 u79 79) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5855,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2928 57),(R Z7071 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z611,Z4250,Z611,Z611⟩,⟨Z1447,(R Z5303 u120 120),Z1447,Z1447⟩,⟨(R u106 Z2271 106),(R Z6312 u16 16),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7248,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z888,Z4598,Z888,Z888⟩,⟨(R u65 Z1694 65),(R Z5525 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6642,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3385,(R Z7417 u16 16),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3465,(R Z7442 u16 16),(R u1 Z17 1)⟩,⟨Z956,Z4640,Z956,Z956⟩,⟨Z1765,(R (R Z5568 u112 112) u120 120),Z1765,Z1765⟩,⟨(R Z2608 u122 122),Z6734,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3754,(R Z7622 u64 64),(R u1 Z186 1)⟩,⟨Z1137,(R Z4938 u79 79),Z1137,Z1137⟩,⟨Z1968,(R Z5801 u112 112),Z1968,Z1968⟩,⟨(R u117 Z2749 117),(R Z6932 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z436,(R Z4088 u79 79),(R Z7796 u64 64),Z436⟩,⟨Z1319,Z5194,Z1319,Z1319⟩,⟨(R (R u106 Z2186 106) u122 122),Z5998,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z3000 57),Z7134,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4310,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1499,(R Z5356 u112 112),Z1499,Z1499⟩,⟨Z2344,Z6370,Z2344,Z2344⟩,⟨(R Z3235 u64 64),(R Z7295 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3566,(R Z7459 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4670 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5586,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,(R Z6785 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3803,Z7648,(R u86 (R u78 Z262 78) 86)⟩,⟨Z1167,(R Z4974 u79 79),Z1167,Z1167⟩,⟨(R u103 Z2014 103),(R Z5822 u112 112),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6972,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z493,(R Z4114 u79 79),Z7838,Z493⟩,⟨(R u91 Z1376 91),(R Z5231 u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2222,Z6126,Z2222,Z2222⟩,⟨Z3052,Z7179,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z702 78),(R Z4408 u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1555 32),Z5392,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u78 Z2384 78),Z6494,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7350,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3632,(R (R Z7478 u16 16) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4696 u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1863 68),(R Z5687 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2700,Z6833,Z2700,Z2700⟩⟩,⟨⟨(R Z328 u79 79),Z3861,Z7693,(R Z328 u79 79)⟩,⟨(R u86 Z1209 86),(R (R Z5025 u79 79) u120 120),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2050,(R Z5841 u112 112),Z2050,Z2050⟩,⟨(R Z2880 u64 64),(R Z7030 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4226 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1405 32),Z5287,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2241,(R Z6236 u16 16),Z2241,Z2241⟩,⟨Z3098,(R Z7199 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z811,Z4502,Z811,Z811⟩,⟨(R u32 Z1608 32),(R Z5408 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2423 u39 39),(R Z6600 u64 64),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3352,(R Z7401 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3692,(R Z7530 u64 64),(R u68 Z162 68)⟩,⟨(R u86 Z1116 86),Z4726,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1924,(R Z5704 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z6895,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,Z7744,(R u68 Z378 68)⟩,⟨Z1288,(R (R Z5041 u79 79) u112 112),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R Z5859 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R Z7075 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4268,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1464,(R Z5308 u120 120),Z1464,Z1464⟩,⟨(R u106 Z2282 106),(R Z6320 u16 16),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3179 u64 64),Z7259,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u86 Z897 86),(R Z4608 u120 120),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1712,Z5530,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6666,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R Z7424 u16 16),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R Z7447 u16 16),(R u65 Z23 65)⟩,⟨Z970,Z4647,Z970,Z970⟩,⟨(R Z1788 u39 39),Z5572,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2623,(R Z6749 u16 16),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3761,(R Z7631 u64 64),(R u65 Z208 65)⟩,⟨Z1152,(R (R Z4945 u79 79) u112 112),Z1152,Z1152⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨Z2753,(R Z6936 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4094 u79 79) u112 112),(R Z7814 u64 64),(R Z464 u42 42)⟩,⟨(R Z1336 u122 122),(R Z5201 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2194,(R Z6028 u64 64),Z2194,Z2194⟩,⟨(R u57 Z3011 57),(R Z7144 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4386,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1507,Z5360,Z1507,Z1507⟩,⟨Z2348,(R Z6400 u64 64),Z2348,Z2348⟩,⟨Z3245,(R Z7299 u16 16),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R Z7464 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4678 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z5675,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2667,(R Z6789 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u78 Z269 78),Z3827,(R Z7659 u64 64),(R u78 Z269 78)⟩,⟨Z1177,(R Z4978 u79 79),Z1177,Z1177⟩,⟨(R u103 Z2023 103),Z5827,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2810 53),(R Z6991 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z515,(R Z4118 u79 79),(R Z7845 u64 64),Z515⟩,⟨(R u91 Z1381 91),Z5249,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2226,Z6146,Z2226,Z2226⟩,⟨(R Z3075 u64 64),(R Z7187 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z717,Z4418,Z717,Z717⟩,⟨(R u32 Z1562 32),Z5396,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u78 Z2394 78),Z6534,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7364,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3639,(R Z7484 u16 16),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),Z4706,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),(R Z5691 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2713 u120 120),Z6844,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3868,Z7706,(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R Z5029 u79 79) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2057 103),(R Z5845 u112 112),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2885 u64 64),(R Z7036 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4236,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1422 91),Z5291,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2249,(R Z6292 u64 64),Z2249,Z2249⟩,⟨(R Z3102 u122 122),(R Z7226 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u65 Z845 65),Z4509,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5412 u120 120),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u103 Z2444 103),Z6614,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3359,(R Z7407 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3725,Z7562,(R u68 Z166 68)⟩,⟨(R u86 Z1120 86),Z4732,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1939,(R Z5789 u112 112),Z1939,Z1939⟩,⟨(R u53 Z2736 53),Z6908,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4053 u79 79),(R Z7758 u64 64),(R u1 Z389 1)⟩,⟨Z1296,(R Z5045 u79 79),Z1296,Z1296⟩,⟨(R u106 Z2163 106),(R Z5863 u120 120),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2941 121),(R Z7079 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4286 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1472,Z5312,Z1472,Z1472⟩,⟨Z2299,(R Z6330 u16 16),Z2299,Z2299⟩,⟨Z3183,(R Z7264 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z914,Z4618,Z914,Z914⟩,⟨(R Z1734 u42 42),Z5554,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2560,(R Z6672 u64 64),Z2560,Z2560⟩,⟨Z3420,(R Z7428 u16 16),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41469 ok41469)
