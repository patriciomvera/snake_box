import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37992 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178785) (lf 140751447654426) (lf 90117)) (node (lf 127005338427555) (lf 15436128358) (lf 127005338427555) (lf 127005338427555)) (node (lf 11732412989545260630046) (lf 1135007169977974838) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608413863) (lf 1044959920468590648) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646745) (lf 3293521) (lf 8560145025396877279270) (lf 1646745)) (node (lf 103915460010125) (lf 126452897726560) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270277) (lf 16107044964) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 7231916387398939181068) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422724115) (lf 3359103) (lf 1153049060707205182) (lf 3422724115)) (node (lf 3959857203) (lf 1144001175227203614) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192721) (lf 1135033558257041510) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056439) (lf 1153029266276384782) (lf 2056439) (lf 2056439))) (node (node (lf 17044242358287) (lf 12080021509) (lf 17044242358287) (lf 17044242358287)) (node (lf 31339772813337) (lf 9298140893534214635566) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438467608) (lf 1022425977131155478) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445872513900345131196) (lf 1044917583901573142) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597575) (lf 3457325) (lf 7674674284960909033504) (lf 1597575)) (node (lf 3825606697) (lf 17046683655) (lf 3825606697) (lf 3825606697)) (node (lf 1597507) (lf 1080980471284629562) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 140752723623998) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797121270128132100) (lf 3539291) (lf 882802290162434096) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 126452763656294) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663115) (lf 116561923539020) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 1153040261258608652) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517546404981246148614) (lf 963857190736281630) (lf 140753058463836) (lf 84023517546404981246148614)) (node (lf 33538930286629) (lf 112161729380396) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586627) (lf 1022431474018287628) (lf 6107586627) (lf 6107586627)) (node (lf 8389566517) (lf 114354578210836) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528793625) (lf 837769595174993974) (lf 53328528793625) (lf 53328528793625)) (node (lf 833265998702641304) (lf 12080414772) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12765696388745191374874) (lf 17181925402) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17114718399) (lf 6789194535126662774806) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1105927) (lf 3178809) (lf 7674737335355692335136) (lf 1105927)) (node (lf 3959808043) (lf 1144026464598868044) (lf 3959808043) (lf 3959808043)) (node (lf 918844288368394372) (lf 139651667968076) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909355) (lf 140752723771472) (lf 909355) (lf 909355))) (node (node (lf 9961448981879765196806) (lf 3359083) (lf 1153024871048380472) (lf 9961448981879765196806)) (node (lf 7010555477762724118670) (lf 102265185058846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 119860995293274) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363505) (lf 720654007852548110) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214797333) (lf 11543830572) (lf 2214797333) (lf 2214797333)) (node (lf 1098979476296319140) (lf 116559776055340) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098997070630109380) (lf 1022425976594284558) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783975) (lf 140748628738068) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476983971) (lf 918836587491065914) (lf 11476983971) (lf 11476983971)) (node (lf 1126004372998078634) (lf 1135023666410520628) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2089175) (lf 1022418281489170468) (lf 2089175) (lf 2089175)) (node (lf 3211529) (lf 7969930271034297679894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335897) (lf 3547567) (lf 1153018272636338212) (lf 335897)) (node (lf 33538393350157) (lf 1080981567239487574) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 138552827412566) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 1152999579327774732) (lf 2056363) (lf 2056363))) (node (node (lf 3288604689) (lf 3375481) (lf 1153029269363392572) (lf 3288604689)) (node (lf 11216124826914660876304) (lf 918821191845249054) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16040730823) (lf 138552693194872) (lf 16040730823) (lf 16040730823)) (node (lf 974965) (lf 6789194530728616263694) (lf 974965) (lf 974965))) (node (node (lf 10404224882845061103626) (lf 837765197262700590) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015777091735) (lf 119858445107246) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 124807723646996) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 972886377069330452) (lf 1007675) (lf 1007675))) (node (node (lf 6641602578041397330052) (lf 1736709) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 138550679928886) (lf 12685058221) (lf 12685058221)) (node (lf 843875) (lf 1044959919260631078) (lf 843875) (lf 843875)) (node (lf 3326223) (lf 140748494503962) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155655) (lf 3326241) (lf 7674584212968361459744) (lf 155655)) (node (lf 8486285992611741450374) (lf 16107044871) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105015911243935) (lf 119859250413626) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076843046387410583718) (lf 140754334187576) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1006739467) (lf 3424599) (lf 140748629180454) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 138547391594592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638143177) (lf 131956831289446) (lf 15638143177) (lf 15638143177)) (node (lf 1135039063399170220) (lf 1153018271025725452) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 12013723795) (lf 3473791) (lf 1153049061109858372) (lf 12013723795)) (node (lf 12282405043) (lf 9298194927933650157598) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755344) (lf 1022395190134030348) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2056419) (lf 972855591012335630) (lf 2056419) (lf 2056419))) (node (node (lf 88521357582479) (lf 918833288956182580) (lf 88521357582479) (lf 88521357582479)) (node (lf 66524279119913) (lf 954863188640710708) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441764505) (lf 1044959918186889238) (lf 119311441764505) (lf 119311441764505)) (node (lf 2089087) (lf 7010483406417541988374) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3211569) (lf 7969840204539308245024) (lf 1335443)) (node (lf 11879653543) (lf 981896878013235276) (lf 11879653543) (lf 11879653543)) (node (lf 13624713411) (lf 8855419042361449857082) (lf 13624713411) (lf 13624713411)) (node (lf 131957033582760) (lf 1022435875822960708) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 13758472331) (lf 3408225) (lf 8560181059691454447664) (lf 13758472331)) (node (lf 105015240155307) (lf 1135039056553410672) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388921869) (lf 1135023668021133388) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 1044913185855012878) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145171) (lf 1035914784774340638) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025198314593337380) (lf 11543511084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916739) (lf 140754333827084) (lf 14295916739) (lf 14295916739)) (node (lf 16443416757) (lf 792721498568917012) (lf 16443416757) (lf 16443416757))) (node (node (lf 1297089471455674392) (lf 12214919222) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 34638710399003) (lf 138550545711156) (lf 34638710399003) (lf 34638710399003)) (node (lf 137453652033738) (lf 1022418281220735008) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304291885296) (lf 1153018271696814102) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 581639) (lf 3309881) (lf 8560226086891635212320) (lf 581639)) (node (lf 12550774955) (lf 14228185184) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 1736804) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 118755510943832) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10671480971) (lf 3375473) (lf 8560172056890246201400) (lf 10671480971)) (node (lf 8781505959783715618958) (lf 14228373534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 119860995489882) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347121) (lf 140747018027022) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5972959257) (lf 963864887183458348) (lf 5972959257) (lf 5972959257)) (node (lf 31339772796951) (lf 1135023665873649708) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587159) (lf 1044959917650018318) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 96763197653012) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 963872583764852794) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 1144013269855141940) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652608213150) (lf 1022431475628900388) (lf 139652608213150) (lf 139652608213150)) (node (lf 3326217) (lf 8560262110191096102934) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3260741) (lf 1153024869706203172) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 119855693725786) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 126458467762266) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 76971988123660) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715087) (lf 3473785) (lf 1153035866433257532) (lf 10805715087)) (node (lf 132503030849705) (lf 981901277603250206) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040730767) (lf 1135024762164019286) (lf 16040730767) (lf 16040730767)) (node (lf 974947) (lf 8560081961807954444302) (lf 974947) (lf 974947))) (node (node (lf 1310860) (lf 116559910576174) (lf 1310860) (lf 1310860)) (node (lf 105015642841239) (lf 131953073193006) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 15234465812) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 1044949469739221012) (lf 2056379) (lf 2056379))) (node (node (lf 810742502202318980) (lf 14362386518) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1135011022429913260) (lf 116560447143990) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 64328477483077) (lf 1022425978875985968) (lf 64328477483077) (lf 64328477483077)) (node (lf 3277077) (lf 936845484885409818) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 7674593220167616217120) (lf 548875)) (node (lf 1384489) (lf 983047) (lf 1384489) (lf 1384489)) (node (lf 140200551833775) (lf 131953878499386) (lf 140200551833775) (lf 140200551833775)) (node (lf 66527500755045) (lf 1022435875286089788) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3227993) (lf 1153022671488221232) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 131950321729636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107521035) (lf 16107110512) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 7969840193544191967244) (lf 7584210991) (lf 7584210991))) (node (node (lf 1243006692703223812) (lf 819742002525945886) (lf 1153049061244076102) (lf 1243006692703223812)) (node (lf 12550856883) (lf 95669054717996) (lf 12550856883) (lf 12550856883)) (node (lf 16174948557) (lf 1022405085738827788) (lf 16174948557) (lf 16174948557)) (node (lf 1859763) (lf 1153049057485979662) (lf 1859763) (lf 1859763))) (node (node (lf 10805829775) (lf 98964972765236) (lf 10805829775) (lf 10805829775)) (node (lf 94300641405253634983526424) (lf 7896044232040197341236) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 977398781112287384) (lf 124806381305882) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1720444884832075838) (lf 1153009475603660822) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1089541) (lf 3375413) (lf 7969849211738563002400) (lf 1089541)) (node (lf 12416524453) (lf 1035940073407561804) (lf 12416524453) (lf 12416524453)) (node (lf 55530505183301) (lf 117661435084876) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957033337000) (lf 1022431477910601798) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 13758734477) (lf 3514795) (lf 1153035865627951152) (lf 13758734477)) (node (lf 131403519221927) (lf 94568603549726) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132727140365) (lf 9372026965513663807564) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454063665) (lf 6051207674188580175886) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026202252887867526) (lf 1144001175697211422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447603) (lf 11543707692) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 1022405085873045518) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 140748226035732) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805829785) (lf 100064618643510) (lf 10805829785) (lf 10805829785)) (node (lf 94905178115550791936065562) (lf 918833286741590068) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057741) (lf 1022431475360464928) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249042672) (lf 1153022669743390742) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1630343) (lf 3473723) (lf 140748226527264) (lf 1630343)) (node (lf 11745452171) (lf 131955623518320) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 16913170556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 127558583386204) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3482023) (lf 936849883737489464) (lf 1187857)) (node (lf 62125695688745) (lf 10604019742) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707800064226900869260) (lf 131955623329888) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789224625) (lf 720654011879129102) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563877015) (lf 1035922481221517356) (lf 14563877015) (lf 14563877015)) (node (lf 34638307680279) (lf 7896017207143898185774) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511405016791359471638) (lf 15233925140) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66528305946681) (lf 140749836845076) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88255274378863047984037892) (lf 102263507648570) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1423205656064114732) (lf 14228570166) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332287299617) (lf 140752723410980) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 1153049058022850582) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187973) (lf 3227975) (lf 140748494962724) (lf 1187973)) (node (lf 95119232770189) (lf 1080983766396960858) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973352521) (lf 139652607492186) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 1153003977374351372) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456909) (lf 3219847) (lf 1153049060572987452) (lf 11879456909)) (node (lf 797232803100295312) (lf 1135023664934125598) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1958031) (lf 9372081016405773746266) (lf 1958031) (lf 1958031)) (node (lf 811059) (lf 7969822180245194080270) (lf 811059) (lf 811059))) (node (node (lf 12617777292) (lf 95666572099630) (lf 12617777292) (lf 12617777292)) (node (lf 135801968320663) (lf 954875282866143278) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 124804636295190) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347548) (lf 127550328897556) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 56628540203047) (lf 14630469639) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705591) (lf 963870383869182006) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678058756990325784612) (lf 1044959919931719728) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211543) (lf 1044936275599491098) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 792721501521838112) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 16912449543) (lf 7046766631) (lf 7046766631)) (node (lf 1144019321196298414) (lf 954875283671449658) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 62129454227529) (lf 140754334220348) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 909820592747806859) (lf 3391835) (lf 855780692398161968) (lf 909820592747806859)) (node (lf 34637904994343) (lf 9060679780) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698520779) (lf 17046683768) (lf 14698520779) (lf 14698520779)) (node (lf 16175194343) (lf 8560181039900245147660) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 10604290078) (lf 140751447752784) (lf 1237015)) (node (lf 12550824083) (lf 8486313016404165951532) (lf 12550824083) (lf 12550824083)) (node (lf 1080978823225868432) (lf 1022418279878557708) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389599349) (lf 1044917583901540372) (lf 8389599349) (lf 8389599349))) (node (node (lf 12819095703) (lf 1080962875676033076) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974297) (lf 14228553780) (lf 101717107974297) (lf 101717107974297)) (node (lf 51133398278219) (lf 124808529051674) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304358887615) (lf 7010510428015306260502) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 565253) (lf 3522869) (lf 7305793446681575456800) (lf 565253)) (node (lf 15637881001) (lf 112159112495180) (lf 15637881001) (lf 15637881001)) (node (lf 11953940561512800755716) (lf 126457528238156) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 892971) (lf 140752723689542) (lf 892971) (lf 892971))) (node (node (lf 25840603750411) (lf 3457381) (lf 1153049059767681072) (lf 25840603750411)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 117661972070486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488242360368) (lf 7674521152677973508110) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 8043699245025388494892) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 1022418280012775438) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 1044925280483049492) (lf 8523800631) (lf 8523800631))) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150620029098) (lf 981901279079645236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14698602655) (lf 140752723378208) (lf 14698602655) (lf 14698602655)) (node (lf 3416479) (lf 8560145016600784257046) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204805) (lf 3277117) (lf 6936768495413189017636) (lf 204805)) (node (lf 1417261) (lf 981902375437156438) (lf 1417261) (lf 1417261)) (node (lf 14430036163) (lf 14362116182) (lf 14430036163) (lf 14430036163)) (node (lf 1958091) (lf 140753059471464) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 3473779) (lf 1044936275599786040) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 138549069316126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027415751) (lf 14228062308) (lf 14027415751) (lf 14027415751)) (node (lf 8892402629997261095088) (lf 8560027918612425900046) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972878685320454294) (lf 1135001673023848492) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 93696104703966975552176150) (lf 102266258800686) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 124806381305876) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466033208) (lf 104459779162132) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 95119098552483) (lf 1080966174210916410) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021045) (lf 12214632502) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401323032608) (lf 1022425978204897318) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211535) (lf 855771894291628058) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253521) (lf 3162443) (lf 1153018272770555942) (lf 1253521)) (node (lf 130304007577765) (lf 1144034161180262490) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399367) (lf 983136) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 6789140486433576091660) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027202705) (lf 3441021) (lf 1153035866567475262) (lf 14027202705)) (node (lf 1080961229026295952) (lf 9298140884738121613342) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62128917192781) (lf 1080990361923141728) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056437) (lf 7674701296663068655630) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121435) (lf 1080959577141149742) (lf 34636831121435) (lf 34636831121435)) (node (lf 9076626847213796245654) (lf 981901278676992046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 1022413882503069718) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852565098911132447113276) (lf 792716001010728982) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120685952419553286) (lf 1106016) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 34638307647519) (lf 1035927976699265078) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563847118798918) (lf 1022424879901212728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 140750239547418) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 140751984590874) (lf 155653)) (node (lf 127005875298467) (lf 15435874311) (lf 127005875298467) (lf 127005875298467)) (node (lf 105015911309487) (lf 112162668904506) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805189808295) (lf 1130531062167699512) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646761) (lf 3342673) (lf 1153025969352065062) (lf 1646761)) (node (lf 130303739076749) (lf 131950321729632) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 983140) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 7674638245168773726220) (lf 16980484301) (lf 16980484301))) (node (node (lf 5570207763) (lf 3383707) (lf 1153035866970128452) (lf 5570207763)) (node (lf 3959873587) (lf 1035914782559731742) (lf 3959873587) (lf 3959873587)) (node (lf 12396716473473078755400) (lf 1144040757646000230) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2023651) (lf 1153030365788028942) (lf 2023651) (lf 2023651))) (node (node (lf 34636696870935) (lf 12080685108) (lf 34636696870935) (lf 34636696870935)) (node (lf 66524279136309) (lf 1135002771931267118) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495359512) (lf 1022431474689376278) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609606975676) (lf 140747554897942) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1204363) (lf 3522861) (lf 8560118000500578123808) (lf 1204363)) (node (lf 7046832169) (lf 17046757502) (lf 7046832169) (lf 7046832169)) (node (lf 4765294659) (lf 116560715776058) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404873) (lf 140754334236734) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797121270329483268) (lf 3277149) (lf 8560172052492199690288) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 126452897874022) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698504387) (lf 116561923571788) (lf 14698504387) (lf 14698504387)) (node (lf 1958119) (lf 140746884349964) (lf 1958119) (lf 1958119))) (node (node (lf 118208171548823) (lf 981871589245796382) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286613) (lf 14228488236) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586579) (lf 124803965747212) (lf 6107586579) (lf 6107586579)) (node (lf 7852564533) (lf 127550328356884) (lf 7852564533) (lf 7852564533))) (node (node (lf 53328528793617) (lf 12214255621) (lf 53328528793617) (lf 53328528793617)) (node (lf 101717040758936) (lf 126455917625396) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696388745191309338) (lf 1022407286104293408) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445881521099734106302) (lf 7010555464011580047382) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 122887) (lf 3211577) (lf 8560181050895361425440) (lf 122887)) (node (lf 3959775243) (lf 117661972357206) (lf 3959775243) (lf 3959775243)) (node (lf 954873085387358340) (lf 14363033686) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 811083) (lf 140754334384208) (lf 811083) (lf 811083))) (node (node (lf 9961448981879698046982) (lf 3391851) (lf 7969849224932702535736) (lf 9961448981879698046982)) (node (lf 8781505959783715651750) (lf 837756398552432670) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 119860995326042) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 792711602964217870) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410069) (lf 918828890909671468) (lf 3825410069) (lf 3825410069)) (node (lf 1098981675319574692) (lf 116559776088108) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134154714497220) (lf 1022431474152505358) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114783959) (lf 828759092217905172) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013854883) (lf 918836587625283642) (lf 12013854883) (lf 12013854883)) (node (lf 1548349) (lf 9371909858729212428340) (lf 1548349) (lf 1548349)) (node (lf 1761439) (lf 1022420480512458788) (lf 1761439) (lf 1761439)) (node (lf 3227913) (lf 936831192039817238) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598041) (lf 3178821) (lf 828752497564123172) (lf 598041)) (node (lf 33538124849165) (lf 1135024762902249558) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528773) (lf 139652339056726) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 738667307118788620) (lf 1663147) (lf 1663147))) (node (node (lf 5436088337) (lf 3408249) (lf 1153030368875036732) (lf 5436088337)) (node (lf 97318524526761) (lf 8486421095098641645598) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027382927) (lf 117654455844950) (lf 14027382927) (lf 14027382927)) (node (lf 958563) (lf 7010555459613533536270) (lf 958563) (lf 958563))) (node (node (lf 10404368998033136959498) (lf 11678031918) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101717107859607) (lf 11677728814) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 124807857881108) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 1044943972181000212) (lf 2072827) (lf 2072827))) (node (node (lf 774711505958748292) (lf 1736837) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 139100905971885) (lf 139650191573046) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 140754334040102) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 1044926379994693658) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3195173) (lf 8560027928508030550048) (lf 548871)) (node (lf 8486322021408760414342) (lf 16107233392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551866543) (lf 12483035194) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 1022424880169648188) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 3490135) (lf 1153049059096592422) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 138547525812320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 15436021862) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7674674273965792755724) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3506559) (lf 1153035867104346182) (lf 14161207443)) (node (lf 12550840499) (lf 9298239963929923944478) (lf 12550840499) (lf 12550840499)) (node (lf 12396716473473078722576) (lf 124803965157388) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056403) (lf 1153040261392826382) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282391) (lf 116560313229364) (lf 105014166282391) (lf 105014166282391)) (node (lf 66524279119897) (lf 819754096281436212) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311374647496) (lf 140754333909014) (lf 119311374647496) (lf 119311374647496)) (node (lf 1720444884832141422) (lf 7674566193072293806102) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597587) (lf 3244337) (lf 846764697050382368) (lf 1597587)) (node (lf 12416524455) (lf 112159112298572) (lf 12416524455) (lf 12416524455)) (node (lf 14161600707) (lf 9298140900131284402234) (lf 14161600707) (lf 14161600707)) (node (lf 1080992019110232232) (lf 124807723843652) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112711552835723) (lf 3440993) (lf 1153030368069730352) (lf 112711552835723)) (node (lf 97318524510351) (lf 138547391594616) (lf 97318524510351) (lf 97318524510351)) (node (lf 42336231399437) (lf 1035940071327170636) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958063) (lf 140747017977870) (lf 1958063) (lf 1958063))) (node (node (lf 118209782210711) (lf 1080950781048127518) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593337364) (lf 11543543852) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 124804099375118) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 882793492458504212) (lf 2023543) (lf 2023543))) (node (node (lf 1297089471455674384) (lf 918834388467810358) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 94905178124558541550665770) (lf 139650057355316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817037) (lf 1022421579755667488) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249059068) (lf 7010591492808599076886) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1171591) (lf 3359035) (lf 1153035864554209312) (lf 1171591)) (node (lf 11611234443) (lf 14228168804) (lf 11611234443) (lf 11611234443)) (node (lf 56630687899719) (lf 15436775526) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 1044959922616074328) (lf 1958125) (lf 1958125))) (node (node (lf 11745222795) (lf 3408241) (lf 1153029269094957112) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 117658348077086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 1135026967092887642) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057660081) (lf 6493974567954688507918) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5973155865) (lf 94566926254124) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930791) (lf 1035922479141126188) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 140752723230734) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 140749299908628) (lf 16577650871) (lf 16577650871))) (node (node (lf 55528357437477) (lf 963872583899070522) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810925) (lf 8855473082258443518004) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800657) (lf 1022435873675477028) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178765) (lf 1153040261929697302) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3342661) (lf 8560145024297365651492) (lf 1253511)) (node (lf 97318390292645) (lf 119855827943514) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416069) (lf 131956025983066) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 1044912086343385100) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 3506553) (lf 972880879779774524) (lf 11879456911)) (node (lf 132503030849681) (lf 116558836531230) (lf 132503030849681) (lf 132503030849681)) (node (lf 1663175) (lf 119854821310554) (lf 1663175) (lf 1663175)) (node (lf 974931) (lf 1153018271159943182) (lf 974931) (lf 974931))) (node (node (lf 1540256) (lf 116559910592558) (lf 1540256) (lf 1540256)) (node (lf 100617327796375) (lf 11677925422) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650887) (lf 127558583386132) (lf 16577650887) (lf 16577650887)) (node (lf 2072701) (lf 140751447654420) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 14362001415) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 116560447176758) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1022431476434206768) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 140749299908634) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 1153012774809681952) (lf 286739)) (node (lf 2751782949) (lf 1106040) (lf 2751782949) (lf 2751782949)) (node (lf 140200551833759) (lf 12483231802) (lf 140200551833759) (lf 140200551833759)) (node (lf 66528037642343) (lf 124807186972732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3277145) (lf 7969840213335401267248) (lf 13624254603)) (node (lf 1433647) (lf 131948912345095) (lf 1433647) (lf 1433647)) (node (lf 12175256454401242972170) (lf 138554572243056) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 8523735143) (lf 1153024868095590412) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182836929063844724740) (lf 837756401035460638) (lf 972891874896052304) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 98967589650476) (lf 12282388643) (lf 12282388643)) (node (lf 14027432081) (lf 1022407284762116108) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 792716001010696212) (lf 1728691) (lf 1728691))) (node (node (lf 12819112095) (lf 98964972798004) (lf 12819112095) (lf 12819112095)) (node (lf 11511308765289750265880) (lf 837768493448773684) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311374549144) (lf 124806918242330) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529086) (lf 6789140491931134230550) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 106501) (lf 3391797) (lf 855771896305139744) (lf 106501)) (node (lf 15637749925) (lf 1035940073541779532) (lf 15637749925) (lf 15637749925)) (node (lf 11953832472922519257092) (lf 119860458373196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909421) (lf 1022435875957178438) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 1153040263674527792) (lf 7527046280383705464964)) (node (lf 105015240155279) (lf 774706003769131038) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132458639373) (lf 1135019264605880396) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510992464) (lf 6493929531958414721038) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7896026205551489900678) (lf 1144001175831429150) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996995749) (lf 138550008840236) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 1022407284896333838) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 792723697592205332) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829777) (lf 1035927978779656246) (lf 10805829777) (lf 10805829777)) (node (lf 94905178124557991190806554) (lf 8486421107193269551156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567305453124927564) (lf 1022435873407041568) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3162371) (lf 8560136009401529499670) (lf 3162371) (lf 3162371)))) (node (node (node (lf 139271) (lf 3506491) (lf 1153049058693939232) (lf 139271)) (node (lf 12550758563) (lf 14228062215) (lf 12550758563) (lf 12550758563)) (node (lf 12027736550504451858438) (lf 17047388286) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941675) (lf 17180680284) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3359091) (lf 8560226100085774745656) (lf 1140973581)) (node (lf 62125695688721) (lf 126454441230366) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062963875027697804) (lf 138552693194848) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303419117745) (lf 1153009475066789902) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416458905) (lf 1080958477495304236) (lf 12416458905) (lf 12416458905)) (node (lf 34638307581975) (lf 100067235512366) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713690646) (lf 124805307432980) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66527500640313) (lf 936852081955274772) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274414891845003001860) (lf 102263641866298) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1423205656064065580) (lf 117659958689846) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1585320401323098192) (lf 140754334023716) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293453) (lf 738678302235164698) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253509) (lf 3260743) (lf 1153049058962374692) (lf 1253509)) (node (lf 103915460059277) (lf 119855693889626) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047094345) (lf 819296) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 8560009903114404757516) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 3375485) (lf 1153030369009254462) (lf 14026940557)) (node (lf 1080961229026328744) (lf 963857188119035934) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1071971074081079438) (lf 126450683117664) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 679987) (lf 8560117990604973473806) (lf 679987) (lf 679987))) (node (node (lf 1302559) (lf 95666572132398) (lf 1302559) (lf 1302559)) (node (lf 7010591510958326464662) (lf 8043699246124900122670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1022405086409916438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 17180622868) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88858040197222780681601030) (lf 14630838362) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576082975) (lf 9298122883533751631926) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 140752723509296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 140749836845082) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 8560081971703559094304) (lf 1138821)) (node (lf 3288670245) (lf 16912539772) (lf 3288670245) (lf 3288670245)) (node (lf 1144019321196298398) (lf 8855355991966666555450) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 66527500738633) (lf 1022424880303865918) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3440987) (lf 1153025970023153712) (lf 1155085)) (node (lf 26941189316623) (lf 138547391594596) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 139654889193596) (lf 13758980235) (lf 13758980235)) (node (lf 17114734831) (lf 1153030365653811212) (lf 17114734831) (lf 17114734831))) (node (node (lf 47832447049751) (lf 10603446279) (lf 1153049061915164752) (lf 47832447049751)) (node (lf 6863008549520194945170) (lf 100067101294636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 1022421578413490188) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 140747554865172) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819095695) (lf 98964972961844) (lf 12819095695) (lf 12819095695)) (node (lf 833265998702641304) (lf 117659824472116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398278171) (lf 15234465818) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249067199) (lf 7305658333195195957270) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1155205) (lf 3408183) (lf 7674728328156437577760) (lf 1155205)) (node (lf 1400875) (lf 112159246712908) (lf 1400875) (lf 1400875)) (node (lf 117111747289283) (lf 131955086458956) (lf 117111747289283) (lf 117111747289283)) (node (lf 909411) (lf 1022435876628267088) (lf 909411) (lf 909411))) (node (node (lf 81604190059559036492267526) (lf 3539301) (lf 7674692312553558081592) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 810734800788160542) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939107644646129676) (lf 1035945576267300950) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312604388730732592) (lf 675618015605342222) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797335) (lf 11543085061) (lf 2214797335) (lf 2214797335)) (node (lf 846777897163571364) (lf 918828888426643500) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1098997070630109380) (lf 1022420479036063758) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986798679) (lf 140748494503956) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (node (lf 1126004373065261234) (lf 116560312926260) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 2089179) (lf 140754333990944) (lf 2089179) (lf 2089179)) (node (lf 3514795) (lf 1153025968278323222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3309885) (lf 7231916400593078714404) (lf 204817)) (node (lf 26941055131661) (lf 117656670470230) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777987) (lf 126458199326806) (lf 15503777987) (lf 15503777987)) (node (lf 1958059) (lf 140754334580840) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 3506547) (lf 140749837140024) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 139648580960286) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712331) (lf 1080990368634110054) (lf 1712331) (lf 1712331)) (node (lf 9445818464107209818288) (lf 1153011674090078222) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50029859659795) (lf 1135001673158066220) (lf 50029859659795) (lf 50029859659795)) (node (lf 93696104730988573316399126) (lf 112161863598126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384967) (lf 124806918242324) (lf 14564384967) (lf 14564384967)) (node (lf 1024123) (lf 1044939574134423572) (lf 1024123) (lf 1024123))) (node (node (lf 99517145063587) (lf 1144016568994218042) (lf 99517145063587) (lf 99517145063587)) (node (lf 12685107373) (lf 126456051843126) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401054597152) (lf 1022431475763118118) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244303) (lf 140748226035738) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384593) (lf 3457357) (lf 8560118003799113007142) (lf 1384593)) (node (lf 103915728511117) (lf 8926298208) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270279) (lf 16912449632) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 7969732107153134878732) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3473789) (lf 972881979291402302) (lf 1204243)) (node (lf 1080961228892078224) (lf 86868130267166) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53331750395921) (lf 1144046255204073568) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007267) (lf 855762000700489742) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 95666572296238) (lf 18144022421519) (lf 18144022421519)) (node (lf 9076653869361651826838) (lf 116559910273070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 1022418280549646358) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719037) (lf 828744798566563862) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 100617059377319) (lf 819205) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216672815) (lf 1080963973644058678) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798886) (lf 1022431476971077688) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162395) (lf 936857579513495578) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 17180622874) (lf 548869)) (node (lf 127005875364007) (lf 15436144742) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911309471) (lf 14228602938) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266394310) (lf 140749837197368) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7379454317793767374980) (lf 3359063) (lf 1153035864956862502) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 131950455947360) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564335817) (lf 16912449636) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 7969786150348663422988) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812127763) (lf 3408255) (lf 1153040265016705092) (lf 1812127763)) (node (lf 3959840803) (lf 86869472477214) (lf 3959840803) (lf 3959840803)) (node (lf 12396644407632368042000) (lf 1144052852273938552) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023635) (lf 936826793993306126) (lf 2023635) (lf 2023635))) (node (node (lf 34636696870927) (lf 12080021511) (lf 34636696870927) (lf 34636696870927)) (node (lf 66524279136297) (lf 1135002771931463726) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987383320) (lf 1022435872735952918) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1153060609606910140) (lf 6493974572352735019030) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1335435) (lf 3457327) (lf 1153022670414479392) (lf 1335435)) (node (lf 7046897705) (lf 116561923858508) (lf 7046897705) (lf 7046897705)) (node (lf 5033730115) (lf 8855401027962940342330) (lf 5033730115) (lf 5033730115)) (node (lf 132506789404841) (lf 1022425980218163268) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731940491) (lf 3318163) (lf 1153029268558086192) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 1135033558995271782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698504331) (lf 1035944476218802252) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 1153049057351761932) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782161559) (lf 86870479110174) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1044959917515800588) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 17180082196) (lf 16980549845) (lf 16980549845))) (node (node (lf 1297054836638023696) (lf 12214902838) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 101716906541208) (lf 131953475846196) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584816600607743361050) (lf 1022408385615937568) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304359002353) (lf 7674638250666331865110) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 188423) (lf 3227961) (lf 1153030366995988512) (lf 188423)) (node (lf 11745468587) (lf 119860995612762) (lf 11745468587) (lf 11745468587)) (node (lf 954875284410613892) (lf 14631469146) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811051) (lf 118753900331096) (lf 811051) (lf 811051))) (node (node (lf 11745239183) (lf 3457387) (lf 8560145035292481929272) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 8855274911780210950174) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 1035947775290556506) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 855761998686928910) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893717) (lf 116559776358444) (lf 5972893717) (lf 5972893717)) (node (lf 1098981675520925860) (lf 1035944474071318572) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134154915848388) (lf 1022435872199081998) (lf 134154915848388) (lf 134154915848388)) (node (lf 17114783927) (lf 846773490995822612) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013887651) (lf 116560715882554) (lf 12013887651) (lf 12013887651)) (node (lf 33539064504365) (lf 981883681256456244) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114521759) (lf 1022424878559035428) (lf 17114521759) (lf 17114521759)) (node (lf 3260681) (lf 8560226081394077073430) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598057) (lf 3195205) (lf 7969840206738331500580) (lf 598057)) (node (lf 90673421238059478307651620) (lf 1144031962157006934) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416071) (lf 14630518874) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 792710503452540940) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436219409) (lf 3424633) (lf 7969930291925018607676) (lf 5436219409)) (node (lf 97318524526737) (lf 918821193455861790) (lf 97318524526737) (lf 97318524526737)) (node (lf 1958097) (lf 1035945568885309526) (lf 1958097) (lf 1958097)) (node (lf 958547) (lf 7674638246268285353998) (lf 958547) (lf 958547))) (node (node (lf 12684894349) (lf 11677319175) (lf 12684894349) (lf 12684894349)) (node (lf 135802102669479) (lf 11677761582) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 124808529051668) (lf 14430134471) (lf 14430134471)) (node (lf 2089211) (lf 140750776483860) (lf 2089211) (lf 2089211))) (node (node (lf 810740302977712260) (lf 1736711) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 16980091061) (lf 918834387595395126) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 1022418282294476848) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 828759092217905178) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 1153011675298037792) (lf 155659)) (node (lf 8486322024707362447494) (lf 983045) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200551866527) (lf 12483067962) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 1022425979681292348) (lf 1908841) (lf 1908841))) (node (node (lf 1812062219) (lf 3178841) (lf 6936804530807277813808) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 126452763508836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107537483) (lf 138553901154406) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 8560117989505461846028) (lf 7584211047) (lf 7584211047))) (node (node (lf 115460667523219) (lf 3539327) (lf 1044943972181180486) (lf 115460667523219)) (node (lf 12148170915) (lf 9372026940224896368670) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461164236816) (lf 1022399588180606988) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056371) (lf 1044913185855602702) (lf 2056371) (lf 2056371))) (node (node (lf 10805829783) (lf 116560313245748) (lf 10805829783) (lf 10805829783)) (node (lf 11511025036863824265240) (lf 102266661453876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 977398781112287384) (lf 124805307432986) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 14093884496544902529086) (lf 720658409925640214) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597603) (lf 3260721) (lf 1153024869437767712) (lf 1597603)) (node (lf 15637749927) (lf 112159246516300) (lf 15637749927) (lf 15637749927)) (node (lf 8338874188302428700867) (lf 1080966172667281466) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108541313192) (lf 1044959921273897028) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11611021453) (lf 3473761) (lf 936845485690978352) (lf 11611021453)) (node (lf 105015240155303) (lf 138547525812344) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132727140421) (lf 8855473095452583051340) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974385) (lf 675618011176157198) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 86870479274014) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568007182266614972436) (lf 126455380754476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 1022399588314824718) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 936836688792256532) (lf 8523817079) (lf 8523817079))) (node (node (lf 10625756950164884619280) (lf 963870384741597238) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 94905178124558541550665754) (lf 8043699249423435006004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 1022424878290599968) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304291885296) (lf 7969822184643240591382) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1237127) (lf 3391803) (lf 972865486616985632) (lf 1237127)) (node (lf 11745452195) (lf 14227898375) (lf 11745452195) (lf 11745452195)) (node (lf 12027664485213765386246) (lf 16107864176) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941731) (lf 140752723837016) (lf 1941731) (lf 1941731))) (node (node (lf 11745353871) (lf 3441009) (lf 1153030368606601272) (lf 11745353871)) (node (lf 1450033) (lf 119857371365406) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 14227898464) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303419314385) (lf 7010483402019495477262) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805780631) (lf 94567060471852) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930775) (lf 6715425586424339398702) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788998) (lf 140754333843470) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528440295481) (lf 855785088431357972) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 55528894341157) (lf 981886982274367546) (lf 55528894341157) (lf 55528894341157)) (node (lf 1423171021246464044) (lf 102266795671606) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555800609) (lf 124805576359972) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195149) (lf 1044917583902113814) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3162439) (lf 1153025969217847332) (lf 1384583)) (node (lf 103915728511147) (lf 1035947770123173978) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973286981) (lf 14630715482) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 140746883760140) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 3539321) (lf 1153040264479834172) (lf 14026940559)) (node (lf 132503030833321) (lf 116558836563998) (lf 132503030833321) (lf 132503030833321)) (node (lf 1663119) (lf 1135026961187111002) (lf 1663119) (lf 1663119)) (node (lf 974899) (lf 7010591488410552565774) (lf 974899) (lf 974899))) (node (node (lf 12617777292) (lf 963865986829303854) (lf 12617777292) (lf 12617777292)) (node (lf 105015642742935) (lf 138550143057966) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430036119) (lf 138004279394324) (lf 14430036119) (lf 14430036119)) (node (lf 68727329366109) (lf 1044953867785797652) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 56628003282983) (lf 14362402902) (lf 56628003282983) (lf 56628003282983)) (node (lf 34638576148527) (lf 1035944474742407222) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 1022435874480783408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 855785088431357978) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 6789194540624220913696) (lf 548883)) (node (lf 3288670247) (lf 16912449541) (lf 3288670247) (lf 3288670247)) (node (lf 140200551768223) (lf 138550948364346) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454243881) (lf 1044959920737026108) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3342681) (lf 846773493143404592) (lf 11476787339)) (node (lf 26941189349415) (lf 131950455947364) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679563) (lf 139654083887216) (lf 1679563) (lf 1679563)) (node (lf 7449927727) (lf 8560145011103226118156) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243022085866012676) (lf 837756401169678366) (lf 1153040265822011472) (lf 1243022085866012676)) (node (lf 12282388627) (lf 7527082324569524437036) (lf 12282388627) (lf 12282388627)) (node (lf 16174948553) (lf 1022408384273760268) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056518695862450) (lf 828744798566531092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014031999119) (lf 98962757812231) (lf 105014031999119) (lf 105014031999119)) (node (lf 11511308765289616048152) (lf 9297996781644673400884) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311240331416) (lf 124807723647002) (lf 119311240331416) (lf 119311240331416)) (node (lf 17249067255) (lf 8560027923010472411158) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 172037) (lf 3424565) (lf 8560145022098342395936) (lf 172037)) (node (lf 12416589993) (lf 1080976069681348684) (lf 12416589993) (lf 12416589993)) (node (lf 97926681079912863791333380) (lf 13690994764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893027) (lf 124807858061382) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3391845) (lf 1044931877553274928) (lf 1171471)) (node (lf 131404458762415) (lf 95668115193886) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 981902380738756694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510992432) (lf 7010438366023221690382) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7896026205551422750854) (lf 783720902222528556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447589) (lf 139649520484396) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 1022408384407977998) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 882795691481792532) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521290481808) (lf 1035927978913873974) (lf 88521290481808) (lf 88521290481808)) (node (lf 105016045559979) (lf 918833288083767348) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794263) (lf 124805307924512) (lf 1794263) (lf 1794263)) (node (lf 3195139) (lf 1153024868766679062) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204807) (lf 3522875) (lf 8560036937906308562980) (lf 204807)) (node (lf 12550758539) (lf 138552693284988) (lf 12550758539) (lf 12550758539)) (node (lf 15503794375) (lf 119861129461846) (lf 15503794375) (lf 15503794375)) (node (lf 1958115) (lf 17181728860) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 3391859) (lf 1153035866164822072) (lf 2214731791)) (node (lf 62125695672361) (lf 131951999451166) (lf 62125695672361) (lf 62125695672361)) (node (lf 1062962225558880396) (lf 126458065109092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445818464107210014928) (lf 6789140487533087719438) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563942553) (lf 1080958477629521964) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 7527091332868290822190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419007622332438) (lf 124805575901204) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164312) (lf 140750105313300) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274414894044026257412) (lf 102263507681338) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399665325) (lf 119858981978166) (lf 103916399665325) (lf 103916399665325)) (node (lf 12986944727638820388896) (lf 1022413883576811558) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326221) (lf 792721498568917018) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384581) (lf 3293511) (lf 6789194543922755797030) (lf 1384581)) (node (lf 103915728511141) (lf 119855828107354) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047159881) (lf 15435874400) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 1153009474932572172) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 3391869) (lf 7969930293024530235454) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 963857188387471390) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1712209) (lf 131948912345184) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 1153022669206519822) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022454295) (lf 1035923580867362862) (lf 18144022454295) (lf 18144022454295)) (node (lf 9076653869361651925158) (lf 918829987938271278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1022407285433204758) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675216444) (lf 140753058463764) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811084653856798556166) (lf 1089632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705583) (lf 9298140897932261146678) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 140754334122032) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 140750105313306) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1153018272367902752) (lf 1138823)) (node (lf 3825541157) (lf 17046683653) (lf 3825541157) (lf 3825541157)) (node (lf 1144019321196232862) (lf 981901279482298426) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738601) (lf 1022431477373730878) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887652990688889487364) (lf 3473755) (lf 7305793455477668479024) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 138547525812324) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663171) (lf 963886882180743244) (lf 1663171) (lf 1663171)) (node (lf 1974511) (lf 1153035863212032012) (lf 1974511) (lf 1974511))) (node (node (lf 84022336846697872777953286) (lf 10604306462) (lf 140751984623704) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 102266124582956) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1022424876948422668) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 96760244682772) (lf 8121131061) (lf 8121131061))) (node (node (lf 855771900802154638) (lf 98964099989511) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 101717040857256) (lf 119858847760436) (lf 101717040857256) (lf 101717040857256)) (node (lf 51133398212635) (lf 127558583386138) (lf 51133398212635) (lf 51133398212635)) (node (lf 17114783983) (lf 8560036930209727168534) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1351813) (lf 3424567) (lf 8560172043696106668064) (lf 1351813)) (node (lf 3154485291) (lf 1135019265209892940) (lf 3154485291) (lf 3154485291)) (node (lf 117111747322053) (lf 13691191372) (lf 117111747322053) (lf 117111747322053)) (node (lf 1007727) (lf 124808529150032) (lf 1007727) (lf 1007727))) (node (node (lf 9961376916589078724614) (lf 3359079) (lf 846777891189915704) (lf 9961376916589078724614)) (node (lf 105015105872015) (lf 9371756724247253647390) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 117661972234326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192074417) (lf 8559964868217642598414) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410071) (lf 11543814188) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 963886880033259564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118761551708356) (lf 1022421578547707918) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986798647) (lf 91265639432212) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (node (lf 1126004373065261226) (lf 116560312959028) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1794207) (lf 1022408385884373028) (lf 1794207) (lf 1794207)) (node (lf 3383707) (lf 7674737329858134196246) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 3162431) (lf 7969786163542802956324) (lf 335889)) (node (lf 33538393350181) (lf 1035945570965700694) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503909063) (lf 131955757547606) (lf 15503909063) (lf 15503909063)) (node (lf 1859787) (lf 6051171644292049518604) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 3539315) (lf 1153049060304551992) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 954875281792401438) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027415695) (lf 126458065256550) (lf 14027415695) (lf 14027415695)) (node (lf 9445818464106941382832) (lf 8560036925811680657422) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738740763) (lf 810743599498428462) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957911) (lf 14228504622) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667287) (lf 124807186710548) (lf 16577667287) (lf 16577667287)) (node (lf 1040507) (lf 140750239547412) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499043) (lf 13691297868) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021037) (lf 131953610063926) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 1022435873809694758) (lf 1859683) (lf 1859683)) (node (lf 3260687) (lf 828752495148040218) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646737) (lf 3244369) (lf 1153022670817132582) (lf 1646737)) (node (lf 130304812916909) (lf 9060515936) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012103) (lf 17046683744) (lf 15638012103) (lf 15638012103)) (node (lf 16980517101) (lf 1153011673955860492) (lf 16980517101) (lf 16980517101))) (node (node (lf 1543675923) (lf 3506557) (lf 1153040264614051902) (lf 1543675923)) (node (lf 1466419) (lf 1035914782559698974) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 1135033558256894052) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007251) (lf 8560145012202737745934) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121431) (lf 1135002772669693998) (lf 34636831121431) (lf 34636831121431)) (node (lf 9076653868811560468630) (lf 1135023666007867438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 1022420479572934678) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304224653501) (lf 855766396733440022) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 127005875314855) (lf 1089636) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672799) (lf 1035927977907241014) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407277777063) (lf 1022435875017654328) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195163) (lf 114355383959578) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 140753058463770) (lf 90119)) (node (lf 6715398561535624495238) (lf 16107217008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551866551) (lf 117660227125306) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266394278) (lf 140752723574840) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1138699) (lf 3408215) (lf 1044926379995136038) (lf 1138699)) (node (lf 6936768500368374268044) (lf 9060679776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638077641) (lf 17046683748) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 792710506405560332) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570256915) (lf 3441023) (lf 140750642446404) (lf 5570256915)) (node (lf 3959840787) (lf 1035914783767707678) (lf 3959840787) (lf 3959840787)) (node (lf 12396716465226405969936) (lf 124807724097604) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023603) (lf 1153035863346249742) (lf 2023603) (lf 2023603))) (node (node (lf 34636696838159) (lf 12080701492) (lf 34636696838159) (lf 34636696838159)) (node (lf 66524279136281) (lf 100067638165556) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441764553) (lf 124804636835862) (lf 119311441764553) (lf 119311441764553)) (node (lf 1139548161054703804) (lf 6789122477532624715798) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597579) (lf 3178801) (lf 7674692299359418548256) (lf 1597579)) (node (lf 11342766245) (lf 981896877879017548) (lf 11342766245) (lf 11342766245)) (node (lf 13356277955) (lf 9298122885732774887482) (lf 13356277955) (lf 13356277955)) (node (lf 131957033582792) (lf 1022431477776384068) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 11610988683) (lf 3375457) (lf 891809489417191472) (lf 11610988683)) (node (lf 97318524510375) (lf 1135039056419192944) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 116561923735628) (lf 1679437) (lf 1679437)) (node (lf 2089199) (lf 936826793187508238) (lf 2089199) (lf 2089199))) (node (node (lf 100615985488019) (lf 1035914784640122910) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661720085) (lf 119858310889516) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698586323) (lf 140752723214348) (lf 14698586323) (lf 14698586323)) (node (lf 16980549813) (lf 738678302235164692) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756950164884619280) (lf 12214255623) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1531963) (lf 12080578612) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 1022413883174158368) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304291885296) (lf 7969786155846221561878) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 319495) (lf 3277113) (lf 936836689597956128) (lf 319495)) (node (lf 11611234467) (lf 14227865607) (lf 11611234467) (lf 11611234467)) (node (lf 954875284611965060) (lf 1736800) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 614443) (lf 124809066020952) (lf 614443) (lf 614443))) (node (node (lf 96217938911371) (lf 3285391) (lf 1153025970560024632) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 112160789856286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 1080983771564343386) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419347153) (lf 1044913185855062030) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825475609) (lf 116559776374828) (lf 3825475609) (lf 3825475609)) (node (lf 1499191) (lf 116559776251948) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 124804099964942) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 936845484885409812) (lf 16577781975) (lf 16577781975))) (node (node (lf 8338730055520019054755) (lf 116560715898938) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860085) (lf 1135006070466183220) (lf 68723570860085) (lf 68723570860085)) (node (lf 2089119) (lf 1022425978070679588) (lf 2089119) (lf 2089119)) (node (lf 3293449) (lf 1153035863883120662) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014184452) (lf 3227973) (lf 846766896073637924) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 119855827910746) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 14630551642) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 936825693675880460) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 3449251) (lf 936852082760745020) (lf 9731956877)) (node (lf 132503030849709) (lf 9298077834343338311710) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712271) (lf 9372026971011221946454) (lf 1712271) (lf 1712271)) (node (lf 958515) (lf 792711605917188110) (lf 958515) (lf 958515))) (node (node (lf 12617777292) (lf 11678048302) (lf 12617777292) (lf 12617777292)) (node (lf 135802102669463) (lf 126455514972206) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134423) (lf 124809065988116) (lf 14430134423) (lf 14430134423)) (node (lf 2056411) (lf 114355383959572) (lf 2056411) (lf 2056411))) (node (node (lf 810742502000967812) (lf 1736839) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980091053) (lf 981901279213862966) (lf 16980091053) (lf 16980091053)) (node (lf 1859747) (lf 1022424879364341808) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 855780690384781338) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3260709) (lf 6494001599448057430048) (lf 286731)) (node (lf 8486322024707295297670) (lf 1089656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015642808479) (lf 126456320278586) (lf 105015642808479) (lf 105015642808479)) (node (lf 62129454243941) (lf 1022431477239513148) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3211609) (lf 8560118009296671146032) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 126452897726564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107521091) (lf 139653412798566) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 1153022669072302092) (lf 8523751535) (lf 8523751535))) (node (node (lf 10182836929063844724740) (lf 14228168711) (lf 140750776664134) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 1134993975838441502) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 124803965206540) (lf 14027432137) (lf 14027432137)) (node (lf 1859795) (lf 140747018567694) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282383) (lf 981883683739484212) (lf 105014166282383) (lf 105014166282383)) (node (lf 11511308765289750364184) (lf 954865387663999028) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 119311374647448) (lf 124805575901210) (lf 119311374647448) (lf 119311374647448)) (node (lf 1720444884832141374) (lf 8560009908611962896406) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 7674701306558673305632) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 112159112331340) (lf 11879653541) (lf 11879653541)) (node (lf 1613893) (lf 14228750412) (lf 1613893) (lf 1613893)) (node (lf 1080992019110232232) (lf 140752723673156) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13758505101) (lf 3490145) (lf 8560226095687728234544) (lf 13758505101)) (node (lf 97318524477583) (lf 139647037456504) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 1035940072535146572) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695729) (lf 5903633721598635327502) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7895918115861830975622) (lf 1134993976576671774) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025196665124454420) (lf 131952938975276) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 124804099424270) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 1044923081459761172) (lf 8121147495) (lf 8121147495))) (node (node (lf 1297089471455625232) (lf 100064484393014) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 94905178124558541550600218) (lf 918833286473154612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 1022425977802244128) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249059056) (lf 8560117995003019984918) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1368199) (lf 3440955) (lf 1153040262600785952) (lf 1368199)) (node (lf 12550791339) (lf 14228185188) (lf 12550791339) (lf 12550791339)) (node (lf 12027736542807803314182) (lf 1736824) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056429) (lf 140754334449752) (lf 2056429) (lf 2056429))) (node (node (lf 6420178585566483398790) (lf 3457393) (lf 7969930289725995352120) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 10603986974) (lf 62125695688749) (lf 62125695688749)) (node (lf 936861435992506508) (lf 126458065109088) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419314353) (lf 7674566188674247294990) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416393367) (lf 94566926286892) (lf 12416393367) (lf 12416393367)) (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 124804636262420) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528306077753) (lf 1044936275599491092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88253503491431971867082756) (lf 981886982408585274) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1423205656064114740) (lf 112162400469046) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 53332555735073) (lf 1044959919126413348) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244301) (lf 140747555438614) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3211591) (lf 1153035864822644772) (lf 1646727)) (node (lf 97318390292621) (lf 1080983766262743130) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 138553095848026) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 8559964867118130970636) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 3187075) (lf 140750105575484) (lf 10805715085)) (node (lf 132503030833297) (lf 116558836727838) (lf 132503030833297) (lf 132503030833297)) (node (lf 1630351) (lf 1135026961187274842) (lf 1630351) (lf 1630351)) (node (lf 811091) (lf 7674674275065304383502) (lf 811091) (lf 811091))) (node (node (lf 1540236) (lf 981880385338818606) (lf 1540236) (lf 1540236)) (node (lf 135802505322647) (lf 139649654702126) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577650839) (lf 17181925396) (lf 16577650839) (lf 16577650839)) (node (lf 68727329235005) (lf 140751984590868) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 30239724199971) (lf 14630821978) (lf 30239724199971) (lf 30239724199971)) (node (lf 34638576148511) (lf 1080980471016194102) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280612) (lf 124806381666352) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 972878680487821338) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3227943) (lf 7674638256163890004000) (lf 548899)) (node (lf 3825541159) (lf 16912523388) (lf 3825541159) (lf 3825541159)) (node (lf 860289795624386718) (lf 139650460008506) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66528037642341) (lf 140752723607612) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3359067) (lf 1153024870511509552) (lf 13624270987)) (node (lf 26941189349391) (lf 8926462052) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980291) (lf 16912449656) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 1153029266142167052) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243022086067363844) (lf 10603446277) (lf 1044949469739319376) (lf 1243022086067363844)) (node (lf 12550824099) (lf 810742497637990444) (lf 12550824099) (lf 12550824099)) (node (lf 16174948497) (lf 1022413881831981068) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 82469546278932) (lf 2007157) (lf 2007157))) (node (node (lf 10671546511) (lf 1080962875541815348) (lf 10671546511) (lf 10671546511)) (node (lf 101717107974313) (lf 112162266251316) (lf 101717107974313) (lf 101717107974313)) (node (lf 1794139) (lf 124807857881114) (lf 1794139) (lf 1794139)) (node (lf 17249067247) (lf 6494001593950499291158) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 303109) (lf 3473717) (lf 1153025968949411872) (lf 303109)) (node (lf 15637815465) (lf 1080976069815566412) (lf 15637815465) (lf 15637815465)) (node (lf 11953940559313576148996) (lf 13691027532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893003) (lf 1044959921408114758) (lf 893003) (lf 893003))) (node (node (lf 25840603766799) (lf 3424613) (lf 140749300269104) (lf 25840603766799)) (node (lf 131403519221903) (lf 6862999530218191224862) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 117661972037718) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312605488510795824) (lf 7305586271203111387150) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 819749699107340332) (lf 1253401) (lf 1253401)) (node (lf 134702859493557) (lf 954875282731925548) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530437) (lf 1022413881966198798) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 90166127788052) (lf 8523800663) (lf 8523800663))) (node (node (lf 1335331) (lf 1135007170581987382) (lf 1335331) (lf 1335331)) (node (lf 105015911276715) (lf 9298077846437966217268) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114554583) (lf 1044959918857977888) (lf 17114554583) (lf 17114554583)) (node (lf 3260675) (lf 855766398747000854) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335879) (lf 3244349) (lf 6789194542823244169252) (lf 335879)) (node (lf 6862972516324592599178) (lf 139652204912766) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023060679) (lf 14362083414) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056431) (lf 17181925468) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 3424627) (lf 1153040264211398712) (lf 3288473615)) (node (lf 62125695672337) (lf 10604183582) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027648652) (lf 131955623329892) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445818464107210014896) (lf 7674584203072756809742) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14564139161) (lf 94566926450732) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 819750796135940142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384979) (lf 124805710135316) (lf 14564384979) (lf 14564384979)) (node (lf 13872496543863466164280) (lf 936853181466918932) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88255274414894044227608580) (lf 102263641899066) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12685107381) (lf 12214599734) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401323098144) (lf 1022424878693253158) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162383) (lf 828750296124751898) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646725) (lf 3342663) (lf 8560081975002093977638) (lf 1646725)) (node (lf 97318390243469) (lf 1135026961925505114) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 16107044960) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 6493992581253686394892) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 3416479) (lf 936853182272372798) (lf 14027071633)) (node (lf 1080961229026328720) (lf 981871586628550686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53331750395977) (lf 138546787418208) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 1153024868229808142) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454287) (lf 1080959577006932014) (lf 18144022454287) (lf 18144022454287)) (node (lf 9076653869361651925142) (lf 9298077843139431333934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1022408384944848918) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050138345532) (lf 720658405899059222) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811120682653817520134) (lf 786439) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705567) (lf 1080963973644025910) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273252903) (lf 1022420481854636088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 1044939574134423578) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335431) (lf 3440941) (lf 7010591498306157215776) (lf 1335431)) (node (lf 7046766629) (lf 17046741118) (lf 7046766629) (lf 7046766629)) (node (lf 1144019320927797406) (lf 116560715579450) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 66528037642313) (lf 1044959920871243838) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 7674728336952530599984) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 1080990361923141639) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794251) (lf 981901280690257996) (lf 1794251) (lf 1794251)) (node (lf 16175194287) (lf 8560262104693537964044) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517438318590189256710) (lf 918821194462494750) (lf 1153049062452035672) (lf 84023517438318590189256710)) (node (lf 33538930286643) (lf 8043618180232095678508) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839151123) (lf 1022425976460066828) (lf 5839151123) (lf 5839151123)) (node (lf 8389566565) (lf 104457765601300) (lf 8389566565) (lf 8389566565))) (node (node (lf 1318945) (lf 1135006071070359604) (lf 1318945) (lf 1318945)) (node (lf 101717040857240) (lf 12080382004) (lf 101717040857240) (lf 101717040857240)) (node (lf 12765696388745191374922) (lf 17181728794) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17114783935) (lf 1153012774138593302) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1613957) (lf 3473719) (lf 1153029267484344352) (lf 1613957)) (node (lf 3959791659) (lf 1135019265344110668) (lf 3959791659) (lf 3959791659)) (node (lf 7822338331541218279556) (lf 138552156323916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909387) (lf 1044959922079203408) (lf 909387) (lf 909387))) (node (node (lf 9961448974183116652550) (lf 3457383) (lf 8560136028093227171896) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 100066161770526) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 1135024768069632086) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419363537) (lf 1153003977508569102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5972893719) (lf 11543085063) (lf 5972893719) (lf 5972893719)) (node (lf 1098981675520925874) (lf 981901278542774316) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134154915848402) (lf 1022424877082640398) (lf 134154915848402) (lf 134154915848402)) (node (lf 7986667575) (lf 1044926379994693652) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013838499) (lf 12483354682) (lf 12013838499) (lf 12013838499)) (node (lf 1126003273486450858) (lf 116560313122868) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 17114554527) (lf 1022413883442593828) (lf 17114554527) (lf 17114554527)) (node (lf 3178761) (lf 8560181045397803286550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598033) (lf 3350935) (lf 792723700545093668) (lf 598033)) (node (lf 26941055082509) (lf 1035945571099918422) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 14362280022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 8559928838321111941132) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 3252619) (lf 1153025970828460092) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 8043699237328807100446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712327) (lf 131955623395440) (lf 1712327) (lf 1712327)) (node (lf 9445818463007429755056) (lf 1153012773601722382) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50031738707979) (lf 837765197128482862) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015777091751) (lf 117659421818926) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384919) (lf 124807320944660) (lf 14564384919) (lf 14564384919)) (node (lf 1007707) (lf 1044942872669356052) (lf 1007707) (lf 1007707))) (node (node (lf 99517413531813) (lf 13691314252) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091067) (lf 12214796342) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 124805710577702) (lf 827491) (lf 827491)) (node (lf 3293455) (lf 1044925280483049498) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1384601) (lf 3260753) (lf 1153024869840420902) (lf 1384601)) (node (lf 130304007577741) (lf 126452763508832) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399365) (lf 15435874404) (lf 14027399365) (lf 14027399365)) (node (lf 16175177933) (lf 6789149493632830849036) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 3539325) (lf 140750239793214) (lf 1812111379)) (node (lf 3691421747) (lf 1134993975838244894) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 138546787582052) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007219) (lf 1153025967741452302) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121423) (lf 1144009971924451374) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515577) (lf 981880382721572910) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 1022424877619511318) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153060609606975724) (lf 936831191234068502) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 100617059360931) (lf 1106020) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216607263) (lf 9298239977124063477814) (lf 69823216607263) (lf 69823216607263)) (node (lf 135805324288167) (lf 124806918537272) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244315) (lf 1044949469739221018) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p37992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a2640281aea50b16b494252878b5e16b451652858b5e3282669c0fd023d332e6658cd30b5632a2941c15102594a0664d83f516d949c69388c9a907b239c41e527f8a2e1b6a93ec72324f7239c46bc8d70de920ce47b8832a4f3200493bc8ef0fad49d646f8804a4e7033420d5271982a0fc45f047cd91e21f32937c15524db03d4042526b81ee0212934ca6b14d2021253dca7b14fa0212933c80b0f811f163e28111118e1fa28d0c0672342224a932c7c311be21f2931c2ef010949863ed880d91be203292fc0ed010949760ab8084a4b719e4595525985ce495e34f82c6a2531d8c8944545875e49442d3453d8a7a1bf42a25255a46e16a433285350a66092c123802ea2730f6c89c525386320c5c24b51e98eca1aa48f4525190aa2184450524f8eca1d0435087a2a49b1d841f891fea35f1d9c8d751c98ec646ba460c0f50369222647388888c93192435991c91181492e88185eb20dd49264308854907f20fc45fc8d1117d46c63b083f12361491e3b0830307de0eaa480c90110961e363ae878d0dda0eaa922d15f11e5490e35a82cd0585490628e859ea47f1d840ae85a2a47b020c17d523b91ee22a291cc7350d261e2a91bc65d0e1e16a28eac8af23a948d621d802ea46718a4918c235074948be28884f2a45b1254266522b89060212914c4990a4e16a28edc769224a0efc89383170632476a913c3df0ed21c948948783244b19f43d747fb91de1fea911c8072443468403351258ed2198c12982552249211646f884490932294424521f8a3a153a90ec6010c59486e33f86d4912f1a3c44b52198d1e1e2a462c8c50c91485e340849f23e9485634f82c28f731ee447a5213862246ea8e0c75f091a19dc8e047bd8f7a23cc3b95211849e1992907c4970cc9225e3af88af112e47528f9c54d0f1647cc444520d8dfe1c4c29f52078d0e481a905c5750a7d482612483db240f02c41464897912e1e2c3de86e111e61dc2902c903112d47563af85a30b4218fc8ea47918eba1e42901c45d224548063928782a2ab1da48aa51ff8e721e3a457c75b120224143de87b911e622648ff47bb8f7622ba8d1c06723460e528ffc5a30b4218dc3728770a3fb1c9429f51b58ed20c448da458f8ed20c4420283ba8b17162c040858ea3f714a4295802e85ef08dc17842f385ee01ec1794f9982360fe40f88f98a3f31d2c095837ca3ef1a5c3ae873907f61e328fac69d0cc947ce4738906a3e3128424e802ea3df1d7439a86930f1947b62f186a308ba1d1c30551c7892a471a8f5c7a50f4547a620587a2a3cf10443d151e58bc6179c10451e3873e1e2a8f0c7bd118219228efc64911e6240c460489f8f76227a8e1c7692385477647b8898a3b71294251802e892f126c24b802ea3b30f743428288a3af183c2fd51d58dd61e2a8e9c5e50bce00ba8e8c8fb10f7234443d51cf8d061e128e6c8f511ee232a8e5d12b1191472648188c8a38f1a1c8c151c5891a1d748e051c387be1e1a8e0c9050f72226448087bd11e616bc3b886e50b3d46fe3ae878ca37b03341278409058d46ee3a5812b06ed46e68d58900a36f08f416782a2a3531e4c8d482a2a36b10141dc51b381620a3a8d8c30307551e2e3ae878aa35f1c943bf51ad912e46ae48188f2904b234441242a58eba09041fa82a50f2646a641288d11211469e10386a50415469602782070d4a459a1c9c39300ce468e42391a1918e1f122fec3150e2a042c1bb42b1809e17f41588208a33f00fc04984c30165467601e8227037607921a2c36107350cee19d86ff0689466e0278229055a081a8ccc7e511e2200a8cbc0db0349465618583b8a32704b43a5812ea3230c241bb51238e92448a2abc5570aba1c52811d023202a089480d50238442088c811518f8c0211f48bc518d8376078a8c5c5e5088140f61148227051140ee81d903d08d641228c4cdaf08ca36c281cd0392086118c81e503988d211bc81c51878382095a81dc47308de40ea8c2c4eb230a117c26f84270999461623b84790999460e3b482490cc946060ab848922fd45e60279178a2ff013c1158084a2fb08841c6517b80fa01ec0349179841600b422f517780a211f40425175a0a645ce358904aa2e309ec17d516f8bc61d943a08714a2db05941a1516b890e1b34317480b91e2202a8b3c22722cd45a60a981b4a2cf013c0dd820a90db23bc43651658eb6212c42987bd0f7623cc44f85a10b461b9431b8778a2c7121c042516191ae239c427515f9206212a8aed1470ba5456e06682c6a27b177c3918675227945661858342a2af026c0e4828ea2ab0eec1de86ff0ca61e1a8a9c7f311be1f6a8a8c74b0e29453e1668266a29b1d9c24c85a8a2971d8c34184990f0e1bf42d4514982ba0eca8a3d12b114d4516390867907961dca8a1c75d0f1e1e4437086330ee54506482884d91ee213289fc301075544f60e685f2a2771d7444b88990f7a1ee447989050ee218cc3c5513984920ef289ac15d048244d42d0513787061d6289ac6f3076544ce188841ea2631d743c789050f722264246867b11861bbc2cf48c38eba1a5c11e878d073f192448288f711850e761cf807f073944be38c86770ee544b63af815d075d44ae4818900a2531c943c351278b521c4c1df51258b5214cc29a802ea247178c35282050c1518a603c807f05f5189e31380830c51) (ReplayFast.packedGroup 6 0x151289fc75d235144d61f99134a24f012c9844cd38cd64712152c6970549240e028918492031da489348f78ec24522478c75d26151e4e3ae879291df1d9448048e78eca479a472c769256d237e3b0913e91bb011466945f98bc217e246dc04f2521236611a926c91a71d7c9204345829e0d12468c691236d233e34391b2918f1d948f548bd8eba47fa45ac0f122e10ebe3b083ae8bdb177c2f641d5806e07520e8c03703a1074e01b81d2839f00dc0e74435807210d2219c039086510de01c8436814300cc050409d8066027204fc033013d028e01980a282430114090411f808a047a08ec0450239044e01a81128177010c05d40bf808602fa05ec0430179030e02180c28183010c06041f5808e07d20fbc04703ed07ce02381f2822f00d408b4439807210e20ebc03703ad07e602381f8822b00d408a4111806a0442227c049089d11460248450889b012422644538092114a3c7c75d0f1d17ee2f085fa903b23dc40e48b191ee22d23e3c9030f8d221648188bc90ff240c4424019918e0062434c8c710d1203e463880e8fa3231c3e8482d918e20b23eec8c70fb921ce463887e90e3231c439486791be219a40bc8df102d1fce46f87f28fcf237c3f3486191be21c241cc8611071208e4308822911722c444548c591a2231245bc8d1119d229647388e4906b239c41a486b91ce22da42fc85f10d5225642f88949107217c441487790be21da42dc8a510b520be452882e9033229440c4811914a20423dac8f10f69219647888648ffb23c43fe449391de124a3d9c8ef0f652176477885c902723bc40946f591ba1bd243cc8db0de91f2646c86f48f8f234c37a449390f2124a033c7c900cd1f063e380668f7f1f0403347b78f7e019a00cc7b700311ed63da801890ab2154430890d237d475e34685e123ad22661fb815d075a1bcc3ae83af0c8e1bb432091bf120a23dc44c85a687571d841d543b38ec20eca1d6c76107590ec63b083b08ee31d6c3b847798eb61de23bbc75b0eed44be3ad912e8b471d7c2d145a78ebe169a2cfc75f0b3d16863af85a08b4b1d7c2d245ef8bbe17ba2f8c5df0be117ce2ef85f285df1a041775283809a4a0a958c76525614abe2f192aea5c719fc97152098d0e482289cc769227149661229258a32701348c942b184520ac28d2c2272349469e02791a6a4031d8c90051d9849247628dec6ab2379473e3b191cea32b1da48ca518d844e46328c7c22d231d45ae11c916a840f013c1034209809e0822105c04f0415083e027820e88bf014422f47a38eca1e8a106c04f0419078e01e81e287831da41e045a98ece16a23c1c7630f05071e2f381c6885b1794216460b8bc6182a097c04d025d04c60268130826b013409a4133809a04ca067c04b019d02ce01d80b2825b013409646098bc61822303c5e30c0d18162f1860483c300f40f041e9807a07a20f2c03d03c9079e01e81e6888300fc220443f807e10fa222c03f0889110e01f8442888f00fc22343b98ed20ee21ddc76907750ef63b483bc877f1da41df51458eb645123c3c7630f0d1e163b187848f031d8c3c0477f8ec61dfa978c75b25e148a63b39228a5cf00f497352c18d024b0291bc767246d479602791e4a31700fc8c54e7d84c2097473e530b87fe1e4a3d9c7b300314c260678095012f025c332410f80ce043c3f287c0a60f1d4c88a5305a1161ac484253039e2205dc80353018af23f2a97fd0b921661d4c84852fd99262db41678b32a5f7117c2f2842b0e294be638a810d25e94bde32f825504a61c54298c52f0a6200ba97ac65f0cba02648e952f386ea06641bc52f18ebe1d8461552ef8cea073413251f9862210148fc47938d2a1cd43c942ef85de49fa976ceff0536420a975c4a10193032404c52e982ae0e6a973c06d003e0792972c04d009e0df2971c69d0a221b6a93fc69d24fd4b1e42a8861258d1ef63ad87bca5c348e496fd12b11651cf62f086950e7a4b7a96ec71f048248ee1fa92dc91eb48ec47a52df83e217ea96ec69710971d6c425439382860e4a96dc71f0ce21dce3ad8772a5b320dc410c8d110414b5e8348f55064a430296ac37f06754b4e124828ea5a31fec0b047758eb61dd289fc241227d4b3e1368664854707ac16682a2a3571a6436b4901880e4ac2425c773235624023dec7bd10954b3626a89dca5970c6c38a52c98ec209041f683aaa58f24348f752a7807600f495352c5807a0c2c1eb8342a5870ca445cc8b911a220da960c03b007a0b9c122828aa57f22dc473881ea57b196c36d48d791ce146c46b5161a2c21bd295dc1cd1b854ae61098de0a5174a2c03352b785560acc1e052b580ce4a2c05152a784924a9a959c07100ea0bc2958c69b0f454abe34c8606a55b00fc2a152ab8a4e150a954c31106e94a9e1ed828ea54b234445c52a39bea374c12f8d288faf010c47787d701794a863b287690566107294fcac1253b0ff45e645f98d2617e23e1c8df0f86019a94dc883034e217c4045265a4ca019a94ccab507ea2b02933c06724ce073a94bc71f0ce2177c1a0833f03920f0c2f78773252b22dc47388f8a527053c0425291855a0822446c88d0fdf23bc3f7526d82a649b246ac8f711aa1bd2947d28f163a0f1c589528f87920f2c5c647c58f8a019a93ac1a724ea1fca946c88f0fcb23c43f2528b8f9a1f02448c89111be)) (q (ReplayFast.packedGroup 6 0xdec28c542b80fe50aaa6cc11d002607ca5a3c6f70e0a14fa59ecb470af22cf2a6bc68727d5535642f87eca9a705542c947d7811a1f5aa68c4690f85533e04182f8a99b1d2435282050c0d532e32886630511532634294c78e4e1e1a1bdc4c1099219921b9c37b0e0e0dcaa62c239280d530e0a280fd0a960482a60c753072152fe0dc805b00ba2064424881103ee0e4430881d2a97b14dc29c8714a977125426954b981ce51e2a5bc7e70fb552d607e8110a96706fc0f254b180c6017c03281cf10221fac3e994ab8226003404e436780c6017c007801329550d761b3835d0e2952be1b58714a95b20443e954ab813a52a6a168110a94f03fc08854a591ba528e3f894a18fca0442a4fc8110fd552761a781b903ed52460449490a9371f343ec549998fa31042d88c9aa92f044ca20811ea92b022405f549380be019413082d8a92302f43ec87cd013d523e388870306f11e363b086e9118a2144484878c8dd31ba4378948da37e522e8a083aaa91308bc0f254878e520cfc1a194858462078a9e4c5ad2791520e07a9168a90305ec09d9465020a1f6c3f9811ea45700fc915547fa442019c3fa887702420054226547d8ed21d8ca3dd28f17522ccc1e28c14a8f3023c0595477892a4d9a939d273083151d66468ccf0b5a3312a39c8a50ead51c639885790a9951be38d872d0eae23a447092a5225617b4a36c633237d51ae37683aaa8d3041408e546781ae035480b5465811a02f2765c0e301b23b2aa31c7f302393cd601a8039006e3cd2284c21503f1140e281805f0a1151862388e3e9c6738cc6ee85f71c95517e1b08132a8bb0d840a783a2a8b704340175459a3661332a2bc081074546ce23b91b2a8ab229448354538372073aa28c27703c5513e15980eb05e151361af82ad274d451e3c891470bb1512e33c8776a8931da41889150a88f1bfc1df5429862250a2a22c14d0265510e08994418fca1fc2a1fc697237d3b360c08ecca87b1c9c1ec830b0f0250ee32983bea8730c441bb5437849e4f8aa1ac21f244150ce205824f23d21c1c1e054318e321dd2a0ac311080e5054a0b542f8622101c1dd542d8fa21fa2a15c07905f150a62019427849e0f02449d22111255096396878e9127224c2c15423840a0df2a10c6770eed507e375863f0b3d507617f8356a83709241ed83b8a833242c47e87910f1e18cc3708770a82f1d1420387a2a82b196c1e05413848244b2a08c3f71821503e1888714a81b1cb49ed540b8e521c529fdc8a1113e492448593faa27f1a5c89f54098d461d1c22e8604a80f12243185405839a1c8c2f7540387fa22f2a00c64707654ffe482884d11ed4ff61ff878ea7f70fdc3c8878f0c821bb41d953f787fe4fda9fcc3c711bd4fde34b879091cf1d1435488e6a7eb0c4c10453f387e6090447b53f187e60904450924911ed4fbe122828ca7db091416353eb848a19929f4c0db01454f9e0ae83b0a7cb073419453e387ae46529f0c3d727954f7e246923ea7bb47c433253db8ee246e43c753d9a5ee0efa9ebc6430b3d4f36390867927994f56047802ea7a719e43b853d18af21d629e7c7470c0d20fe41f8354a79b0f2c3bc53cb86160eea9e4c8af0f1d4f1e32385a2a78b1ca42a05325a64a4c529e1c25507794c96992854ea78305741d98647247d4efe3908774a77b08fc1e49246a77722943ac46358c6a1dc29dcc13502120eea9dbc7c711e5488e91181a4a76b020c03f8594a7671c6498853b18236487a9d7c66305194eb608d873f243d0eb618183aca75745941d653a982a204ca9d3c22b04194e960aa8595274701f40da53a18e5214fa9cfc47708814e76220853ca737191c2d353998a4a14fa9cbd1ad0b454e56394833ea727054c1d15391887614ea9c7c0790a314e36185833ea6630f6c998538b829a04b29c4c0790b294e1e24c9366a70b1a149c1c3e70f0d4e063558664a6ff150c0aa84810b254df612483b8a6f718e41d9537986161c529bbc8f50bad4996239822524ca141a9bac72d0e3244ea9b9c9050f721dc29b8c6710e3e1dc29b7c3df22a94db61249194a6d7094c12a91faa6d3077414453678d0e02c4269513ba276167c31b863f0ee24d968dc878aa6c722a445387b922564d863b886330f154d7e895859f0c7e1e2a9aed1b90ee54ad695a88fca46b0c3491a8542a6b71dcc92283aca6b3222c43c53578d421d04305860526ab08b43185353885e149429d535190de219421a534f845a081a9a6c8fd0ee14d2e8ee859ea69310cc9a3c85f00cd4d1638d85eca687413c822854b1f214d0646a8904a67f093c165533d86fe0cf299dc89f10f14ce63dc88e2a66f053c096533582ae1652999c71b0c221d5a998c249077d4cbe11c862ea65b229444d532b87ae0efa994c7c1103207ca993c2c70592093410553259112226a991c82f0f814c8612783b8a6374c6c2d1531f8f824c7641782dea63746b43bc53198f6a1f6298bc1210fde1eda98ac5ab091a234a989c5ab24d94c462d8930f8cee1dc2986c719261719dc2d79291261346b43b852b78ab6164a95ac7bb0ba54a5e341877ea52314742d7926d891a167a92aced302fa3afa920c22f03d147fe24685a2a3d719c43bc51e78af21d528e2c2370c5d46de444854ca367109c22f51a98c221d528c2c033256945c63ad9296a2931d9c92a45458ec2) (q (ReplayFast.packedGroup 6 0x3752ac1c47b2b055696368932eab47358c2a58d4eab4301ec03c83a4ab3f020404183a4aa4b19a4a92559d99b2183c66e4ca5994e32943088ca2911b047c4468580ab37183c64555998c22312a5e5c6111795565e40087ef023956562f182390c5a02041d246038bce180a67ccdff0ea6391a679d59519e6185c67c55958c22184c67a4d939b26363c1928d50ab2717ac6d655918276047a65dc5e31976184465c558f8e061c3c26f85729c0f396472687531c0d4686ac68db5234236caac6d58d0ba2173c723558d9c7a173471d558b8bce562611981e4ab0f14742d055838bc617942ad845ea9831f3404e54af88fe1102991c2ed04721b5a90ec34f1ae546862e58db0a2f7373c6b583251c0110e6033885f087145e623f80f3098e1462526cdc10bd637e2523c7c322f1267699182d8932b46741614603846207922b8cda91b460c946a9442b85ce1b5a1d0c23907350dae347872d237d015e02280571d7d0ce68d0858080af015c0238edf07423bd40248f030ae21804788919d1db60ce42158f0a8673011c76f8057233a3b6c6a58d4d00923c0c2b88603133a54043008f110672243c1b58994933b012478180471dbe15c43008f110c06015c19c8d4d1a961bfc1d0919d1dea3b6c2158f0b132b52f44ca8f008ae3015c0238edf00923c0c2b883631dea291c2b08f0b233a267476d842b1e21291e77a80471dbe012478191b31e02467476d899d1e2226562f5837113292676116899c8ae3012478180471dbe15c41058029121e3c2c8b38edb00ae0e8477a842b1e22267623e862c921f05442b081308ae3011c76f91671db60124781808300fe15c4785856108be00ac0984571808e3b7c1158ef5045a3c4402b842b8ea626741b8c3251d55015e0248f030ada0ce439480471dbe01247818d4d1a96284402b814f02a210ac77a8f0b0c021d4c78840579422015c19c8729008e3b7c0248f03009a35346a5857106e20dac1b192fb1dea180478887530b263c2a02bc0491e0611f4788847b1e1611dc04083390e520c740238edf0012015402b8eab0a82044c292852b0fd604c4424834706c6530477a4339808e3b7c0248f0306720d8c77a8a471e16243c23e8a4c921f011c76f80491e06243c526d17b1e21243e116921c8ad3109c221433980923c0c2b680471dbe0124781918f1e22243c78583390102020c529875307463bd219cc90f1e16012478180471dbe463c78883390262053ca5743398ad200acac184431e02294c52687530bd63bd419c8edaab07011c76f83a1295f3bd48bdc75314a5243e0248f0302a2243a2b4c0491e0615a4523c1510ac2243e23d85908ae304c401595010c06117a2b4c0471dbe15a4115822d1dea15c478545699a9635340248f03008e3b7c5238ed30ad2243c77a80471dbe0d8c0a683a28ad305340c5836d026604b40848568921f0dfc5238ed3029a011c76f80491e0635346a5890f295e15b4098917b0c065402a57c14d06e20dac2fe8569031a04ba487ca471da6053402694af121e0212a57cf0b00923c0c23e8571a95e3c422b4c5690ae21c52a57c753142106b60d688030fca044a523cf0b2b06291a8bcc805035910ae040807f08be45e42158371295d5616115820aab07012478185d109be3c1aac0d193295e04b2abfc1bb03c155f63929296aaf708a411b8608a8e31474a38557986221d241bb5577862e094c1dc534f8c164d3c30255758d0e0a3aa8cc71b2a3155ce07784d2aae3147489d556fa776241aab6c739237d541ea8388e0aad708c40f4540b8a4a502aab4c7370a3a1b7aab3d35d0f151b7e2d6913a8dbb1b7c32586dcaacb0e0c86b5563829a04baab0c713224a0f02aafc7310b5a15e4aaec77126721d52aadc2ff0e7e1f1aaacc88511e5555e47d88b70d65555639b878aaaa71ee43b952898f864a22aa8c6170ea9553e19085eea81f1da4a07554d8f4a1e02aa5d5170bdd552611782f0aa8f037416c809d0f9a20a2aa2d5170ea9550e1878342aa8346fc32083aaaa7f1d1c302553d86220ee23e4c1cd0f924a942f7553ba8aa46faa9cc8e30ead54de11981e8aa6b0bfc3e3553389061102a98c89f11fa1ddaa97c7650e8a54b61848714aa571a3c33684f90d6554a611f83aaaa4f06ec10355258d1e1cb430b8b49237d548e24c84a308814cf64848907254a22942f7875703924cf2a84d5091211548645888caa8e751cc483551f8c2e17bca8ed5170ead546e2928592aa33185c2f655179162238aa8ac1552a2703dc0da4cd38d1e334c3c55511861e0cfaa87c291051a0774125802eaa1b149c9d0550b8c1e17b2a84c8b70d69541e895878aa5071c841e38772a39714b48a64b49a3961aca5a0c18b06d24a0a59fcb41167e16b45a45505854207caa81c325039d540608581090e2953fe24a86ab29ad53f600a800d017a1134a7dc8770fc153e635282c289af03f408944cf89ae1944267529b81c64a6c28254f7862e094c1df54f5822653ce1c688490fd5535623184230222535421954f18bee07d2a77c0e310fa1412a76c007013d0e860a7822b06c60e82a75c293019d13162628440a9d3194c33184d291230194030805d11221602a73c8770ff15396192854106822ef216dc7c1105e0b6a3eac43310be1f52a71c62f29c301fc2c954578106515aa6fc0f90a31537603c8592a9b7) (ReplayFast.packedGroup 6 0x59960aa962e8993039c26440ab893602aaafcc2332bf154661169664a8a7084ca294b418cd25462084c109168152560699494a8a308bca28546781b2519a765c0e51d95517e0a7945e91bb04e446e45f98e6a17e246dc22911b5231e34d88c6916b08d445a48ef8e8a23baa93c2272a4d015e02180568ad311dc2b456f78d0644a28d2c1bb2349463601e918c90ab0fc442a91b0adeb08fc1f883aaade717841cf91eeade3101ca9e5373a6e655b2b59c30f2d655bbe9ae956caddb0b9c9f756eb87ce1e943c256e987ce1e12b73d24911fe1dd2b72c1b303620212b71d15f07555b86319863929195b7e3a4860aa4bb08d492e56dd8882009c05956db845e07822b1c56302615b661b185590261466e1af919aadaf1a0c3c356d5890618b2b69c54b020a0482a3fc08300fa09dca28802501650016a3f800500061fd409056d1808a04fc3e156cf8d3a0be215fc251057e025ab66c6ab09e55b2e07f814502215b26112814b0f8552c60a587530b09219e01c88670f86002c219436786ce52c2b63c325022d5b1614d95e6ad874d5c31356c182ee579ab5fc64b0cb60a22b5ec03f01e6131c04296bb80421102b5cc82d100d5ade3668630ad1303ccb445163846e458ab5ac0f70a314e7e292939ead670c3401756b1846e18c2b57c69d092a19fc332539f968e14f49cf8572a4d7053493552b18e864ac29bcc76926f1105635484150f455ab615b96ab81d6449a8e6d1cd0d6d5aa633e91c8acd3582c0829668a9bb49dc3f780bd001a0472164c07d29b90b06164865b05815a9e20293e0ad4b506c34286ff0f0d5a8e8ca87270ca61e1ab50c90d0f215a7e1889320ad3b1794221550b8cd2542ab4dd5ed0b515a6633f82370da248ac26656978cd64a0ab4ac7192acd02ae055824b01315a4e34c8604ad23058c3fd87e2a94703f4a51568f827252d28c9d1932bda1c52b46c56d025d5a2e2f58cb8ad13131c05954a1a94221bab43c55f0b255a16b0e845ead0712c4b40c0892d0159ce1509672ad03034c04f567f84e21992b3ec1b903e559ee01c846b244159e63eb8800acef11ec0425675830a02f2b39c5f703f159c62af858aaca711ec0aa92b68fab12bc3ea9652acdf12242ca42918912223a143c2870ca60a42b36c1510ac2164ab35c25903c5539e09094e708a159a68a9811c911f0554a3c45838b06528444756678416469c30256658c02082ab31c157074559860ab9630acbf108c226565d88fa117ab2dc1572cb312242c9459182ae12242c85597ab2e0692b1ad6350225595e0aa80e92cab06440da565381be12bc04f565182de593e07781b4ac9b037c258964b8116027ab24c2390109591e29385a8ac8b0554b21c0e9036959060aa81b4aba321243fb549181a612cca4854a38272528cae8563f81a65242b1ec18d036958ee04480d3017958e607e9637822258d63f2880303490da61b4836f0e2958ce40181aea36b03f4af54933895a10ca3f0c249236914163f09277110620042828063034d24c64998931010958c611c83a4ac5f12142c954d180925342b16c01b003a0212b15c4b3013d58a603c807d0b2614942ca5627aa0257dab12c4290881588e02484232691588631482452855587e11c862ca36746ccb0ec6a30c0d024e0a094a6812302440498664ac3703f43f387f30226048418e83470635586601a81af100620143f296178f86002408856158906110ab09c2a1017555fe113957eac2320140d2560f86da466ab06c181053602eab05c18128c91f1601a87c4ac1300d40a284710f89581e21185f7089d581613e82f2a8f300ec077808489931324a3c560389ba13a43325601890a1462affc46308461134219886510dd532638c8772a50b0f8ca644ccba50a332c66085b1193d4a169428cca856f0aac15b8664abfb03fca6a54ad8a96047a260c0f30982024c05940a1814252b4a2955fb81fe0c94089462f80fe0204300862eab9b085cae655f9890618c2afbc1510abe04baafac7c12be721241c655f1903207da93ac13b020a05d493a811cabdf03fc946c14502224a342c055ed8ace042c09753a3a746534a0e9c2130372074a002c8712442001422655eb834e4664088516381f2458aaf4c03908da4882af3c08d0175579639381e4abc7355c2fb8d62abc3152c6c455df98e6183c63a548181aa520294fc04d009e523a6fbcdf7182e2f8c1f78ada9bef4a7c1f883f7157d37061fb8ab89abb35746e08df7064e356aaeec0d51a85576e3588db0a7071a1437d9382abb3184c66a55d7895e037c05155d58646050c08955d38272574607e811cab9f1c0c388818f03120df2ae6c34b0719572e3098c7eab9312142ca55b1821a474aad6d5ad1c5a11ac71f52b9ab624ae46e755c7864e514aae2c6cf0c4d215e42b83d2ab87197cadf870f0e22178c2f386fb009e40f4105919d23a60cfc1b1810cab83039c04780ceab7f00f401d828eab7b036caddc08b013956e62f39488ab6f039406b8d42ab6b06441654bbd864e2ef26e1c34f171135766e18d5d064235526e1c323064a370aad9c343073956c610f82191b7956be01c80371b8956b6239846f1c4d499e0dc9266a957036c0718d20997b1f0c3df87cf0fca52aa65dccbb197956ae01a80391ac156a607582b305f1569e71f85d11c9537566ea8df1042a37826eac2230432)))) (q (q (ReplayFast.packedGroup 6 0x60b63969218b0571a3caaa53d78ebe1e2c48393d7120960a61f5836ab04f178c3138e58b04b4afc97757a78e925e9ac11c1cd280a22e419758218ad21332c0fc3f72a5123be3d288eea91b0fd434b824129192cee337866d1675607693d889b0b3d606e33182c68f931cb43ae85df0c2e1f22a9cc37f2a7160661d89817a2be22cac0ac15d0ec24fccbb5884f2ee2169ac09c72707ca1e02c08c5bb18c9603e3a29800a36f46dc483580d81c60894911580b8cb60a32c04c6972d29601e340828ab00b07fc1ba546da8da1dc2c01c611280948ee1e4823f0cf248ea46fc3c711bd600635387a2a82705748b29412afff19a446257fd8f62493abfdc3f32e015fe62e38acea8270fcca0956c581ae5b12bc2c3132f095fde122972cafeb43b4878875321815fce3a18714afe319f43d2877eafdf08fcb8d57a3836a5e8abf6c03d06854d3e22e87470d464d3ab79c6932de55fae47e930ea44b1e0c9128786afd305749fd85a0a7af49ec8ee93d6afcf1a7428886d88dd31d7437457e587be163a29ad2370a6a16a2bf1c40f2e615f86895836aafbf1d2495756e7881e464237ac84f2dcd1ba637486f524f64924b73c9072a811ba632286e891bf5b9c46f52118d3e4842b88c69f2e215f7611482f0a2970f7c8a557db8eca1aa490854cf80fa533abecd04f2faf3c2c0bd8fcaafab1a0c1ef8784afa71d143d1578787c25f2229ac5330a6a5e1c33257d18cfe1444a5d57cf8b8e170457957cd86160f5cbe057cb9df63edc0bd903289a3144424a84d0af930b9c903c245240d51de2889476ae270f74b8957c78f360672bc6c0fd02725e32bddc3d92f755f160cf8168af870f7cb4f57c188164c82a9ac7332a695efe1848399067d5ef63508604a7d71a149c193ea888f120422340198032047abddc40b23295ee620693e0af6f03a489357b5881a44e299ad59f26695ece0568170af63072419d57af849e4caabd6c1eb255d5eae3a592f6af53053c9185243881e490abd3c6a30c095e96b598714af4700ec0b4532b86164caa1dec40907795e8630694ccaf3f013c028860aaf3b198c145579b8cee5e6624684b8af2f0f6c8ed5795837608222fdc68d0c261cbc2fd579387ae476abc8c039006612f2bc7d279034d5e36a21811caf1703fc08941ad81fe05040d65789a332069abb7c5e12edd4b2e015802d25955e1e128824d005d508e2079422803300643fa452d8a5a1c52bc2c315005d5e0e3a48608af031aac24f8664aeff08141ba577d8e9208141bc5739a99a5ce4891577b8d06531abbcc35f058d5dde040807f0c611bb633781cd0c2e547c2f786ed25855dd65a09521aa421acabb9d4b902d15dc6321927aaedf1cec93d5721861a5c82bb6c6a10e82181abb5c7611136228493d92490c8a0ecabb4c7c329dd5c861239720851f1944331828eaecf00f401d8286aecb07ac3035763881250dabb0c747255d5d7e03f807905e15d7611781e2aeb708d4178575983ba0a3a9b6c3d526d95d5e0ba8faaaeab102cba9c24f07795d4630b8d00ae9f130c2658664a84f102ca13551f8cd2547aba6c7c711655d2e11a83a2ae931a4435a569f88065a7a21fc429087d5d1e2049194ae8b0544af6574384560822442c885119153e610294f8ae8308dc17d54238e92508ab9fc3a306815cf6188840507815cee127840907814d2eaaa851d26962412b9cc23908fa18c2b9bc6810db50a8e34c86d905464aba9b4c24726d15cd695288b70bde097435a5733829e04bab98c2050e9253341ba860d06fe1d5a8cac24f23295cbe181815d0a3a45841d6572d8d3e0b9c34086d7051218340e4972b8ce21c7c2f75729893202c4b93c68709a95c9601e807500e60e8c19d5397891a16bc9cb9370ae4756cc19e572183ba071ab8fc30b26615c763348617254a22dc5a084ad0d655c6e3b99245248d5c66340824905115c5e30b947306d55c5611c8630aa131a3c334836b0c2e542241fc1f1107e1cf6308873ca4871a94a6682050c1a490ab71c8f30c825b8ab89c2492a795c4612286810cc95c3e0ae87910f1e190431f86eb0a895c363b991b928055c2e8a291b927ed55d639186172dfd5226343957529120a3298dc48d0b5e4c6ab84c6750e46185cb7f951728095c1e1e5823d059e45149779705904623fa9aed35d237d5c0e33587210e5a0dac30b8909120e241495288a50f7217bc3ab83210ee55c06941924527f154a618083c52a51576630b95d8adff0e0c3998756ac3704e4b0d561982825862a6dc0f329b500160228004a7b31da49ec56f38eba5bca9b9c66b26e55bbe33596eeabe70874af951b5827646d22c1c1450b05588e23196228143084c05055c38c9a570aaf5c1412bd553d60a194f4a5ef1da497b52fb80a24bea89ac7612269215639c8854ad9311d4b645669830259a2b39c2192ce559d606c9674ad2b1cb4b4a560d811a5832a7ec0d929f9538e24494e28dd318ec37456f586065bd2ab6c68f2ad95bae33e96eaadb30544b6c56d3827e5b4aa58c47529615b1e0a196c6ad7b11fcb5e56b789125ada935c04d24d55a961f396a4abf7050cafd56fd81b25192b03c46f2c0d52b609f94acab8f084cae353238d024c8ab7dc141022153c610c94f0aa070874a8153338e5e4cca2b1c1510ac55be611996d4898b121c26254c787ca531ab51c3d92d45) (q (ReplayFast.packedGroup 6 0x2d3aa00c019190d4b2618192c8a6f71d5c926cc870c2e325247bc0fd292d1bd612083aa8b671c94912435ba52a1dc200cd24d06b6006439386f50f1248921adc3f1120a21341ad83030e661bd44838909254a006447b85b29687127c2d448f78e4a1d84894867d11ee61cc5979529174923de5959529174116ce591952917310d6e00c928506b514ce660857919690d6e00c86850dea0d6c38b878686b7006434286f50f0e1bdc3c2835b120e0fc43c483030f5e229441e8733173231241c196ff26660d5430697ad18950d6e00c86850dea44a200cc6f50e660c0c1d38019168661ec1ad928f16461d842d98b2a86b70d6c00c87190e660fc42998c490ce254246234533988a23dc24c9729270e11fc22185330b5123de6178719120a1ee49888c4686b7006438c86f507e21ccc181876106b661fc47b85b3186e44de058816e9c43147462c48f78e660fc438c8b43078e2e843389509173d0d6e00c86f50e660c0c3b0835b0e5216cc63385272a1a150c24095230b5116ce38c86712a490d6e00c8b43078e0c0c39983f1120e20f41ad89050f72242495286f50f122e845ce85df0ce24dc4293987d169e23dc5d288a30b6523de12287ab2e59215e293853e8033006462845f1884e110200cc01918f50cb642691dd280100662f8801918c2285442b8729120e222437a87330af223dc9d8837f067e3214389832c90af006448388a517521c7489b8c7a8033314463d80190be214944828a1510ae05cc7108c85065b0c0c39983f1120e20f41ad890b0f76241442688a512124a9437a87610bbe1c6c93d832d0b364deca924e2180321ca42928733241623de48388a50eb21c6c64248578e520c743c487ab0a4a213437a83f106060e9c1a3841b15b2388c86f8f5d11ee08fc42b853e80331e243d585f10a8e0fc41a3839d2c362ea41a38789074e106c0b98905109a241c452883d106a0fc439983030ec20e0c38e95291c0a49ec29085231fe6057c00c45f198f638846378c850be23142c17c579197d17c63b08303120e1c6c39985df24f6146c4529137229a17c289bc73318c244dc5d455b5832656d2215c6810d3e10aab0dc347073a60bc5d44e218b6a31ba42bce210a8e157c2ab8fbb061a0c3cb0d8856b0e31a74279571d89f219b435b55e98d1e1aca2f8c5272a1a1ca42a184812c4a16a2196c37f2f625c5caf485750be210bc9e240198e660d6c1c196ff06ae0d543ac813f023e08643fb87f10fca0444196803700320742b8bc7330eaa57a43ac55258e52177c4848907254a229493d851b2742150c2ba842f2a4957a63a985d70ba6038c2399870a8db238c47087b9225651b2a92c5f30eb24b560e492d4a7bb1a749ee55098b5a4f6a451c36b120e2294a9285cb2aa1223609f888c86b7011c022835a8b671c64c1a836b120e229448492a50d1e1ccca8497172a4a2d04aa8971d01ca0e1c1c295e9114616cac42c1cf0be55006a0085a6b10706ecac458818bbe19ccc3c587f8cee16bc9ed587db0f2122c2d4587b87922d0ac39c8a530e561e63b0869704822312c3bc7270f0561d638d830307060734a9483c5308e213ac39c5df0e36235cc3641ef8e3a5bfa00cc73306aa0d5c3ac81ef027e0062c38c387070a488ac37c761047e19bc46248c3891a230a89bc579226d61b65a09551085e61ae2ba853aaaa31c6caa8584d8ec66132c34c4810a852cf6217854290231c6c33985ee8deb0f0c4088b43167a1bd4b7ad6f517516196164919e8deb0f0c1f883030e661bd4452883d106a52341c1871d2dfe0cac194835706aa08640e887eb2d1d07460dc81d0aec315e42e9570f88ea1f0a44cc89922825c3a161c2450d3e0b9c16156f587c22cca66ac69f05892d1633182c496871ccc38c985090230f9459e88110e3a2d0a408c3c307e20c0c39986f5114a1ba428d88110e4a2d141c19868968b2cf41f28b4387ce2c4a59ec3c3121b5bd4924890d249920461e183f106061ccc37a88a5107a20d4a468789074e0d1cc35831d07065bfc195832930ca0e743ac835706aa08640dc8579167a61b43d790c7083605cc46e87f703a3206440881f52666074259ec3c307e20c0c39986f5107a61ac1c1835503d62294b7f875930ca15e441a83290c1a33541f38b43167a4cccbb08b4499ab08fc0e6885519721a4cbb08cd4b0db0f0c11f88550d1e3132c35c3e5173161a69058758b0cf13e4a92586587861ccc1f883030dd21bd4452883d106a0e0cb7f832b0eb20d5c07e84750a924a32c28c30307e25b843b9985130a5618e12282c484f31d1c352860684d709ac13c8664b0c3188c3a3869908ae1812c2fc0a90936134ac2ec42f306550761c1941cb0b7092417858598b82315ac2bc5df18e561563cd87aaaf031d9cbc05853adc24d72c28c8f30c82457c8d8584f91f64a94b96584d8d564faaa9fc6a52a7d0ece18183b2b097184c57e58498d021b5a9dec3c9277a49143bc57758c2e5dd2b77c68f2ddd5d9635087412ec9611e41a8328b08b19fc01f803b09a1610e3358770a76f177c9db937088b311642165841809a012c0ce583f8b2a15cac1ec7472f5960ee37b88c6b073184433a9822835708fc42a41a98352016c0d55837aa0204d2c1ac68f26e560ce30b9545168160c60f885faa2c3191c321916111ed60be1c190c6aed70fbc181815d2ed5) (ReplayFast.packedGroup 6 0x61ac2e957b1a63e08841118756a61319dc2d586eb0dc24c2498954198b564704a0c878f113e1bac98948f591ea17629e4c0f505f54756a16968e915f22bc8ea93c90f22227c3708633269959262439648ae5b1834a02571b8b5a4dc2b8bc4f3019a1722b67c6d90dba19f43d55697845207041538206a4cf084c93354d98fe6205ca6c5539811202eaa4cc0eb2d9e5aaaa00c481007e012c075925ca78b0f6c1de53b7885e14f2087c14501fe043a9bdc0f105f54cee24a8511099949363af93150a3a4cea41bc8371936074460b873307be321c38d8c532252493439288ed0cfa2cd464a951f039207348ac8baaa593449448043bd849e0ef2929c67f2e761c449299210a49b0dfc905988a906f20dc3b58c7d293216b4638922918a5462e9e683cb039a611c47c48378e32462c620930f11f222940e88c170e664b24306924d31161d6441b937b18c54e0606f9608a49b1c6498788f9114a49341bf8759270220dc63153818e324c3c47c88a5249a0dfc306937ba812323c9998c86a6d3502463152c98e32462c620930f11f222940e88c170e6607bc3ab8bab06fe4936629920b87ae1ca49c6518b8ed61eac905918b0c1a493490dc5110d3a486a905d371190d462e38c81d1182e1ccc47d88f9254a22940f7875717560dfc1eb8c872f625caa8a7c24f2701381644f97ea907f5cac94a93708d33026c8a7454987ca48020e8c01903a2152438c8b6f107e1a6459a867907924b243b9483f87da00645d597010ce2321a34cc1d100322dbc1f68c530a921c643b58347074e1064399872907c2321ca00883f06fe0cec19f81c90e261a64b9592a511d2482c3aa4699990e184434c8c8e907f152400c8c53190e19c42ef94010e5207445b783ed0e321dac1a383a708320c0c3b08733107e323c34c875711d2238c95288d50bda146c59e46998d32314c64383e10e520c74510860d0c3a186c70282ed23165d2c9c98137029e055c63e87ab21fa15e47ae90371f7623dc0d18620a3170cec19f95270e0e4aba702c68117931eac36b48c58a7a14a4220462181fa1f122a4c1d10032314c64d8b6f11da0fb49bd832b30ea2eaa0e8c0190c42318c0e885493146622c38c8733190e4b6c47c88a50eb220de2bc8c7c8c430064643801903a22eac2a498a331164b6c47c88a503de4ccc3069409191d074600c8c530a921c640e883030ec21ccc3108c63118a20dc59a8679047e1dccb8d88f315b654e43e38a1d8bbe321a41bc76b0f5620da462c7291446287c3b083c307922cd4340824505ce5e1c1469369014e47ec462851d18e21d9ca8685430902462cc4e48c5af0e321c3b59499276d18862a4801918a631f40e887190ed61eac3108837166a19e411f971b15b616e463885ad0ee623f43dd88f9114a14943948a21143a482cb8b4837848a0f84bc38c41190e613c89746218ed60f0c1e48b35190e0914bc386712e5a52641ad454983a21ab4149801906061ccc6298c9b0e4a23b41958c7d244a2cd4c458bab078608fc38e8837190d147e066932686b31234462432b87ca19f489441d1852600641818761074e1ccc1a38bc926f61dac38c87a9278a0e74c4598a31c0a43041f482591756318c64a969711f220d441e88a524f60ca419581ef0eb2147c2a48145022218841ac81d10fd54f169bd871900320c0c3b0873318a632543359401166a0f243b988fb11f24a949e28c86aa7314742de8c70a78b22942ef8b412aa249ec21785750a364f12a00d37b00323254629872907c2321ca9c837f28020cfaa9cc7290e321ccca8f81c906865006389989ea6f70064a00937b190e0064c4587330e36625ca8f8b35039a2eaaa00c019190e6244394801906061d8439985df0e36326c64a924d07ca617428d871311aa54e419f537bb12200644768c9a97932f24c5094010032628cc4587190e664b6c47c88a526f5628e1e38baab14300646438bc931221494c4fc0190e661ca438c985d1929626699c92da97930064c4c87af19361c6c38e801917920f94900989091330fdc44c58038cea600a908c769242159d60469674ac1b035cb0654fd88ca53f2268c67f09a14fae3b193eaaf5b197cb9e54058cea5012b6cc10b2db124061ef83bf0dfe5eb448054e586fe539299ec71b267948d637f9234b13b5894b88589b890e18c403d8518b133006464d80193136624439285252392480433e83e5167a6264643589bb1221c9400c87af0cfa4894a6383c33136321c11f801931161ab414987330606627441bca21143a20dc5d5589d803231f2c4dc01911da2cd2c4cc01931161cccc4b86172a3a2d02c4bc0191929625633684f910f622dcc4982610d75624e24685ab09714b0e33a9405039a4b0a476c3e70d0a44a241bc675039a0ca441b8839254a2084476940525de09a43ac861d0c3603742bf931eb1230064629585da742150c2ba985cb11f19d430894052a2e4ccac46c1410f89622e1c18baaadd31a14b7457bd8e825ef2c44c6172b9561d600c8c8730ea2cd2322c89b114249ec924864507614ef633c93bcb10f0fac463587f8cfa531ac3ec1c1041d61ee15697dcb0ef0f94c3b5873a3ba234a2a8c049008a15429c4c07d27115eb63288786adff22a42e952c9a48a4b22585c68d0d652c2658486131615586e5ad82cf164154965d29523969e0b3c58954978706))) (q (ReplayFast.packedGroup 6 0x47e603991f9080a484c11596a7074962e629291fca2a35e148a858a98a3a4dd2b7fc5ad2dfe629e8ee87b926261b94987522f8d3a01440258495245d0c6e1b9831aa3531cbc8d4589f8d421d04bcf589d8d3a194426d86d4b10b1d2c1898714b0f30adc89349e393c6279c0425865896258fab3bc0512ced53a607880f929d1614e3428786a36324144268907106a242441092a50cea08fc18083c50e460734a0291b104ca0ca402c832f0be611bc1118392aedf1474bb75821879208fc1fa97ff8d2e212aa23c68507ba0924a238786a61f16bc98757f788f2117abf1c737237d5f763738772af4b01543b3865d094a5e92bd7d86502d15e662ef97fea3bf02a426a47bd8bbe19c48ef92da897b1ef41d844b7897a18dc25b573f8bc618b2b76c6770b5e5e62b71c3e52449522e95294049097212cb7186e729155b8e8df86e110955b863358772aa83242c42983030e725502accc6730e3e16bc3bc55718466078aa64c31704a60f029e8c05506860cfc1189392a7633ed40bd8ef6a3d347a4179535f8e6e559a89dc51d0e6e44ea296c7670a594cee35687aea5ab5b84c2996e30ee5479e891820509de0b0241bc83717c544fe02a8075007a01ccb9f4607a31a182cc4e860699a31124a384cc78c2e18446444cc18d5a1ec2394c04724cd1c9e2e08c5480ab01542e38729188e1ca456498bd313e33042d6937111e6481439380550e5230142d6815d0b4214746104cc180aa1ca464fc5bb1889307e0ae93e70de616822d3c51d02ba169a393c0550b761ca462287290e4e62f42d68c468e4f1c9c3948c5100aa5ee4c54989f0e520c7438b89e113ca2b246238c1f184317046214c1fa6e223f43dd88f9114a222433887312abe15e430d861d276262443ac4c1d8f3641425fac73123cd0156394805518a52fbe1e48b3497d31a04b764b3f8342068cafa485d86ee5df420e48278cfe4cea406d0a50bd641823e0c0eb055e5f7237cd339299117e630684492f79166630885f889270fd41fd8bcc854b30ac00c8bf4816f1f041c64055b15262f4c4f8671101a1cb439487170df6015400c80b726e24f6c47983fb225660b46028c4d16ba1254c3a40b7b17a02dc39482a50b5a10062de8c4480ab62a4c5e989f0ce21ca402a982d0d1e185c05c8909120a22dc3dc86b326e2018e2e58c4680ab62f405b989f0e52015496d937100c61004c54872d317a1a5c3c58909313e19c440680b70bbe1c9c39487170b7a124c2cc88270b5a5a9c5f44599983a16b460f4493879261e459f9477198e33442cc86de80c762f4c4f805526e24b6c1e1880d016e1c9c39486fb0df25d1ca7f85bd09262cfc1e48c2080ab62a4c5e880d016e1cb439488f322561e2c91c869700aa100403184938cfe1254066851130425b32200cb7b0b5a16f45bc40638e522fbcc538c8880ab62a439698bd11e644ac3c586970c821e3c47e87bb11f2229447d8821254a203425380b702e6627c394831d0e2e018c2a380550b7a124a02ac05527a1018e05b872916e1016613480dd04c901563e0840100c6015402c857f31211f0630e821d2e551006338838d1082210c423884910ba202c43288730802327c3aa972b0bda15f401b84330016005c3e081cf079232de65b85d901c2036c1334cb781ca037c1334c9f8c361d4c2e985d701c6141a60cc7170dfe5f8a5f3d20526bd2036393872918a22034c5480b70e5230bc622930d16e3170c6214827ad4e2f9a406c5bd016d124e6609571196d10968e09402816f02dc152c729188d02dec54872d0f12627c39498b9016e0a94c5e85ad0b62109445187270f561ca42498293101a331c19b8c9e901b1bf48a68c2e89271ca437e8c452f5e45345b8442587d60ffca1b8b5c866f486cbe892e328ee03c417b42e18af2154a152d8b9016e62f4c54872d313e1ca438b867126e24f6c47983eb07fe0ff4895923916ba1ca437f932117a20cdc62540b98e5a60b4a2a9550816f62e4c4f87293176242448292a50f7262f49b892db016e30141e198a90e5a1e24c4f87270e520fdc1e488a30f56313459197f716b902dec5c98bb120a1ee4c4f98a9317a4b6c48388a512121ca496a95993152627cc5c98bb1212241c45298bd120a1ee49d992db26e216b439683ff11464b5430e860d0ce24a942ef872918320f24c3c8c4d04820ffcc54872d313e0c7438b86f7255e07ac89f82a5017202dc170882b104e20342498017084a621260cc6fd1832453460e52d58786627c95298a90e5a1c5c3ab92d52e5562f6394872718a162eec54872d0e521e3c1fb8c04b1731ca456458b7a3721e42a35c7910f1e1904a3558b580fa62ce04081b4a88703f409c9442960f183c58344fd85a613f435b58b1a7ee2b5ac57d409191562b63478790b15750ac46058a98e52313a585c60f1615629e20797392efd62960a09634b0a31ce4c2858a1a40a457c89a589f8e52312219bc3372efd627623e82330c615dfe37f86f72efd625e3628664b123175c2e9814701c657d2c45c5bb18cd4b4696887e2b0eb19fc908555995a20fdc60645fb8cd617ecaac8770b0d75d7c46055d981d2033aa39c56909e5337e39694733059336e636861718cd335e66b8cdf0c22336aaced5d92b3961766268c490c2e313a67fc6130c1e33fa8aed82d09f24572c27c47b08bd611e3928542afd7) (q (ReplayFast.packedGroup 6 0x64c66e283251ac164be2f186271c2a1ab416f8de6b25b08dc367862ab25705040895929842e0d3c0f959258bc6179c14982a13249649e2f185e70176584c1499925841e375ac91cc67039a2c9ac90c0d501c234dac8fc6110c1e3242c8ec17b1a5d644ec89991b82ea05dc69659199c020d2c6f057418d9e5d02c8bc5e30bce08a4105521da43a36a2c8ac7112e75644e6b981811a6163de0459546a75705742d693aab1b706540865741b1b65d02c7ac5e30bce08b410558f3817663b693b98e7900206926bbcd771b1217dc6c0521da43a3692af1d5e31ad5635ec6b8c94b1a74e0c38885e70bca0f94bbd948708895186c698dae9c77518423a84731c755186a308e4ab1c7037412f9184b1a736942fb8db6b19b14fcb4e589988de11d471458179b8a074c6eb55858bc6179cac257ad9c4a17ac6e340c981925b52bb7c7870f55374672c8e2f0bd63742baed5931b6d5b5641b8c98ab4b178c24395a4ab4f063c8b45599a80a605ca94528f8472631a70ac2372e7d323e2f3975c979334742588e26819303249c185e70bc6321cc798bc91c2a55c459a959918fa323c9478bab039a37246e585cb1b994a3e06493830e22179c9474c8f8192634c5e493831932178c64398f31c2a323c397871b166a15d424487552e7e23a403f92a52cde50141958baaab3303249c185e70bc6321cc798bc91c2a55c459a98d30d9a5664c668baaab33032432698129c2b37c4064938331a6179c6298e151b9e0cac0f34e15a7062cd464381cd04ba639c5d54bc98bc6321cc798c991792385407a80f91b6e5664ad38c7c9c2b178c64398f319323854accc5750bc6323c3978c870e3603249c18b350e22179c3aa88e9254a50145d5928f87ca521c6294e159792178c64398f331a6392c70a86d318fa38fc2e58e509c2b2f242f18c8731e632640649383166a287c51198d30caa1c3c32686fb0f021b5470398cf046a373c0e68bab0732021423f98f6979303242f1864d0df657143bf40c98bc62f2406482390e1e1bec31692f3091263da064cc9b01922f24c7a8c87166a385430198e29c2b178c6478c8701922f241bf87110bce1bec1cb8c9903c60d0c99983c331310326388933117920dfcc7a87110bc61bec6438c8f0192326499988e911c64a943dc972b25b607241e18342819363d46ce98f5182e628c70a80c91b6e059494740c9b1ea35ac5e483472b322b6c06494a31b11032650f8a230cba197c2f385e5024e00bc05380c8ab3305e40ba8e1f06c23622a9ecc9b28b7628c60b52f38bc608e4b6a52bb81e209ec1f494292eb54a3e5e498f531a60d1c381865f0e2219343019595251e0a2cc76923105ce053c6b5837d1b1210740b994a2a51f0fa464d928f1c294a7e6888da704be368a6c7c1e3066a0a3237cc6f90ead2f265e487110df60d046c74e17845a08226c7cbab143e321c5e48e1725e64aec94f953d28b60fa459a97ad039a2b6c6d18d7502ea363aa2dc70f0cbe1c4432685e70bca0a2c053945aaa7b2eac64d875b190e1c7c50f85e3191e2f2497992bb07864a7c32f864d0bce1794a9e828b01620f6c0538c41182e48dc017830118e204a4acc8c632ede23e2a9ecbab1936321cc7a8b35280a21ac47c9144a5771c4437d833d190e4aec64d52f397921c4437d92f3067a35745d552f3aa7a0f6c979560f89125cfa979c7110e06634ca9e8bc904f663b41ba82e725e61072a9ecbc90e221becb07953cb22308a48f2560fa852385c5e498f507ae583c178990f81e205a2c83c4650f89583e11b990e9c2f2f24c6985e30bce641cc88822904120b9c70b94290e221beca9ec34107d1385ec6999073222178c2f3822904120b9cc78960f179263d432f87110df60cf4a9e8c9b251e38543678e16b2231c44c83870306ea63c4c7dc14d31f5643e8bd8baab21b01ec03f81b4b21301f403d973eb20f1eacc6987030caa1c4432686db01ee6424c83837932170534c6f59098e061c441ba99078caa19342f186db0dae121c116862cb20b37bc6e6825f1a452f26c6999052b72562c32a864d17916416c7a87110df6321c8b88c9ab1df63bc1ba59038a86163295dc65f0c9a0a245d592bb166964062638440b1ff38d42e78e30a4c7179c01e822f24c6078ac7ec5e30bca158422f58fb81ea637ac7cc7110df656e4c67833e9b7b36f42f58dd6a5770f2c95d58f78a82314ac7acc870bc663ce6478611193163c638187110bc6179c1bb88db291d564eac98da2b1df637c1bc58ed8cbe193414582e705da47928efc65d0c9a477a1adc35b0bd963ae32686fb0efd63a60738084b1cf0f9470a432986020f1c19458e3b1c62eaac72c64d0df605943c358e3839a373ac70cdd11be6097c69358df831606d2c6ec22d23c9636e2f198d980fa01ec31558d3992a1ebcc694d039a06321ac6bcb6f059e2cd2681c6170c1e340ac6ac6b11be5634e2f18c87191e183cc1358d18e061c4415982af06e9633e2f382752eb9576e6db95db1b4d63360e68dd0a5b30c04391823f039a4bbc96c8328adf737342f58e2a801b0034b7d58cb86460c9483358c985fe0d52c63c4872e7d6316329865b0dad630e0a081a4b18303d4bad525f890a497ac5fd00d1cea097c80e58bd96c20b3c59358bba0a244742e89118ad4f42c4837825f1d39512629287252891484e2e785cd2229) (ReplayFast.packedGroup 6 0x5040bb87c30fb602ea1a2c5e728a2371416e82350036375c00b880b0fca195432f87110df6382c1a183272b8e09646ca80ff0226050409c8dad1afe63041a282ca8b2303fcc9542dd802e202c00d8dd708961f9402585911b8a0b746d681410fee00ec04791d301f620a47058b8b864e044a414c65d0c9a09ecc9947f78036375c00b880b089616440ca82dd1b5a05043e68d1d0fee09649f48815979238aa3fbcdc5042603ac11a82f1289e0a4c70d9329068e0d4c6bf814f2e95164611a80170f9a179c0f1945104b23474add8d9485bb005c405801b1bae371416e85099a3a005c405801b1bae112c3e68d951c562f24b2542dd82ca64d416e8e0a8897389c2f380e501b2037c0718de71a7e34746d6816528a264d47058dc505bb0964ae3401b832a389c11591e50036039406c8de7055e34fa0cac4610329006e00d958506c635fc09c822b23ca0d7c70d8391068e00d432a865f24421fd45c595d32b720b1c0b9817d2c8636b200dc22b23ca0a4cac2835f1c360d8c6bf801b0fee1fd441787dd05ba379c1578d3f030e030216ec22b23ca0a4c2f185e70436088c6e28e2d03c6189c12c86ad05b9006eac2835f1c360d8c6bf822b23ca0d1c32a865f1716574c6f382c702fa086c1118dad1b8a38b407484ef007a38948c094c31c51005e01a86550e1e197c37d87f1002e5614115836306be2e2c1a3839123ca35fc0fb8de7058e04e407e81210a8e139c2778e271c4a150c07294c30f7e38a411185911c59005e01a8dd7008e006c00b8d7f027251340fb87bf08962054713444b9bae005c6bf8139289a00d402381f70f7e034400d88290896347406e80db0a1120a6437848508f2121c7148e251c5a152c2fb8452902b039407185099bce36b411a9392889700ec6eb80171afe04e4a268035008e1fc40fb87bf01fa1c0c38787110e12178c37d844b1c52563c97d8e25295a38546f380d71a7e012c04795b08897375c00b8d7f0272513401a80470fe207dc3df870f0df6055c22585473205112e0ab88dd02e638546f380e1036a36b20fbc461032a4a3cc7d8e2c832b178c2254017802e07dc6f340178caa197c1668815058a031432f8655059a205416288291bae085402380350bc6005c6d681410a11005e0a780171c36197c32a82cd102a0b140ca81b4905303942738e26902b005c70d881501a2037407080d71a3a36b469f808f0316033a40acdd7042a005c70d801b1bae011c01a85e3102a14263df84610a11205632f81411b5a062c20b932b0739112eb0f95ac802f053c00d8dd7002e0a64ba58de6802f375c41481f71bce085400b8e2701ca0b7c1b0c5e30d5a1ac43138e2c802f38bc6eb81f71bce053c00d85e322d6005c71641f9831206d200bd899102a1f6443784df09ce389469f85f729e2035c0078017324e11440b98547026507de0a7974b0037375c00d844a834f038c0d3401b86c2386c1a388150bc6006c0308141028a36b47149653031a57dc712802303ee38b4244961e83ef59cc2fb8d3f03f203a4a75401b86c2386c1a38815006a179ca26801b1c5a626442381f703723714301823103c60cd49b68e0b24c634fc06b80d32b55498e2f18d950752498c60741f7aa0a07dc69f92638bee13bc712401ba4c60d8470d814f009a0d1c023881504725d046e281b92a0a07cc69f82930532065c0678de70036023cb168d1d08c264fc3df57418472179c01e8085318e118471387bf01be0394ad5cd1d28a2379aa26c2150432379cc9c8e2ca4c7053c02685e300fa51341098215043237146f38e2d24c64cbaa26c0d100fa011c2f187bf0a136264b0f8e2c88970d1c6eb8047102a1fc401a87030e221c242f186fb1afe04e407e95d30242151c70a8de7042a56e4a26807d01a256ac97d87bf1a7e389414d844b0a1151360b9944d036a34fc0bd8dacab7304e407e81210a8e1c0c38887090bc61bec040815725f638a4a618e24ab571c0c38887090bc61bec03e80d101da4becba087bea89b05cc0da8dad01c21efc2738e2709de56aa70ac1731c2a34fc0758d9502ea45a46d64e1582e605eca418dac971708d42f185e7041651348f28363055e0d1c70d8d7f1a7e061cae94847808e08643df4391808e01146eb83631afd07ae07a81eb069e0d2c6bf990b1c3507ae07a8e1506fe07ac1c899391c5a1d4c7148155326223040b995b9108e35fcbc68d60908f062c0c48e1b324a34fa1c8c391108e07ac1c88b8b01ea0dfcadcc7030e2263ba423cdc506fe1c4437d8d610682211a5c5cdc506fe1c4437d814d1ac20d04a478847864a2e2a1c8ce150526085c02385e7045e5144adc8d1d063a0e44423993b1c5d64fe06f80d31c4e34fc0259162b27700cc07a82f90d9e1b4c71395ad01be4882ad7c00f01394ca60238dc52b5e06e499458fb88d2137c7125267818253643ed4e1586fe63e4c9d834f1afe499c23098991c2a38b2ba0ce272b57119471252679c5e63ec6d6837f31f264ec1a58e1b1ac2371419287110df60d040a195ab042e011c2f18b4f17422e8c1598d3f01aa4884933884704b20e54ba086111c596266230989908d264f6c7e8e24b1f70dfcc7c993b0696386c1a798fb1afd64ee6b08143042e37140dc832503e6204c420838cb2630c74adc9930b273178cae28e2eb26f059470559358cba1934c99c4cd2971))))) (q (q (q (ReplayFast.packedGroup 6 0x6d40aa853e9b5b0a4c14d98dd1a2936ae05a8daa8d9b17942418441094e112405a86550cba37140b9963f09e62fec6d686cd1a4d375eb478d0a9b8b02d422484830bc636ac07b81b500fe18b26d6c7e70906178c315932f0466346468996c71a1536ae32a865d09e536562f18d949ac3178c2f28db108fe2fec2208d11094e00cc04480d3013e58fc3e787cb02e649dc05f82931ac263746d2829b1b4e365636891c49ac31f9c43080431b6e11a46a9968f1ae635846d48143044a1f0a6b0cd611aff0d8cac24d619b6e11a422494611b4a114c150854728be36aa69fce470a96361a68ec3c90ef1341e32e84490caa02d427a84f2888b1c3c2f286fb088a1104240853e99e73964c6a8e4097ff1fcca564bfb8bca2f2e23f990086b71c7c338835a96331c3c2f286fb0a7e585258bd63b14db526c04e49858b5e2ba2004c0091ac122d6381870f1017013402885728fef01b4037973e853b0a7463c450994da2a042d68aa48953020c2c9444b80964f5216ec7ef31cd0b6e2fb8c0e853b178c67941eb8d9a189a00bc5e30bca5fda004c0170011006e06b829f2bcd005e00b8df9044208746f398f91b89002600d8e27002e37e40a180091afe03f414e8d1d05b6044c3f481eb101e03942258de71bae63c4c8b42db802e37e42f3831d064a0c8c6e28e0b0502079a14ec0091afe03f4022801b1c4e005c6fc8143006a341c32a864d0bce037c0f58113063a0c941918dc531f24674ac581e71bce375ca478e2d2b5a1b6412c9383069e1ac48c28bfb05b62ffc254829d052a1ef20f5c0fd008a389c00b8df9028600d42f185e50fc61fa43f7922108c256b42328e2508be151c0908347069e63d46eb40098036389c0f580090fd20b7400b8df9028600d42f387f71bce14246e28d9501fe044c18e8323233a562c0f38e0b1bae38b412c8281108e34743e683608a1300243f480170a1237e23fbc0171bf263e46e28509abf636520f5c0171bf2050c06880e501b2037c0718de71a7e34746d681eb011e06246eb82af019d002600d8e27101e002407280d90896379c69f8dd7072308a415791e4801300d400d8e2705ba005c6fc81432442011c6eb8009002e37e41c8919d1b8a0c944c243918e22178c37d831d068253d41a3916685bb11842388465327a38a200dc0171bf2050c01a87110bc61bec16e8d9501fe006c18e8341022663e43f187e91bce49dc41683911a7e010c06b922108c253d41a391671bae583414d8d7f325e6264716439181da365407f80171bf2050c00d831d02261fac42487110df60d0416e85e329ea0d1c8b38dd72b9a0d3c70d8d7f0722642c6d643919b2a03fc00b8df900360c7416e94f50e221bec1a085e3068e459c6eb834f1afe011c0a181130fd621241ca87e5100663e46f387e9006a03840d7922108c215f4714834582a25a1a00dcd9501fe005c6fc8143068a044c3f28803072236b42848de701c206940bb801a8a13005cc7c8d9501fe37e40a1834502261fac42487e9101e0b742f194f5072a0d1cc9c99171c5e38b4c0b86d30c2e2f2a1c8c0171bf2050c07b839103d6375cc8b98f1029a58f21c8c3911b8a365407f80171bf2050c1a281130fd21f446f385091a3a097c1b045099bce0e446e28d9501fe005c6fc8143068a044c3f588490fd2203c16e87f70a120974c9b4509802e37e40a185e3162e2c64a2985091bae38b48be834731e91fde1c8865f0c9a05941444509802e37e40a1861107290e4607b8d9501fe005c6fc8143068a044c3f588490bce63e40f2919d1bce01fc6eb917d069e0d2c6bf98df1c350d8604580dd01390d166ca80171bf20b740a180350e061c3c38887090bce1bec19283231b8a382c01e98f92b164b9c0f3919d0502379c71682591bae347406e80472b761f3c3e194d13132389427192f885bb178c1088225044238b46f386d1090e18aa0fbc8e30ea90656044809c8037139c69f40178036005c6ca80ff0fca045200dc0170f9a36540ca8d1d03ee006c6f341f781ba0d14add401b803636b418e81532461006e6ca81951a3a006c00b87cd2b7a09641a28de7046a03e417d86d31c5d06566ca80ff06c2006c00b87e505ba36b40a08113063a180c6e281f7032a086c10f8de72b4a38b21b0c047072256146eb42dd85ba379c1b0993701fe005c3f28113063a0c9c3018dc486c3054c00d80f30076005c4058145027238a46bf848522fe49ac6eb82311b8a0594705825d2b8d0b7600d803b01fe005c3f2823505ba044c0a281391c5235fc242926a85bb179ca288dc5064e64da0cac01b1b2a03fc00b87e51b5a0504089831d0c0637141938e0b032a379c45a86d3073a63ac95d41959b5a05046ca803501c21f0c3ed81951a7e5b0414d829f1bae386c1af9584832b139c00dc017101600d438787110bce179471381950036375c023844b05ba379c10a87f71b5a050470a8e1b06c20a4c14d8d3f0096142401d80e7011e00bcc6d80ce86c3389c1b08195263d385610a804705320d8498f4bc98962028a3fbc2dd1bce005c405801b1bae112c3e6865d0e1e193437d87f71a3a63947158543099a205691b8cca8fef026c1a2881501450d162f3825904be52146e242dd8a120b7469f8235002e202c00d8dd70896011c0ca80350bce51440788dc504260d1413d82f11b2a0a4c04681651b5a) (ReplayFast.packedGroup 6 0x1194bb44d2f81e2002454f80bf007e1c3c3888d2f0096023ca0091d301f60434af5815102e6033cc68855f026534be07885e728a200245fd8a9f090202fc01f8d8124ba36b46978e151ae2002454f848117f6195432e98fd09e5385607f81772bd534be05f814100122a7c2408d391a5e350c6998d2d043a63f46a0804908ca37126d6c0bf023236b26c0c0bf028201340288e151b0236b607e95eb323664726c0c009088a129c05f8d811a5a35c42328dac9c2b02fc6668d431b0605ec8da4e0b88ca48826f3c46924413766078800917f602fc02e80e3199a37ec0478391071a376c1a58e1d05662d326dfc5e71baa514495c4d8f8cbe19342f38dbf1b1e180a6ebd1532ba5371607f87c4801f003c0f94dad82ee4a6a6d5c54b0b0136a625394ee9b471c8cc114aef82ee5bf254fca9f15dd0b660d796b905b1364e2738d0895df0024577847f1b5934fe07080db1a2d34f602480471bb132be69f8e3495df02fc57780091b5a5634623870f2742567a577c0bf2b1a32bc5778e0718f1333e0bb978f2d81333607195dc995f1974004870f0df614fc32a9472995b00d401b8d5495df02fc004865d0c9a179c91b84ef1b5a01f4041844526ce617c0f18cad15de065c0674aef833e05ac32a865f0e22193457788e507820f7c20586d90f512bbe65787110df60d04387853f2b1a178c5dd8d9315de308e667861119992bbe6648c2302ba065c5774caf9c76392c7008d9d1c6e38fc6b58dcf22f601240718035043a043a656c04b001200fc326844530be38a48e94cab8f36106a5a6c19b019d1b3672595e11c6d044e089991f186d044e2f18cad195e185c65540bf8012044c36680be96331b4c3d846cd9b8a03a40aa86cd03692a4e047816e8d9b012c01f865f0bce17946fc8de725d600ba05fca93022602fc0048b4d246e1b3458c4b4d8e1e1bec040815531992c6658c8d2b036a05cc5a6806d009a013c6d58d2d1a6a634ca518347069e0e6c69c4b4d963206d401f87030e1e1c4438486fb169a05940c692f8969b195432e816f17f613ca58cc5e500fa3852446c10511192a4e00480bf1bae044c5498b19090615c469b92f31a72179422086550cbe1c442f186fb02aa34ac705862d2df208b46998341058a0c940da81931a6a34e438187111a7a0dd414c834b16992a4e00484830bca1104089803f0cba19340748a93153e05542698df903692a7e58c80089527375c2b4c5e303d5044e6eb80bf001234c42b484830ae24bcc70d81128ae3178cc964113801202fc698856909065cfc6d48da7044236c40728d53028600d42f284830882012c01f865d0c9a179c11682331b4a368c2b88047152636cc269808f005e03ec08987e90fd64884af99189069e63f46b94a938aea2c622b4c4e702d2354c2b48137027205146b98db309025a1a2b4c04b0bca179c01f808f005e03ec6a98db11b6e2a4c6d1870f0df62a7c0728da7072236940dc8e27052638a471581130fc6204ca7885691b5d38ae18e97a90ae138a638787110219389e02585e50bce00fc047802f01ce1c3c38880cf032e043254fcdb71526368c10f8db108e62a7c02585e50bce00fc047802f01f61f146a94a9f8e1e1bec02480451b5e35cc2b4c4770ad263f429f4a939b6e012c01f86550cba19342f185e70bca139c6d884731c4e36a41128d5331f211140a18da72bb61b6426980e5011e00bc07d87c5153e647c5494e2789ce179c11881e30cba4d9c2224e25809600fc32e864d0bca12040ab844131d2134a6ebc0bf1bae36e270dcbfb08fe365470d8d111b4e03742f28441094e4a3c6a98da90286028c3e787e7022e0c74ac585709c37179c12c9571253d38562208e0b8cba193407b95729bf3179c2f2804b011e382a6ebc0091bae37e407b8155036a06446a54df98902111401f865d0c9a37e42694e0b9bce00ba6fcc70f0e22179c2f294d31a96012c047802f0abe04326f3c70f0e2206240864dd78012352c6e2c19101d262cc6d6c70f0df663326d5c5e30096013c6a08d491a8e34d42fb85089ac319a4bba4d1b87c2078a683c34f2945236609c88f68fbf19d41e492dc817f002405f87df0d9a36ba3efc0090bca1f7c23f8bfb0882129c46c8d1f2c7e05cc07b8d071b0205340da4d07ad021f3c3f3968f1ac5236623f969d17f602d401f80510e061c3c38887090df614fcc7e92f88fbf002405a86550cba13cc366c70f0df615a4ac1853e817f00246838d610d9a02fc32e84490caa02d427940bf8e1e179437d847f01ee5a7422084a7017e58fc0b98dc4817f2fec69288d9017e345a310c1390c4102fe06b847f17f600fc68780bf1a1a582c3ed87e71bad02fe687808d0446035c23480f7008602d4026926b029a4bd407d8d0b0f8a050c68c917f04623454689829b037202fca7888190fbd23665fd8d2508fe00fc687808d1b56346c02d80bd0fb61f9c6eb8d0d009a236468c81431a15346e5fd80f7007e36b414999111a2a17dc1508d1b3216343c6d580b50e061c3c38887090bc61bec0c9892925f136b65fd80b5007e343c6d5808d01861f6c3f38dd71a1a013497a80fb0222342a6d5c0f7030a060468d990b1a191b3622484830d9a034c06b8dab17f6365468b46cd8bca120c22084a72c2a112436687cf0fb65a046d580f717f6365468b8dad018205cc38786fb1b8b)) (q (ReplayFast.packedGroup 6 0xe440f58d49007a2062414c155036a08d443786d3105121be32a865f10c756d417c48298a1a352a40cca8d0bd634ca286c155036a08d4ae793928a0b0d14069800d09ce34c2281c65d0c9a1352243c4b319391116ac78016868b0d1468f8445002e121a222c3451a3e342c2228d0c890f13bc69080d91a1111162a380fd00b65a3c3f187ef023e343c0c084ef1a110d160068d11068a34240c884451a42039468b83911a2a121c6858d0d001210bc38787110df6054c0aa98f91a3263c42a08d1306820c946e14487801a344406881b4888b364c1a2cd0b0012108c686805f01b2035c6908d1700c234941a285eb1a26633c0b74345801210dc42f87ed2d1d003600680db01aa342427394aa801b003407180d1001210bc1a28ccd1052023c1c88e0f1bb611142f394511b920024217865d0c9a3594ae38259099a02ca222c0e3068a00242f3800d28a23724666804b0076023c8e980fb085e20a402d880f0fd2383c5c58d64868b002406a84e709be3504211800d00c235242f394511a6617ac01d805f01a20d140268445090a054404284370452218c69a886d2c0d111601d84e70bce0034a2880d51a66137c1a28d41001201846a485eb00be10bc38787110df6111469a8d7f1a72539469544458012108c2f584452c0d0d1606a8d41001200340308d490bd6067c381870f0bc6179c6968345090a35142b9854b19ca338c2fb81a31a6a2bd446d819c868b03546968009084600340308d490bd6017c1a28d450a961134222c86f10ca10da1a2c0d51a5a00242f5800d00ba03442f181eb1a6a581c2fb8875151e206492e949d1a7107ae027991724ba63c20d4c32711ed02fe004842f2f5a17dc6de4061890e3652006c0e13242038c2738dea8013002405f8505001a34fc5fd8502801b02fc00481a90c9a111432e84d300c2050428284a70bce1434006821103d632b440483450f9e1f9c08b968f063a367c0f28569257245ec6bf8d88901308441118225043e363c6f241eb8c9a0024222865d09a6141468b822303d514360d4806100122a7c22284a7017e143465695831a3d143654f95831b2d003605f80090352003432684450cba134c0308141006a129c02487bf08d207ac6568d9f0ad236721a2c0bf00121114253864d0cba134c0f585050bce5a049f482591a7a15a4ab898e083d7178c69381eb1a4906a60048a9f09020d140048bfb035202fc0308141006a141454f887d0fd2143471e8def1b0e0114ac198ff08ca488411182211ca24bcc6ff450d80122fec40481a9017e01840a085cf1b0606940ba850c90fb06a403080bf10fa173cb478d8290fb0184b478d86905f179c108821b03ca3732404c803001b002403080bf0fca024c22284a7001a343c5fd850d835202fc6cc85cf1b3506a628681a90012356c222450d817e00240d48bfb0a0a34fc030814110121434b1980bf0012141469f80610282111425387e5001a045c68c831d064a562c689450d817e00240d48bfb0a0a34fc0308141088a129c2864809817e00240d48bfb0a0a34fc0308141088a129c947850d9a4a58cc006c7cd0fca003404f41a98a0a140c0d4850d101238fc6f8882f04423802404c50d0a0a21f440482250446379243ec47308d234bc71848098a060184b0c80be8a1b06a4281880911021434417c82f0092119443e48818a0a2a7c00486550cbe178c2f382111baa38941059779041121f605f8061028237146ce450d901221f42328049153e055c32685050352140c00484450cba134c05f80610282129c240803f015e45fc6df8dc50a1a364243ec6550c9a14140d486d9053a20be54f95831c6d143601a84730d62143443e87e72c2d202632a864d0a0a06a436c829d1c7d06a62f1862700122a7c24085e30d5a18b403681a88a07141405f80e301c237aa0d4c0bf00c205042828009088a129c0d4880510fa140c6f5857181c206ba0d4c64d0012111432e84d3017e01840a0803f0caa1f9c69784f3011e474c07d811080c32a7cac18009088a129c05f85051ab203846b185711aca11946b485cf1b0214344418809110220bc326865d09a606a40d7806105be0a4c6a8817702f234ac6af80e7011e2d326c0c5051ab2178c35686b10c4e35aa2b8c00917f615c26b8c17b2c7d356e288829c9aaf560c6a04d3d89ce3522697d583153d32b606d809315df50b4b2545058a0a15c6be280be8a0b002405f8bfb0a0a15c46b485cf1ac915c628280bf195a15c42e78d471b36024c3f1927715dd15c605f800917f632b466681410a0a179ca288a9f090237246a18d9900863904ac1857131fe38fc10f84691b8932b605f81410a0a03c40048bfb153e120401f870f0e22012c047839123a603ec086815131fa021469e98ff042208dc65687c508ca11a471f4cad817e05040048a9f009600fc04791d301f604443f588492802179ca288bfb01c637646e483251bf5141607885e728a200245fd8a9f090202fc01f870f0e2214140718ccd1aca37246cc804b011e0e44a00809323a6376c6fd87eb021a0c940a88085046e38fc2af8197297e0d1c099450580122fec22284a7017e34bc6b28d51195a34ac0bb8505017e05dca324cad8bce51440048a9f1a5e35545fd8d65195a11142538481017e00fc38787110096023c1c8940123a6355c6ad810d008e084c0a398fd1ac6) (q (ReplayFast.packedGroup 6 0x1844530ca6128123222534ca6f0c2e29a2539c60d00e600ec01f8077152e1344c8f8aa128122e2a37cc03b007e134437c49978eaa15d429e46f980ea01dc3188bfb00e600fc37c8c79155614f489085930b5a16d453946f9807a01d403b863120e63dd45fd8aed0e5a2a6c5538a910ce21be45fe8996953700f48398f7517f62bb401f8c1f153614f42ba80b8983f2bb4396866b0df2260c5fec05517791be638c8327064a1be25fdc073007e01dc392853d17f3546c2a14bbd80e600fc03b8bbd25592fc6039803f00ee14f42da859297db177c93e4beb8a3a4d649d64aed936a2bb450f4bbd8a4a2e2a5c7c5790e621d625c5c5930a792e2601f92aa969b19ac3bb4b37a47e191c60f4b198cee4c6a57ac87d2e492bb6039803f00ee14f454fc5c10b2529b637b87050a8529363898540936f3f647668f88936b01dc039807500e2278a4d9c7192abd23de4db899f07062aaa46dc08901a629b4a9c48838bbe478440d92ee910350141e298248a5b1d2c02a83090a5921d61f3887490fb015418497ec90eb091434295be90df013c02687130e0a0df2431c04f0096198c32c82ca8be311dc2f8482986325cea40cc2af05f11636a81949f2bf514160c295e688972dbc222c3f716b10e460b4816b050a02ca1a2c1750276565a0f5c315021906a6a048c0e82cf1834a4540bf8c2e1a3c338872d24322424b4a8cdf254a553a00bc00d001210bc38787110bce1bec05f80171ae605946a78543021a35f41c88d2d01ae059c6bc8d8928a235d48b6848682cf005c06c80d71b0601846bc405b9bde035c6a34017802e02fc0068009085e1c3c38885e7021a0e4402d8d311b1a036406b99131b62369c242945100c25d7406880bf007607ac0068d53001210bc38786fb0a86293ca51925d2439016e3878711021a005c05f803b00b60344004842f0cba179c37d815502ca63942a185a902ce036406b8345090a16342a3844528a201840f5916d089635a46cd8e131b9a06040d4444b801210bc37d870f0a86178ca3a8ccb094e477c8e980512bc6014400480fd29aa263470683271b8d11166c88d59020a0604a5241678e1e19742d48009085e1bec2a198e50722016c6958d4701fa332c25394d51aad005e05f803b001210bc32e870f0cbe1c442f385e50df615040b39451088a0434225816531ca45b42d483bf002e34ac6a38d3b1a660c9c4c68b8f17722f0401783c90b5e029c0548b36802f1c4405f8167088a112c0b2870f0cba16a437d85e728a245b4c728009085e150406c834500c2005c7258d671b963844243c5eb17790d16387865d0b520024217864d099a332c71e40178bce02fca28870f001210bc37d85410136563c00b8061068a3554ad1968b1ad50d16004842f068a38dc7068dc72f5a2ef21a2c0fd0a960d12225c00d00b636cc6a98d311b1a03f406c9913022236c43f1958f002e1fbca568dae888b02fc38787110889059e38780bf001a1c440b38da701ae34c4222c10d0721059e05f865d0e1e1c44c7285a9021a0e440b3844b1a8a152c222444b8a8e036406b8deb1bda005c2a58de882cf017c225844501b2035c6f5958f02cd111669b8d41088a56da225c70f001210bc37d8541017e026c02f8703089215cc0b380d71a5603f46a280e506890e4601d85e70bca112a1a2c05b00be0024a6a8cb9251a160c65f8cb50b5619cc38d877123a25e6a0b3c70f001210bc37d85411bda35646f780fd251a32fc2d68cb4817f0024217870f0df60d1406e85051032563c00b80bf1bd235e46f6854b0a760024217865d0c9a13542438dee817f2064282958f002e0d14069800d01a2002421785e300c202fc1c88347322e218c6b98db31b6e51846d7854b19ca564cc678166872302fc1a280d3001a034443783911a6234b48b48173105121be05f881900c21414ac78017068a034c006805b00be0174068800910de218c6d98da528c236bc211854b08a2539c43a80132be1218e0a9916910c65d2cae78d4a90c745a411a86550cbe1b4c431486f817e0d14069800d01a235cc2868d2c817f206403085052b1e005c1a280d3001a178cc78991710de02fc6c28d891af635dc44040bfb1e2645c030958f002e21f405f48818ea62ff243ecc8f270663c4c8b80612b1e005c2f18b191c0e2ff45f88e330a96139c6a0486fb1e2645c90e98f1322e018437d8009085e1c3cac7854131f2005c05f888110de21f46a48d410a9632ea440c009085e1c3c38886fb1b12353c6ba8d7b1102539243ec70f001210bc37d854110fa37841a78e0090fb32ec440811b03222bb2437cdfd069e377205fc70f001210bc37d85410e221bec1a085e317d62fb45c480bf22f52066282834501ba034c06f800d01a20024217870f0e221bec6d88d831a8637ac1c88ddb0a1a37ecc78834f0a823594c7c83411b920c945c4450d82a65952282c34501a6037c2828d43001a36c40aa80dd1bd6064446045058a0a0d1406e80d309ce34da282c34501a60344282958302aa206443781b502e61434c8b8391068e34b4414d4a31a551436030850d105121be40c806131e2645c43e88299a9235042fb8d34903301842428819105221f44374881801210bc2f58dbd149a0d3c6ba487d82aa5952437d8f10012178c6968d491a6a34e41a789b517f226cc2f5926f045e34ca40cc0090bc6) (ReplayFast.packedGroup 6 0x2bd44a28259006201cc01e8075256627f41d281cd20ae0c8c7994945807e0f0c57a8982807f0f5401f8a1689570c04a46403f928a256443e823d0d2e1d7433e8259006200ec01e803f2566260c4fe8675039a220c73b905b091612ac9664945918624461f28af490fb21f401d816e90fb0f5443e8a1691870f5450b487d87ce24f23dec3251e950f8e018807100ea0f8c17c976689a30f1c26843d587aa26d2268c3f5133d0f561ea86ad0ed61e24039807100ea01dc26884a70a321e9c31889110fbe1ef463c47df8b6213e488c44d189a20f545de8a390e2e01544c480bf145d1ef630b8a7a89a301dc1ea86ad007e00ec267853d0aea1dac3c4807300ea1e9c2c986310a8e134488484df2bfe4442268c3d500e601c403a807714e6134405c8a7a87ab0f5464887190e5a00c44bb869712ae2a0c9b2931087ab25641ea893d0fbe26ac4ab86770f7a264c1e5887d0e5a2a5a43ec6972acd1ef63de83cb13051ef611e869712ae1d7496d87bd11f61234952887d095644f44c58bf1131d21f696d88fb1042255c11e867704d207344c147df8062258c1ea895712a619dc34b87df129e275411e83c913351f7e1ea895712a61f7c49e871f0bbe015433b923b128a0f0c43e89a117121ce41fd88c31399251638f923b047a1a5c02a875d0f7a12345c489cc8fbf00c44b4894514961f7c4e2495f8e5a1d621eac03d12be01544c883d522b126464af89911376255c33b803113fa4b744b1499187862bd24afc9570cee257c4ac89912e02260a4c8c991137526ae38f87211325257e018895f07ea258a4afc681006226ac953895e93570fec1ff89bb04922694b9e8918933f0904bff499b87ea212a4cbc3c91095255e4ab8a0693231a0495349598062258a4abd84513b9254e02a92c492a348644a5d1b93085252634783fd26e5250e8af912b07ee51aa49cc909116e57a249bc68f0d6921d6127840329f11be69e692952279188602286208b731a3c3359566806300c44da4541891a16bc9a54031807e01d403b86f913fa255c01885410c1a18c431692c1128614f438d8aed0e5a01cc03b85750b261d5490188e913564a9400c9405138221d44c445418df200c44fe895715da1cb42dc94cd146218442a045b98df200c4515895713fa2bb40398071007e01dc4d58019138221d44c48bfb147a24dc2d6853d144e164c2dc97a2926f19c417f83830e36462c3b8894311f24b0445295751469249e0229316922300ec01f8ea5221212bc88d48f7a80a545c0f74875861644fa018c03117e227ba2a0d2390e3600fc48388a5132d00c6039807713fa255c01885410b2614942ba86730e362bb4396807510ea1d5447488e311c24a943dc912b0bde4c3c544872511ee29fc2f194090e8e480c31889af258200644a589d1039a4de44c848f7a4722bb243ac60d0c22502453f4541807e14f2018c91115da27f44ab872d00e600fc03b887500620fac3c78909120e241495288a523ba4c4c28d89510c1a184447b854114ba164a47bc725142d00c643a89110b5627f44ab871b15da1cb401f807500ee249c4a980310c1a18b41a889390eaa1d5c2ba837f126e150402a87252efe23da49bcaed0e5a1c4c2929731126d24e657689570e5a27f43c48073007e01dc47488e1254a2f9ca02851b129215042c992030b8637da1a8d315265a2fd2018c95310ea2bb44fe8957122216ac38d872d0bbe1d74018895926262f9c44d889f114e2384444927b121648e450094cd127215e490f947117ea1d642e9855106a2119430e89a1060262424accaed12ae1cb44fe851b0a3a24e44ac899b247228024cdc909120e4a94452895092b3255c4fe86111401254e43a8aed13fa255c488872d0f1e24244838905254a22948ee9313262a146c4a8860d0c2224e450049518e3600fca0287550aea15044a4c0550e4a267a49ccaed2812533449bc9c9003226b2493c927049e2bb44fe89570e361cb4039803f00ee241c48288a523ba4c4c28d83c10dfe15042ba85930eaa18343088a5c924f21d44888aed13fa255c38d872d00e600fc03b92391402249c37f8713061615042ba8593281218343aa88e9254a50144c14927a6420f7c50b487595da27f44ab8913122221d49608bfb12b121d643a8952922719cc347861709f22d24c16487590ea2a9a488caed13fa19cc4ab871b0e5a01d403b930b2382334ca84923907d6244448992c10c622982489c95715da25444a49203126e006452c8938922327f457698a711c619cc4ab872d0e3654248e092390b564dd4985899b13d229a44898019079222644889203124d29a61f58a5892272bb491c8c0f1226480ca0189a094b3255c576824f07821bfc52c860d14bb5024500499b93fa146c57691c12472255c38d930b0e5a01cc01f8077133626ec00c85c30b2629744d68c190a81266eb9d86ff1779255e576878917f61eac37c8c7917f62aac51c85b1007a41c457687890df227f463c8bfb14d24b044ab81cd17fa266a534ca3900e200f401f807500ee324431885190f4e13e4925911a94b71bac90c4a598e5a00fc38c93b311f223cc45292050eaa2fd42ba85410a36149c292931314b127d627c95568df32bb43c48bfb0f562fec50b89f515da1be4268ca730c1a00ec01f84d117e229a42d698a914de296c54894090c262a32537c60d0c2e)))) (q (q (ReplayFast.packedGroup 6 0x1c74a9a49478e36547a49ac0392c4524ae0188489046e49ba461c4af10ce1f3c04f80070022230a492d5ed2b01240602a919c91e30d8c99b48d181c6382a437cad915820f24558484b8f72213418092830c720eaa3c9c4110d524fb20f6c37d06ea042cb9941aba27a3202002c04b00a2281c51180050b92127c27996cd0cb61a74351891d03562a144bc8c8907fe1e4c482884d0f7207b4554884b1202531c1f389d9133254a44aa484ba25229420f6c1ed14011a2e38c8c9083db16c451b922914a106ae511800500a2012c2e4891d093e13cc351868b2d9a01ac034806d00de06ac0f68971150223c44848905254a22dc3dc884b151619ac3b983c314f6183c2f789372e6a072416696bf1299212e4788909254a29f4a85842f1492149cc2341ed800a17240f6922900a2012c00285c9093e281c46881ed8096014451180050b92127c279868b03da48e448488b71096289427c866d0d66183c527484b800a1dbe2e482f5893e591a0f6c051009600142e4849f09e61a8c50241ab94460014028804b0b92127c27986a30cb65b3450387170dc21b9c0d5897503da2a943c383c3291a240460741ed8e3e2a3a0d5ca23000a014402585c9093e13cc32d96cd140e06ac4b881ed15161c6454341ed8dce1b8438b87870786523448089d2835701440258a23000a172448e849f09e6196cb668a0703561b8490c890b0f7607b417a964714490bd627c85b113dd07b63709219120a213438b81ed12fa2404a63938512c22574c0f893483db1b84373871703da1e1c48083c3291a26fa0f6d64714a906ae37080510096288c90c8909116e1c5c00285c9123a127c279869d0d16196cb6681ab270e07b44be895b0cde0b3c35a860f153907b69c386e12432242433587212c8e25ac4c6894707fe4cac11e82f5138e1dbc42541ab80a2012c00285c9093e288c279868b2d9a5b5c9c383c3229610742d4886f137e25040d589a8800b247400285b513e500164fc800503da24942d58a24924b00140f68a23125624942468929138d24ae0258051140e26ec50791c283db27e40028a230096014450381ed12f624ac4ddc06b00d2012c02681b50f563f3c787817b20a125ee2d585ad125628fa4b9cfcf03023c3a495c3df225107b60258051140e07b4492848d137e24a60ae93fb247d24964e1850982ba5fa49fd93c7137507b62d585ad147e270c89483c3113100164ee84950a12014402584f30d4619543458a07099a10bcb66922f0b6a288c0028925125624a449692e1168100162a3800503da25ec4b989b1b05a4b7c5a041ed80de01b431693f712124a940f68a8f16822a8a0f6d3f7120a21348ee8909116e22fc952804b0e6a26c45358a99226a07b24d8c6690c1e475c35a829b1e1907b63098b41306244844eb89b128921e9a002c06f00da18b4028804f009601344bc8c89152a32441ff8611221a3c3488b90871f9a51bc23280d903e207b409e800493bb01440258495140e2346266802100de110a17ac96b116e2094034805100da0bd44a3866f059e234485385f70d6914264fc80510096125427986a32d9a48bc2da8a23142e27742848735143d289e52285ad14a9287e035806900da01bc51385ad14e225bc9348a1f14e9289e4be8a9d15522ab450fc3ff1145285e0258051140e01bc026806b142e48bc3d74a0f80d60144026806f141d285e3bf8a0f8dee1bf4392983e940f192c32884f294034dc454a49fd81fa04e4a6a49ef809601347e18f0502f617624f4c149028e1d624f1c06b00d206d24eec9230b5a24ba4eac1d115ad274690d92e3046e144433f869d092a5f4426680f1085e00248e3921105e116360dc858c939b13c4276866493930a6410a94d8868301541a049c58abe4ea22b7d5a103690d760a795ed06ba04b4099856f2a01270601885fd241d26ee1fb86eb0de64ffc3c749ab861226aa4dac625235526be1308360935b00c4b2449ab8e96502a4d2c46912ad268606a8e14933f0354667499b8fba21c405e80110899264e0c691929267108c499499186e64fd41bb498f819a1aac204933e93171c643908bbe8ab305442ac859293131cc42bc95509307229441e8733070607bc1aa860d2ec925dea048ad292d313e498a9205114e5d82194c3c5047e0c040e687230cea23ec47c88f3254a208441a915f227a099402c8329065e0ec4237822112c7050c6e2495985fe0e0c03a4957806e50d24a9c0552a85047e09f811e929f094406580988b4b214c924889f11fe169431b8776928b1a14143828d037a079249ec031009a4a4a487c561121e00ac22f4919869a574a488c03100aa0cfca8887132469230e01c84af08d64d22441c721308521f633597fa87c70f6c14343d58e8a101c95440738af2435a038d0971d12098c8304031806201cc03885c72f4501de188837c80eb1c8c9f240318062287a01ec67d0d361b5a01dc675110500c6507872d00ee242445b803100e201d401d82f91186256434b803d140e27f433486170d6a0b3c49e83e32ece47644c189bb078612aa03bc9590d2e47dc9fe943f134a24641fa89bb23f255544f4403f8962427a01dc3d5142e00fc43e8073007600f403a8077078609741308af51cc6260c1d283231cf101de33e895900e601c403a8077141e1cb44888983095626ec1ef912913c500fe43e803f0786) (q (ReplayFast.packedGroup 6 0x85484846fd86f602ca2b3c5670df92f0e0a88aec97230c741928ed704ee5b6a5a8cb9117860fd45a84dbdaf160ea43f5885b079936ce9e1802e95370c4454d4db18af24eb26d7c7470ae535561c181f11aa90e1e1c38357027e1d626d6c6172b31369e7be8fd902f63b126d2cda5030a05e40c18eae9b4b26dc0bb81751d69338e14d8ce29b47475404e4d9f82861f126cccd991b3e3a8c2568e969b3f12bc25891069b33440c74e84b32231365e0c987a29b2b3a842579104949f08741109060918711ac461407180e239f45274d938b564f7a6c8c43b005d363e23f85189b1b0f2411f86792fba0eaa6c2c15d240a457c9cd912c925316ac2468928932f054c07b89ac90ab08fc4cb41d58d1e07520ebc6793041075611f83c910a900c6025803080bb135c3f487d1101e075c0ea805d2b5d360e13881bd03c12236238888c949b1bfc5264d81acea53ec2274cbd82a208ac1b18aed0416469c2b18604892f00d465e4001808a537405e80010f6d0ac60dd82b1009e120c8c6826b092e58926bfd5012ac5160e2a580fd0b0535f67618fd502f63de26bdc6ab2e2d147e355851e9af3070c1054d77a35e35d632896469ae703ac0424d679ace399c06e8f469acf037c0728e649acb013402783729ac7229c2eb4d5fa406303a6adc04f045a02120dfc1bf03cd0ece11f83b2917301d445c913c9ab33fac80086b1200d355e12f8e909aab1ce41aa4d53869e4c5a6a8c2bb09ba19926a7c48d0b56168a3b6c6370dca1db42cf4d4b8e420f1cc2848af87ee05744574d47861a078a6a2cbf50d625d826a1d18d06813506355915a9683128c5a04b4b8c1a184ca668b4a8a771c5429d842f001134fe30794049a7b0c641dd4d3b8e3621ac45285ef0eae07241bf833c9a730e0c39987589a6f19b427c86ba9a6b02049c74d33846608e41a040c58a2e0bac0628d31940e1b6a697c6772a624c524a5c94b30552a8ebcf8aa29a5b0c045f646a3840a1a8a693cd271a5629a4053816e9a5761a429f4d2795ea5ecc0424d1f866a078268ec0db0689346633e869b0f4a1b524e4c9c92c21345e07e95d49a2b00cc06e922092271cb43c548db877e53dc38883191541212e0c288da86a30f1c42540bf96c6185c334871b06a22db44898b6f0e5a02e405f92190af22d3c484890716ba2d7c02a92a5114a1494c3649138b8216ec5af89b316c10d465b186ad1a2a2d8448987af06a215e46894d158b6a16ec5af8b6f0af202e21a8c6ad16c634543d886170cd21c6c2e08b5f0e620d445fa895516b623a4470842f0d06125445b887f099a51c427a850f08921acc9ab868d16cd345630b866912262db44d98d129227244c5ad957d16b9244e5b2871b0c2e2d8c1a88b5f122617045b74d138b822d7a688c0e30eb21d544f492649a1f18fc31d981c9a1b124c5a983f116b1058e082818102c5342e61d82cf16b53426600878f0f22227ca0f4ce586120cf2671c21524cd337e0c988c08d471a8cb6f845b019a103c1658251049a2a7401781272845334e117833c9803242ca1291ef19161e4434b878f0e6e22f45b58bdf2406317a5c2cce9170a480c6004ccf844e5e52666c2cf110132fe8a9963a9973024405941fd83fa1894bef45ff8bfe459a65ac2cf2e910d663af8358851f02c41479366896f00cc01c84b6995b12349a544bb8cee12ea2f9c037007219c42f94c9d8d265552647ce711d42152c74d4c1f84620e6a60cd70504d12ff618c8a6a968b2d14b6644bb806600e424685af097512de27c84b68be71c7c2f94bfb830604f41a68a252ba245f25f8cc03078e2e5a5dfc105030605825dec34f2f192e2e118945c9713571c193880f0fd2135a018c03124bd2d260188df8968300c4bd24af580625b92576c0312ced2aae0189150955300c49294aa780624b22550c03127b92a7601897848a6b00c429a4a9b80625eaa54cc0312f2d2a5e0189792952b00c49354a9180625aca546c03122c52a260189560950f00c4a874a8580624daa541c03127b114c6018853094ff00c491a4a7d80624bda53dc03124dd29ce018912494e300c48a44a6f8062476a535c03123e1125e018849694d300c48fd4a618062474a52ec03122fd29660189176805f00c401740858062021201fca59007e42b425790a0807f12cc01f4a599d0e3a0c2568e8094a3098412e8e5c949f3a4c12f906894971c3c59e8008947b1c7c8f54a398eca5fca51bc0310e1a0c6418b824927b928d616496008dfb1c3c382870b0dfa60da518d8b72dc128be0dd9450945749540c3817f1f21289609e811c8f9319d43e448d1809223424e4c353139115be0a9856e868b04141a24729806e1ca250fc7212315285e33a8da2934b01244d249698b5625a2507c769229d11161ff8444910308fc4404a01878a4b624f7c6791a39277607495a693b30fc4aa049d78bce62122fdc7190bf5135e09c84d6929f118cb2f44a18942253a487c47b121d274e109967c807b1e9401e452f81aa5b0222cc52f08b1271e069953893870154bdf49bb80aa4e324ccc05526f1263602a951092fb0154a97433d80aa0cf21a1c05506850cfe02a833e92f71d84b97497980aa4cf24bac3f330291f2638e87c891471cb445149718e3a60e2376c71d0dd925ae02a917092bb01548b6495b8e464b0a4aac71b3065237e39088de929b) (ReplayFast.packedGroup 6 0x78a357d3950e26058a1e9c2bd2a4d0f3e00982230d5e482c18e80e1028e0d841e183e507c20f3c01a81171bfa1fac3f2884910060e540d2874f0c3e1efc4de8a192fde24fa1e7c013044603841b083e107ca0f0c35786b1028e067c9058055063a1ab40b4809b0f3201141e781a502ea05f479283d31e3d0f3e4028807108a0e543a7861f12ae0f3a3ccc09b028e1ab43cc81a502e61ec478d8f6b22f214f4ba285428f331ab44028807108a0e543a9874f0c3e1ec47b783cf1e3637ac4d28f64879f1e643e189bd14320f3c49f47999372285449d83cf8ee608fc60c4361833e05aa1a4d3070729058e02a817122f2150a009c6ad02c6004c1f287b121b9004e1b0816307ca004c905831d0d5a0d243d89052869308840708349068e0d146fe8f228693038409e8221069237f407e834d069e58d40b9817502f63f8c7fb8ec7057a105a1b0c22102c60f94009831d0d5a0d840a18dfd022e0d1c3f288030f62414c35683e50f62015407081a502e63f442b389c50a7d0d860b183e506931ab43d88f74866703cc28c422781c20d120c7cf8f1f7e23448bc8fc482c705ac009c31d0d5a004c0b18f4f031e05947468ff121b2037407f808b022a1fa43e8964b2c56129c25890c921a603dc6c7418f9e9e013c9ca833b217e1c1c3898309234a089c8b3801b08ae18147d78e8d04c203746d1808708b62a420b1c31d031e058c1a38309272a059409e82211bfa0e347358f231ee2210442180dd020a022c3f787cd013e289425881811ed2139c7544163831e482c0098bfb07ca059418e83cf02c65a3c3f588490fd21f441f583e1078604f41108dfd072a0d241998b1d2dea19ac38c935b06c21e62199c31d0442063c905801317f60f940b283cf02c6013c02a86ad05ae188423087d90f621e6412f9073044e459c1998af522de106a3ecc04f0e260d040dd9527094229a23ccc16507ca1ab43d88ea482c704f41108e6b1e46058c7b843d38f361eb20b1c08b01ba00cc022804f07a60b3c12f8f39044e549c15e8ea90302271c3ed87d90f861f343fe8461013e058c57a85af15b10f4e04595470526064c20b43cf8d5a1e64b4787eb10921fa43e887e30ff604f41108dfd069a3a541e7825f20d60f4c8b34bfb8026013c9ca833b0e26089c22b816e87a737f41ca97fd07a5115e02a8d2b08ad1e667ad8f23020a2fea0c7c013031e0c241a093950376089c68d43cf9d2a0d847fb418f8026482c0c783cf07ca1ab43d88e1b1c3a3f421e7c05524160f3c0a1831d022e1fa441680350442013c9ca833b00361c4c11395271f660a4c15e8ebd0086035c9108461292639bc22bc88f27410f3e6b58d6d1e3205340c58e0e831f0884009818f02860c7408b87eb10b621243f187fb0d5a37f41ca83cf07ca05941e987b1249e459c1a08707061a1e8c354820e87a7074441b87a91d4a401c880808b01fe0ff40b043cf863a1ab419d801b22ce3ecc1e7924f0f6223b48c643cf8d5a07441e7876b0f523f420c7cf191eb607e4754829f00360f840b28e6b1e46212c12f918d1e71006e0a6804f131a0cec0968131044e459ca9381b32a7e115c04240138036004c0c78e031c02046402a830913560de43828d2b29a64e820c7c01b002641ec7a7968f0fc649dc18e8799218a063c86e920b1955063e0c78ff12c1a3bca009c01b002603f41668dc724160c74a7a834d069e42041e9879b21150f4e1a381930835004e6fd8f3f00360b346e3831d07a6004c7ad4dfb80360464356830906f24e543a283e50f523dd2009c34f027a0c741c6884110261fbc90580130f363dd2009c34f027a106c20c817305260474009992887a70d3c09e83d307191e661a9978d03063fc21e9c84110260a64c94801317f63c8a00dd20b00363d3c78c83d300363c646b68d6b0d5a381c70687af1ee90f4e0a68f3f1ada35ac16681f91d520a6c1e98f5b031604cc0968e2508350f4e1f5834b05822d4a00dcdfb24160b3418e801b1f5e41ec708829907d607e477982c101ae2d641f78ff101fe579ca5b811483f3053407481f8803737ec1a3920b063a1ab40a181170fc61fac93b885b1c2a006c70f8f9d1f72389c20b8fd1059a0c743cc87b10ed65dec47683e522523ecc32983d3058a0984a5c8e6e9c4f05cc0c78f812d8a3af270fce1d029a1d948408e1f1c4e05cc0c48efd2d8a3fda00dc765068e64641a58f9d029a006c713c133025a38963a1830f2815006e0b981891dba006c7f14e15868e482c3568e250696385470dce1b083538963d7908a9bf70b346e3920b063a37ec6fe8e109c3b05340c585c10265386e0c587af1fa138563d791009c2301547008e03218a3ebc0a6818b1c0e383e20d8133025a1d0ca804e07831601544d5836f1afd37ee1668dc7063a0fac6fe8faf20f60a647038dfb1c1b1d1418483749bf7053470086ad16a60b040c48dfb21b9382e3e787e70229381e35687af21b937f60a194f3022d37ee02a812d02660c3c2958a390f5d371679786211f1d002e0a080931b8a1fa40058869086537e62c985471bdb2374a20968e9bd711ecb364de982a2164a6f2c0392691377625695fc9bb71d943b385c89bab11ac6ea4dd98116375621187d49b975bf4a7d894e9b93332c72b4dc79b8e3724111821520f537266e390750432423a6e3c217044a088483b4dc3a0fa))) (q (ReplayFast.packedGroup 6 0x17430c8f75059a356407f81150fda22541b380ef02ca001c0a993a10a7a1c4c1a182310b6e062488d9121223e44447e885cb028a11c46d54189800e0d9c0b293a10e261864292852b063a01747ba82cd1ab203fc08a87e31026054c02681312ac602841a38189260a15c4a438f11042a0a6c0db81f28d5f5dec47680b3004a078a30cc6190d5a1d3c0b7461986ce0154356816501de1ec4bbd88ed01660094a4387130a8634ac40345b780a211dc0424497a7421c4c295899286cf01745fd82cd1ab245d4070800700aa0c741b386b11ed603fc2c887e51006125c7e381753149125e0708e431c82630c0b9835c86cf3dd48ba82cd1ab20c742c887e5100639640708055318605cc0ba8e5b06ba3f42198c231068502860a780a082c7013c37e40a186c604c202ec007059a015418e86ad02c60f9419a833100ba054c07b816514960d9c24287b114ba146425380a10aae5992050cda11ba64a8c6948de3011602821b3c16300ba059407b800702a60cd41f083e5063a1ab49d08b470a7a14a4295852508fe211452e91b322d2363c25383670b8e1eb424b87290fd21f443cc82230d5e1864b258fe0892f088c2db8f1b1ede3cec7368045027e638a1b3c0f702a611fc52e831d06ce139c24b80d701ba397a3ccc0dd05ae323c5924729822e135c0a28fca8d5f39c44fb8e9a892f1abc24b84a708811abe08b84d7028a3f2224bc7e30fd249dc3e884970c32086c4e4461984be028a24bced91f2a3f7cb06905486cf3c647b68e6b1e723cfc7b1813f01ba097c233872880bb001c0b1833507ca0b3418e86ad0f621abc7988dfb1ada0d9c1118f91201a39d4c5f80450272037402e8619092d1abe27386af063a050408b87e9006a35b407086ad02c60f943d887990446015c910861f0c32320a3ccc141022e1f9440180e10f311abe6fd8d6d01c21ab4003816307ca34540ab84850f620cc419a83d700aa2c5c076803114ba0e5c2c98a4b0a4a28e49398f5d1e363d0409d86ae962f038478d8f3b1d5639b40bd808904be2c5a6fdc6ad000e34540ab848500aa379e8bc8bf89b47038478c8f391ebe3d8c09d821b126935b63568d150ab205a26b5c1772c751566242805522f215642a14d67829211d49454d158d5a32ac0b443679ce603741b34caba2f214f2090c0fd0241306678b8f590d5e3cf21b3d00b1f1e39cc10d825f06ce18825e5c1412f12045a4fbc4690c41272674f8e991cde119c3104845927a0e5c098484196560b3c5b24799834a3f440bd8f108dfb2a4401781bb06851abe0be89c8817b63b405e45b788ea11a47b04571ae42029c5344163800e1ab40b1810902dd13067ba8df91fa1042607b80550212121428c91790162150c3898343290e08c400f888e879f58b4b444163800e1ab40b880f3079e12140ab81630a321c4c0588343290e08c400f8084879f05c4084d3a10a7a14a45e540138bce1c440f18340800f001c00986b10d5a042486a874f0212001c00986b121761ab486a83cf10823a2c1308055272a1c4c695893f0b6e43421e7c0130d62001c0848bfb21a90e560248de68213001c18e86ad021203dc1ca8f5121b61f640b28e8f1fe6037407f808b022a1fa43e8809f2c56129c6c790ca872b042407b86ad127e5804bbd87b086932ca41678b628213001c18e86ad072a40947a890db0692435c2428f51063a40940a081170fca200c07086af034a05cc0b483e100aa45e426081090a86591c29285c8869317341a443958d5a24ec35743498282045c8cc857082131d9402a8a4b22f2150c38986fd0681006e35882cd1d3a43a44d78d58800f0d2460c83cf0f32050c18e81170fd621243f487d10026088c35886ad1bfa0e541a3861f003604243d891191d3a037468a800713ee28642d8809e82130c7435688ed07ca44a49ca833b0c9621143838606803705540a1831d022e1fac424805502ca03bc9ca81b50e2605cc2a18d2b1bf2201c3d88fc70036042484295cd21f10d2660c879902860c7408b87eb1092004c11186b10d5a24fc1a44c19879e1e640a1831d022e1fac42480130446306442294092cc9306635687d907c21e640a1831d022e1fac424801304464e845a3871306824634b0e8845b1120e521e7c3cf002621148b98bfb8d5a255e3a7816a927f4e8438987b107ca4e52422c79902860c7408b87e310da0f3c00986ad02d21abc1f083e500aa292c8bc853d0a86121438587130e0a14a429283410dfa46343d690132d0a40fcb0390448f33004c35882cd0d5a1e6442280dd05ae24fc3ec8f6b1082359a49fc31d07ca0f840b296f5165239a42d685b1164e48a4590484580261ac4356884507ca24fc3d88f6a927f1e64422816507c2004c11186ad01ee24fc7368f250066022c4ab87130a4a0d04b32853d1ede363c0a58475094e027c8c687cd108e3d024abc03301ee01549d0854302aa363c0da84a702e6027cb1f87cf1d56138c0c48f651e3604f4a68493f908a24ee1f28cc0908b1e6400986b100aa1ab49ca8713274234ac3ec8f671ea63dac4208e6704c216de35687b10f5e534cbbd88ed0b6e2c8459485ab19b521069ca871300aa34ac2a180ef0f62201ebbd880591da5b723ecd3950e2601542a1917902dd1e6635683cf00263cc43588f2d0d5e1d3e1f287b08dfb03cc28c80a90d4e1bf40de8a6900da) (q (ReplayFast.packedGroup 6 0xc3635680a102d626941868559000e1ab43a7862a861b001c00589a517f60c3403f8083014201543568de6861b0c7418649a5801601ec036808300aa0cc40c4c71303125b742a149a19fb63b4c0c08f908017002c0b44993a02e406c7c284730c411c2e7778eb912323be235dcf690b9e3dc2264cf0702f63f1a20cc14702763c52005c0a1000e0c74356937b12ae002ca5c84a70832055c018899308c242c480e8f4b216e050408b85cf0d75106602e800b2972129c1af80e70d5a001c050895726f601541a081e3037a10646ac84c913262bb4240901d1e9642ac85281412bf913260a890b1203a3d2c85b8fa901c605d42e791b48833292c8bc84c90a861c2cb01400b8d5a001c02e80a112ae4dec18e800b02ae05ac19a862b01e62bb480e8f4b21723bac83090ab0282035420c400b8d5a001c4ab937b0c56028402e800700aa1ab48bc80f3090a150c28c8713094e0d048c6901d1e9642e48528feb1dd6371c23780d50015264e02580e7010925ee06a8f0692a743fc2e790f8900f519c7658ee48dfb173c77346199e923d1c2e78f2886bf012c30c40a595820fc456d40a1a7421c4c02e8007063a1ab405081d307ca0cc43d8901d21663d2c85b90b90282173408b8c790fd24bfc30b880f066a08ac0529060866308bc11a834083a70cc49ca40a1a7421494295805d000e0c745fd86fd02d6201c80e90b31e9642dc85c81410b9a045c63c87e925fe185c4078335074641841a381d320f202841af8fa9213605f4bc648078d5a643c17d46fd97f605a402e8007063a1ab43148cab1fd640748598f4b217242c4315859108ea1744a5c87e71b511aee3f394ee803711fc00d46b99d623af44d28eb68833045c4d287e884bf36946be41f395ae185c56841d58e7e25ea052c1d320f1017635680a507c207cca62805c814b029429286ad04be596c0ea43cf8d7618cc35c40a58d5a029412fc6ad04be1c4c69983412bf2501c29e425f8d5a097c17983cf00fe015469593a10b261ab402e83e50a8657e41a083092416001c2e08418861b407485b830d0ac3173c85844198d5a1ec420c909b082f3434b6a43cf8d5a01546958630861b3bac80e8f4b1f5203540bd8bca84bf1ab41868489079e1c4c12f43cf8d5a0c3424497150d5a01542a195f9067615841e7816509410f3e35680550a8657e41a0833b0ac20c3424483cf045a08dc35584168c57407485b90b10b9e1526775901d1e9626847f544178e0e1c341f280551496025c3158688879f501c1864367821e1f7c2d68c32821f30d42d78c64803703cc1e74007800e006c08785252cb60d9a0eac53d09065c52087c00700361ab4052d4c52741006e00d8713000e1ab4699940706cd006e02a801b014a150c1b383e10786001c244920b021e152435695f906820c2420b94d30b821ab497e866b31ae075434787190e5a34349ae441780aa006c05285430d5a001c0b284a10ac1029600d86ad021e15241f080a50786001c9058055063a150cafc83410e0e0c2437e85c7082d1e666858b208e530b3c5b546fd8d5a4bf4c6b84191a1a07548638f5d0e320884b778dfc8c5718ac0b441d5adaa325c5988c1303aa2f7a052c0a502d11586afc8561068118ae0c4806d0b6e18aa052c6ad00aa150c00d8a4b07c2001c1b38489021e1524afc83410e1a158437e80a50d121aac65c45618c4e1a942b046fd831201b43184619831252e220bc417300118264b382cf128116de352979e80371ab4003801b0675160e7d88ff303023bd22b1d001209605d47e345618e0e120cbcf8a91084e4d5430544979e5a3c840bc8f56812f094404b82c486cf001c356830da74214f4389848304bf34cc318410f8d5a1d3c003810f0d5a097a16dc0d71d9d097ea6281f3a74214f438995f9068506261878713015229fa087c6ad0e9e001c356805da72a0cec389801b80aa57e42a14007859a0c74003805d0c32356408781890d623dac74e80ff01ba04543f487d1003656ec19a96a683130c747528f7501ba03fc08a87e90fa256ec4d7825f20e60cd4878410f80ba0b3430c8d59000e0d9c0a9831d02ca03bc0c486b104463dac874803501fe04543f4880f03e63f1c09c810f05b608c4576910b072a035c16b8dbd1e0e277487c42dba1d23dac02a83430ac641ba087c1890d62186402e8f6b03e63f1c022803506ce059411180ef059a35640038153063a4e8429e91150e2611d4087834301ae0b4c16b82311e0e16dc0258a93221629a42c181dd27262c4430b8b4a83e70c740c486b10c3201747b582cd1ab203fc08a87e9101e0d9c0b290e901de001c02681f3061a08c45c58bc308ae4f8487c910b0e0a5b641d493050c120b6a186d0e91ed60d0c4a9830d20dd07ce72180551496054c24b418986ce03bc0b2805d059a18646ac800702a60c747ba80ff022a1fa44078869031207cc88d80e522423f4437e823115da444423289330c42442410a84810ac11bf68788f7500aa0d0c83985638e260974ae38d2b0ac3297498241f383120c7402e86191eea0b346ac80ff022a1fa4434880f06ce03bc0b2800702a601340f991210ac2158c118888f1786120488889332211158e8788f750686254c839830d861a0974ae38cbd26091586230846508d624f452e9111221208c41cb85612366254c2b141f380ba186488d4189863a) (ReplayFast.packedGroup 6 0x2429c85370e2a001c0df86190ab65b0c2c48547083202bc9bd86610636084407d97cf0dfa1aec6fc81110d121f8c3f487c524ee1ae427f852f1efd1bf64338ab88c3315d42c9806b153a2b5c5658ad1157e1cfc4aa40c1900e106430c81110fc649dc3f780c10dfa1c2a403c0e1100d219e07180d51d4e2e4477746bb83e61aea357c0e12c6d010e3b2842f001214e429b87950e2a20143cb974f038a1e6c21d84cb098602a426380af0162120400386ad0f625b5c1ef8257008607760ab897a80871d9421780090a7214dc3ca8715037e1e5c3cd84810d5a010c12f82b705721704277860b2d86408c0ee425f936e369476081871eed010e3b2842f001214e429b87950e2a07140df84810aea1ab454f807f00d604dc2c496210c6200bc07d85c700850776357825f01ca0772021c845204610bc3568867008613bc15c86af0a02097a422c8451e59010e16d80430f8a2b5c27f861f209125ee1ce83a514ba1d141be806d15390ade15b82f285b70b6c403486798f22bcc3988c7912aa2bea12fc86704bd0b6607082d8900b20142e082c8900b1ab424088048833050420c4805900a1ec24abc42f00120a1413996250cc9219e43390411f163cb44fb904890cf1ac44ab42db81ca0b6a008c86712f600424c9c08902f6465cc798803059e5302008c0390f861f3c259962b00224d22087c10f18f525ee3e794ec92c7258c85184632151258e23784692139255e6e28465208524fe2f38714832b0654be3891b244524ee12e8b2a811f038c239808f0c421f940498f78908b3ca43588f2e8fb313d46e286b113251f562e790b48f5310441b945eb94d6199221cc0370bd611bc21c431b8162130c26582f30d520c6a3a7d03b0c423e2a18dc7650e2a5f6c33282a9038a0c6a357d1b322f241047c58f2d20424124804901108d25a3c3108325069e52fc3f546898092011c7cd4043808a010a330c04f045202122b8cf291e3a05d47894559a02e3fa40ba8fa488af115c7f381871ef114367758feb03023ea222bc18503023e8a214d01d02ea3ea21afca2b1dfe40dc0bd8fba8663093412281e28087010c757430f81be034c783428fa96e14ba12fcf29201e406c10c899283bb140407195df2035076e071897a838f11ac3ea41958f36097a0c4ce9d032a3c1a04ed5d7013a02247804115809635ca084d62d0165023e01a84730c42211c7cb405d809e0212005cda51b4e05fc0be8eac800f002c1f086ad038e001c047816e800f002c003830f07c205ba003c00b07c205bc003805d06620a3c7a58189038e055400583e100aa0c740778d59036a042407f81dd022a349c3f1804b24ee076a147c189038e002c1f080f506be05ba084c3e1051e04221afc3e1016209dc08441898662071c0aa800b07c20964003831d010601ec0ef8429036a0cec8308f4b02e629744d28feb20f207e4a29926103110cc600588ed19810c3e05380b107c24e8429e85290a56058c220806f0ae1071e00583e102d5042602a834306761c4c0ab80a18a8634acb5d808480170284273800a811f0594084400b8016028402e8007011e071c18780e9216242dc85985cb18f2143497f430f838e002c05080e90d5a143449f41c78016595c050408f8016028407486ad05e60bec21483e50196023a050c0a100161ab40e393c906620c3c54a847f090a14f2187c007061e156429e847f01ee001c18e86ad0a32129c22b8eeb1e965a04a16835e8ab314f423f80f7000e1ab428c8e8908af5dec49f87ad0b8e45a2187c0f70d5a05542428519036a129cbbd8173061e58fc3d88eea866302840b7800b0142071c35693c906610d7eb478117028a3e9a198c3e5000e0cc402e8007063a1ab43a7835e86631ab4187c7b11d11071e050816f00161ab405081c7061e01fc03d8083000e06d428c8173094e1d3c775963f1d110c3e03d806d01060bcc1988713061e14642508a7e838f02840e3816e885308bc11a833a838f02840e3842886bf35647a580ff022a1fa43e8835e88534e8438983310422017400386ad0e9e35647a58e8900ae42cc85880ff27010d7e77590b1061b5a0c85b41c781420174003831d1276071c6ac8f4b21623bac74490b701fe382cb4141c780fe01ec00581b502e6028402e82350452063403f80830b26151c02b82110982071c78d8f251d563dac7368f511e8204140698473006604f46a941c7842201fc0418df91f8e39c47d88f8301be11cc4b140a18016059435680a1021304243ec40a1801603bc0b280a1038e5dec35780b3068600743898456838f1ab400580a1279203bc0b2805d000e0c743d88d591e9603fc08a87e324ee076c9d08713272a071c8b441db82aa06d40e3c173031342c4b7e8eea8143002c077816500aa020c036818903a5023e036805514960bcc198870d0e260c3c53f8a910a8610a434482b6801705a4005807f00f601b40418055061a023c1af80a1038e5a242a1852b0a4a29a442281db0681071e005830d06be0cc4a5c84a700ba001c18e86ad12ae35647a580ff022a1f9c80e90b7217242c42e7847329dd0286005830d06be52e4047816b00f601b40508055149615640ed83410456071c32986610cb6198c126912709ce05cc19883e500aa292c00386ad099a52f43d48f4b134b01fc0418df91f511ea63ca87a88ab329a42a1810d1b21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e2397cb2907962e7a05ec0bd0e5e05aa55dd63f1d4528fe5598a3f0b5629da559ca2d151616bc5334a359e0e40040c08fc6934b14744ba497392e640124d0caf91ab205d42b184290d623f424abcae50c262b8a468cb0513411e764d290351f1e060c7ed462b9d123a943588e9c8ae3173c52344a980de01ac2c944399ab22be42f58131960e3d2a05ec58b0d5a26dc05e8131135e05a42b8937a882b13b4c3c413186ce1aa446840bd8b1626dc09887250efe192c3428367059202f43828a6d1a565b740b440bd82621c944db877f0c960d9c34286ad146a02f423d8391aee6281a05ec9b7026235dc3568a350e4a1dfc342864b06ce1e8c20c841505920fac2c9813702a22b7457c87250efe1a14003816907be0e44a5c808703ba201c21c85cf017a3c1a21ccc7915f62acc55d8dad1585105656e8415033610e43154367a9a60b242408a6d1b2e5902098c6ad146a2bfc37b87051a56534c536879f0e8a1d043ce89b70eca0b24a71813115f212a40b489572972467cb238366960f3dd43588f6a95ff16ec2e382c9136e6004b2081690f420b643b28ae715fe07740a893a91bd60db4b2c860b15f22c1615b930295ff065457f4367936e1ab492794e31ab22b7457c8367100e17ac7b544a99ab212a44d281790d6243e256ed119216e1ac48904985a2322bc44c28adc83bb26840ee8ec902f63e0a581d63f1dd5203640690b895cf52e4ae08285048a273256fca2b223107760bb81751d7d06560ee819515ce16b456f4aff95fa446221cc6ad069210e4c5e442988523faa57ecac709f22b3a1b3c3670a5d2be68ba901c95ef16b46974af39f1a061c76849a5934a3fdc0ba8fb895c30d2497e85ad3179134e24a868309a504c60a881310b26042c69549f7806a4a2224dc13d13ed026624d8098953f193432e84cc94ff29fc19f4a91aaee34f46d94a7f9a8e0cea060c7110e1e0302530ca91067d292e3a783270646415a515cc2f188e16c462849f7869e338a4e4c2ad05f110fe240843e936f010c2c5427d84fa4b3a4d7c08329c1045611b8114934b05e40be8f8092f71254b934971828e468a13fc2291af109be137827f0cc9258e32893ae927f192cc0541f78e3a23540fb48d1a856533c2c94805900a2cc2433c6690e36552caa84845817e2d92420c3f72539201658d81d116391ca63948b308fb30f2c59047d594d613ca3a7d059211a0c947a240438b82010c397c1550b8e4e8a385c5ab18dd1bf65db8bad0b5a2eba35dc40728711ae65aa84f916ad1abe5e784f917ad1a265c383cb16350a0e141967e8a6f1944bce408f8a6e023c22046198cd619a4642442d805e29a4216404380861e543b286ad0f621c9416c85c72c4d17aec619199012515c60b4827b02d515663359557099514e667f975119f914be61f84f918f5132e39096e089870794a59893e895312a40bc81751f4512a67f3817d1ef1106624486312d8601fc20c4043808605a215bc2b72b96320a24bc629092d00462598010892f0b2491e8592887316ac3cc427184e22c143098b02883311ec95b42d98df6292a12fc34d0689077657081dd15ed002e005825e84e3185c58341dd8b5e2bfa0cac5ab0b622be20c7c08d017903060868a60811f17949654043800e010cacf8157153d010e04784e70d5a1ec44768043011e0b64a5c408f8182023c3cd800b2f8e1ab43d888ed0e4a1e5c0218765000e1df42a18a4b01221494b148cb904e2129c24a84cd0cca121426f859300fe01ac6c18a691e6a09340e096b7031e065456b88410c2e07720cacdc70832258c0ca418f81c203540f98ee8811f1ab43d888ed0086023ca5c868309ce48b2047c7970f36010c3b2825f011e030635687b111da1d94894864d2dee1e5c2e080c0811f1ab43d888ed0e4a001c3be8543149602442929629197209c4253818f092a164c266866500fe01ac09b84df1b0629a412681c12d6e023a15bc6172b3507766d198c310061f94b4780931f01023e6e3808f056e40e424b81dd1b8a3cac21c8f26892f0b5c1698b10831f122424282db031d0c6e5688ab115722b64b838ab485b31a0c9164271a6f618a425441d9850609c40ec85ea856f40547c2900f1a0e3ca20c7c18f1089070e0e1802e83bb1f1431080ff1eed063e81d90230fb21d3a060c2c919721df40b5408f808a1a22021c79b100a10ec05480af0902001c0ee8805016202a421780090eca1e5cba785390a6e1e5438a81c50d5a1ec4b6b83df04ae0a4c1e182fd0f36010c21d84cb0986131c24085750832030402582b705722a7401780fb063613bcb6193571b8e0b640d1808f031e125c2e78c18831f068c356803502221fa42978559072a063c0ba8ffe8ab33ef40ba8ffa8a5f173c35888d12219023e2ac8571011e1f5216cc419000e31e4aef852f05b22e7c5eb8c730706256a297c52f0ab215c485484652c310c6e21785c7063514be07080e3215d0c6e35684ef26ae2b5c5698ad10e5e2552060c805016202a421780090eca1e5cba785390a6e1e5438a81c50d5a1ec4b6b83df04ae0f0c3cd80432f8e002c20c8293000e02c43b2842f001214e429b871505fa10ec05484c709021ab430c855b2d864d5c18d82c1100e013c01780fb0a5e030435786ba8a5f31e457e8abb15f62accaf5897086371ab4240842f0162131c054843b0eca) (ReplayFast.packedGroup 6 0x3442e1860b0d5a06542e087ad0ab608b42c38589000e09f402580eb09e213b43de829f01960b8c1f487690556012c47294c906320b94216427d845a16242c3855b032a03442e1835f000e09f4b66866310c60b8c1f494c917fa0f0213ec60b0d5a0bcc13d8168845b034411685c3032a1ab42e087ad0aba13c4276855b01d61ef414f82af0abe0ab41ed827d0e1a388c1be8df6855b034435684e8853f1ab4a1594cf05e6045424b827c845b16d42ad855f0b821ab43d680d10b86182c1af85470b1a5b3420c843e832b03442e1860b06be0b3435683c30aea151c2af855d0ab617042da87ad102a0acc156841916961ab40ee86b1032a255c1168ac309f20a7a21fc43f19963c3c4c28fcf20a2441c88780d902f611ac4cd94fd0fea564240cd5df09f2183a40ac2f307b61072305c1551181163606886ad2856533c2ca44e98c524e2491e8594855b0ad4156860a898319ac44b435f8d5a034424294df092a0d7c26085c10b1a1ebc94b42a985520ad433244c18c526134a15435f8b86545435680d1090a13a42e087ad0abe03e427a83c30b6a139c1af881515d2162433091ed098120561668575053e2b623dec74723da55ec40c44c196961302358cfd120a632fc80344e98abe1ab4068848529be129c66084e900fe18a40aa942b2b5209eca7f8d8b1b7634a46b88d4c89d31ab4068848501f227248f6855f0b8654545a584e911a21302274c2b3254213a4b0296aa8c5719ac8e68b4c8b1b1c942ca4497856e396a14fc66b0eee23ec47e88b70f761adc2e9868f16010a669768299053e3b7a22bd1032bfe442a223d3770eed10e62328d80853b0a74199c3330306061475f43339d92061c7c1429d9dfe3eec0c08ff884e3115c578422d96122c3a073c8dd13361fd2068c6ad178603442f180e70c4e33ca098d8eb102a3952073c0d1001210bc5e185c30d5a121407381650a065ad2073d8eb0012178c3568df31caa36e4c138223001a0a741388539034216c449a855b1c7103462af85c301ce4e9400396412b4201ec2c381552c8a05940688bc30d5a125a073c3331786170c098822d091210e42c480072cc205a422381dd01ce52e46ad8ae704b20a046b78da11c12378c2c68dd2888f111c7e78df91ee5111e2da8194887304c419980d11786170c56f8afd02d207742da8dc915cd08b6098833301a22f0c358862b178626da098c33301a21ab41168bc308721c94292858707ca0f7c3b185470d6204c42a1968f0fc61fbc2ae8121068e023a21cc44717f6268421c4447888e3664617433381a22f0c2e186ad06664e940b2964502aa59042c3800700f6568424bd40715ba2f2c24b8a3486671ab411680d117861ac4199862b8b0e16244d08df902610cce2e18bc306662b744d091cb15d10cce57c8add2afa268457585cf03e6446a068cbc30b861ab424295150c560cccb0080d101da08b4a0482b71fa2414c85c8ea513263c42315c6ad045a2f0c2e1862b0b121214a048ce3098309c4260462b8f7a2f0c2e185470b6a50246718ae920a23dcc85b8cbd01c218aa3dec4851786170c356854707ce0f94abe9335045a4e942ca940900fe07a43de8ce389ce23423dec2710f7a414c7ba900701c217aa65fd4811e2108b63139407045a47b265ecf7311ba3f3a65aca9d06ed32ae273800a946f1c4451b48c381be230a518c68f146107b638981ec9793037c5e449c984522722457c5ad115d323e07a9548818b1a7c0624b7f8cde32d24e0c09516fd048609c81208d771d1435d449d8462347a22cc49d08b10e3e6b289c0816f02dc1c745358ece14d25c5cf0f20a205dc8024af19dc63acc0c18ec295d32bac57485ad15e12df62ad8a068f7b41845c587bd2121112e225844507e6305a5bdcd6f11b2362a5bccb7b16fa16b45bc4c19aafa2fee1f394b8979704c424b8df91f8d2f0e35685c10f5d289e5138a48976f3a8c7b98f0f1f9e32fc46e4b91a1363ea41a6909097173ea446c8f4a90031ab402187ae8a6f1a1c29b84d48c571fbc40098c2834f173c0d3443985b610e224bc1311ab218ac24b94a709622bbe06f8aee95772aec7874b838d56606cb664b81aa4217ba5bfc2b9230d0b96217800902d25d3ca5c42e385ca0b8c0424b57845e2d5a307cc370c1e30e21c9c0350725070e028961d08b6070a5bac6690cde2caa5abca7f03d1264e09d899296ab2d842d78b6c969712248e24b1781b203947754b079aa2449a582c66b239a5b8257fc141028e3d424c2c4c91309292e9d8902c8e9f292c3a74afb8be258942794ae581aa036c7304ae18b6216ac5c04a6d97062dfc2d78b748e171c2c61f44c98992412a4dbca2b15b902f605e858a90df3144403c5ad1889125e09c81431f61106624a96cc86cf1ab4570431b95ca42e205ec0bd06ce02bc05880070b8e1a9c4db957d0eca1ab4b20831b090a45e40b58a6d15f6600218dc9b7017a55f42e3800706ce02bcb2088070d5a02c424b841913420c6c1f4886e900f4ea4a0a8806863702f42e38367016226dcabe800728660c6a525ca4b1e860c847994afb87d20b641da94da90df21bc56790e9205a173c87743678d4e26dc1b38168900f201c0b5428d8d0e0a32358cfd11f521ac47e34ae5a0f217dc855480782d202c41f442db900e0b6a571c353069e431a1a5cfbb1f3e0d2c7d84ac3b096)) (q (ReplayFast.packedGroup 6 0x2a82571d08315c63eea707d0ef21da172c8744daf80c202f2586c45d1b5d0aee15d89cc958b32445ee8b0d00322b12705c72d2a761d62704cdd32da9381e1a9907c9c07360c5cb4dfb87f62d726f9cc9717520e0c5f04dcb9b9642c23c0c67d0f01372e8558eeb214a372c7f5420f841e081a4dac6532579083e4da820e89373f3c84490db216e126c7874de78c02385a6f1c5250a85371663c8dc5173d374e396873917bd37466de8b8c8ae714942b94991806a1f0a142c74b132109ce13982850cc91ca63948c909b932d4ca4b8b6a8c5f18bc30098d892c74e0c4b14dc78456469a446c5d1111937161c18bd69b7b304c1c18bcc9b0730f41c18bce92c70924342893f12c619926b2c1cd0cea09a26b1c06d00d60e946b243dd87ba360a69ccbe71ac526ce2bc8d388deb2fd44d988e30c6e61ca0f5c12703d50d7e1fa835f0de936e64c18c5a9b671c7469c4dab8eba1a5c11e91e29b531cb438c89509b4f62f46354b818cd22e026d2cc3b305a30f26d1c51d1885365e5cc8c4f1b230e0c5e84d8f859e2d726c6c37d06ee567c52e4d83b09a55dc53546958bc21a541ac445f805a117a6c0cb9d17aa0e0c6364d7d8e32610a6bbc677164135ce4228b689ae30b3c5af4845908a2daa433c61710cd0a7e2f0829e8f1b09041fa878c840309341004d6d86120d02351c7190ea916de3a485b70d45356e1f88bd49ab31cb4a1f41f7860207da4c1c2ff1305221644286b29aaf227c47e942095536454204987510c62aa258cc7211631354e29493909a7b645441484092422532469e4d51ae860df26a3c617280934f625284a310c600ba322c3010e3a1d84322453b8e0614ea699d2db24b61dca697c24f30b534b634f82e72e6d0d261a48c7685cb46f44c7804f05c934a672b8e5529fd126e06b849a9a4f302c63e83f516c51e0639287809a436274c384cb59aca32d268fc0d32cd134560bb963e9a17085c110907895cb2b940698ed29a0f088406b8d9e951301545fb98368c5f11f43178d5a8b532a242d44cff9a6a544a462c8c523f9331e15b8c81198e3242670d82f19c114ee37d87110e1e14ea67ec23103c126566308c07078e2e6a1dbc24513290436a7b83b704aa04340174cfb81ee45a204cc25101311e1633e878499e71444a574cf18906356a675c309067d338e27896ac99831df436487ac96fb2df487d4cbf85521072573cae70f590dee00e801f0162095c1bd4cbd8ca6196c36c4ca781fe5a44bc5418f82ee063a137c0f104de32e2512c34d144925e655c8ad9078e2b02389c907114a2424952861712f21c4cc364af38c2e25e2305c60b15e65f2a616cf7329463f3a5abc7192e19000e13b8b568003537400087b70fb6000ca3145338a6633224a2d28512892ed65da90651aae424a386c03924450d1607183448e031c04386837698331f9c0884939927262b25fec17d1f812dce1028372858b0b145b985cb0b9a40ba5fbc0552a592f2e2bc895497870c4c1bc4bb5976a3a14131905c976b098412e8e7a96fb3c240bf904c96ef1a7c29a40c98cf20322162cb7321ea173c818420184020b125b9d0fb21ee17448194b4b8e32503259ec65305892c3e39695070ead2c2638d8756960b2ed43088bb296031bec38787110e121c0c29d8c4695fb23446654af99caa39342e68db895e3177c3b083012e9a44f2575c72510ad2b863b08d2c95872b8462149c993922b0a574cb9d262a2e5a573c7af0f092b862bc8c4e95bf314459183c918092af655e98ba95bb21343dc8d8c958743ac81585d121cd27264e485cd0b9e439255ed213209e172c8254ab78ece485a0c7c0d5031d28d65ce83cb164d275698a889f1801272681485cb204d1afe63d8c0b078e2e7a358c6bf0d6126de34091f48db7194432c86da885b1a74288842d25c5266e5eb81d11815264e6488bdd07062e924c2cabf13aa2b024abd6d518122f5400c8c6c926b33ec616801917ed12ce00484b3095a3482472ccc90b56329a468c009085e02c4281489787ee1f0240cc40f06e5205648492a510032cf489e47c1aa524504a1247bd8f6247a2385c3110e160dda3cec4e703b91db60ab92308e17055c1ce95a12b3e297403b46b18d8e1992315c70b0b5a16c4619460f95c22dcc2d68b76897b19e425e44898912121436c44bd847e12f2305c60b02fa05ec77d460b9f6e05fc75d42a599de0a94678458d801211bc2318e3689d30fcc46f44cd8e5a1c74a0183832add125e60881d117b9115e3129408887f1d2cb73442dad5a13ca1afd2492d410ca620482f285cb0ba4175808485c754a459342ad87ee3052155c7770eda1dd214fc75d0e6a4d0491c427d8cfe5f9a13cc42f104d065691c8c6881a330441fa8b68819319c4595408f91f60ca4a454061811e193406886ad00c24e0c274880123910186047865d0c9a0184004842f099a17042f186ad0f5a390440c982680c317041e180d1011e633c99d86ad090a537c2da806109ea002421785e30df60b342e0929701921a3c72c8dd12bbe14e4582862b0e3216b4675408f832a1d8c1af80d10d5a151c1ef83e507ce0bcc13e85870e4a2004919957d2d620a7c15987c1183209e4066860b0abe15742ad8373011e366430784570f3a2bf214fc19504fa2004392877f06be2df213ec19501a21ab41f384e8845b2af46e08ab6832b) (q (ReplayFast.packedGroup 6 0x5a5c10741d581362b920e1c12b087d05ee3408a3682631c140f641278d4a0802089c5af23824864370848d0dd638142cf41018e7e2faa060c733070d029e02d93d680cf0fec6aa40638ed2236a02dc63d1a1d005e1f781d48027183c536400d8e0e070a004c67910a90006006806f00d6018c0068001001210bc32e87090c9a14ec45a801331ca135491b86cd149216ac5224013801a22d4384853b246e289a006c001001210bc32e864d001a005c0aa801300b6639426a82d927124ed42ca813115da57242308e3f1a4a38dc6ec8d9c80b7000400b815500b61214031c2d90b29016e91b800d001210bc54f82d91995004e0008013002f00340008009085e1974384864d0bce14ec91b801700b6018c033938331d6531cc7286d303ce13540988c471c96373c6f88d2511ca11b42bf80dd04360042033c05b001a48dc384853b001210bc4138cca80c71c2429d800d001210bc54f813100c5016e384853b00020024217865d0c9a28a4031805b31ca135449d8cfe80b71ec402d4063802e392c00687090a76018c71f405b802e1c2429d8bb4802f1c2429d800d00020024217865d0c9a005cc7598e50ad213542598c2e802f003491b87090a760004004842f0e22179c6658afd153e140cab8928f02ca25746ae8bbb178216b45dc400d9caa003400b800102aa195432682d90b2a162c24488c10b8a1eacc72893a802f005c72882d91451005e000801382aa0b64b37400d8026178c384853b246e005c7288c230012391c23680390bba35a466b8145194a003469184af1c7a39543698def1012044c06e86211b0e016c67c8a5319ba336466488930f8a17a439d81012499016e000814d0c9a179430182310746389c19a9513024e2a1a006ce471ad205140048cd71ca211b4384853b000200e432a864d02ca00346cd86d90e1e03fc51f8111014e1f9406095c3029a377c423805b1692544a00bc60d1c8e1c2429d80090c9a178c6b48145002e348c72a85692b8a38f46f784af1186328c417821b298e20fc65440178e1214ec00098e502ca39542f195c50f56197cc8480010e061c442f185e722d2587ca2b83431692104c3c9818d1aa1004e004842f104e335a006c00102ca121c7094001801210bc2f185e7001a01b402780510fee00046da94611b6e2a04547959303c64e0c55285b111a228ca000c00d0bc6387400687f7009a36240258d4902f604ec0278de11ca201442c6801700d601040368009292234946df8001068e0d3c1d18e00801b0034004842f23be019c54f848505b216540a880c0801b003400982d90263178c21b8c2280270b6400680670bce162c9da960f1b6e04c471f84850b2a16d40ab8ccb2706004c0f3917b173104c600484ad0b9e3282006c2d90019044e004842f2df60a2a006cdb5001a019c004842f0b164e249da85472c1e04c40428aed090a38d471e8049084659c46c3813b04162a7c089420b80920024728846f007212bc4a78d2310da1edc111821f1b7e37bc5178dcc822739446da800d0caa193408986d9041600242378039085e5bec6e68435043e4d1a105c4c328fe05c2098c0092c1e394423780390bc6179c09b815702a235a46ff8d8701fa08944938347069e082c6ef4067801210bc03387090a7604c44138a2880cf178c384853b0262308c0338437994a16ac21b9237198618446624437a46e2392033c131148611449c180090bc61c2429d8c23234236d472384df1c6a108c0248149001a2be42378039085e179c51486d31bde088c033885f086e5bec0f38e27063a33e437d44518012178c384853b0262308c8d08db51c8e137c71a8423009205240068af908de00e451486d31bde088c033887710be10dc2998547112618442284533826200242f187090a76308c8d08db51c8e137c71a842308de0124006814900722be451486d31bde088c033885f086e17a46708cbb261648dc2994a438e1214ec652413182621c2429d8db71c5a311a098c009085e178c31388270e1214ec5808569026122d645a87f700a2013c02685e31ca2377c71a8caf14bd1b36028804d0fee1c2429d88b514861b34652c5e31949335e2f186270e1214ec5148e50976b28a472c4ab395862ed251fc7110bce28fc0f343438e22179cab883432b2928a62f1959d145128fe713833e9453178c66b4971956628fc94385b11451197e6ff8711067e35a4ac598cb1731121e00487110bce51444ae8dcd090e35a2145c65f0c9a0a2cc828b2a9277197c975818d01811c3e32f864d051200242178e131bde39446e696fb12751bee00480391b6a25c46ff410f8c56043a261c7030e1e1c242f386fb1a36130a580d1a1160138be6058b29079231ea19ac7030e1e1c2437d8231066a130a716ce510b9a392a715c609141538a62b681329c4f179ca42449d850212725a2c6ab1689389603780690a3109de13b95489847308c63c4e1f8cfa553270ec9ff142618445024a5f8bee297a42bc52726fe215a70dc1511bd658bc2794e0795ae2b2c2bc8ace8db71b6cc3846bd958644721a6c6bd312d0d2e1a5834d1c0d350e1848d431c19083e32981c1041d370e534853e9a17342c6e14e1795722b5c1c18abe9c2b38540c1817d1fad38567c381791ef535466a883769c2360ecbf84285aaf20a12358c7532241092e26d86b0804b009400e80230496) (ReplayFast.packedGroup 6 0x42948559179084e082a044d091030e40741189061006e01ec041807f14ba41e4023823921723a2404481b903363fac77581f508e611a413990b083eb036c10887b724ee35aa0dcc1ed203902260c3901d1d1208c4830803700f6020c03f8a5d20f206e411c821102e6426c0448eeb03ea065c7d441f582e6061c80e813b1d12036cb1c8f4a8113036c83c80472172022415096130fb6205ca8281f5068e0d4c2fa831b1f52243c85981492e1d061e03d808300fe297483c8feb098605947a58e890116062c7d4819103263bac84d80d3030d130e0c58fa90462418403d808300fe297483c8173212e3d2c193978d06a6113e0c9909a861b062c7d480fd1e95062e7f5814d03f2113c0c5990b2a2642c477580ef1d12130c3e7830c89873d2c227818b321a517484881430fce529a227c18d03f23bac84d814d036a544c7f580ef21623a240c2844e876f0a1c49f83b6889f619485b4429898631c2210c0db01aa3a24a5c8eea86df059484b4283a9525a0a0bbd68f1e95033e067819f0851042e27790aa819f0a0c8598421050642cc067856d21563d2c01a814f08ce01240f6810b2511053e07180d52162139c775410b8506033c2a388912165033e08590b109ce0a0c859810b21620dbc0b980cf025e053c7a5813500ae3bac06a817f21360db468581770843173485b436f88ce09ce26f90aa82ef00d40f692888217042c139909a82170a0c85984710ba205cc067812f029e04d40f6836d20f2342c02380e313ee3d2a067c283216605cc0f6802301f63fac0bb81791dd6426c1c684e709de42c485585d108e20124210945f019e04cc1b7810a819f3d2c8598079019e0af46859608821742447a5810b01f600a40b98df50f261f1410881e5149d108685984711e9603ec2a3928c850705cc139828321364244afb89c51fd603ec1b681771e9641e46858eeb008e0e3427384ef216242ac2328d9e871b038c27390b0850709cc84d81730abe517a139c1791fd507b60a08f4a839f158485b411789b637d407984c708fe5b7412c860f04e60a0c3ab909720c2091c2f88441215610840e7807f026e3d2c19381170fc61fa43f5886d101e2124ae3907903da08241a385f5089e019423390b302ae0e3484841cf898e11fc2208021212e03ccb6e984904b25af467889ad042241e484881b90642073c40787e92d8e3d2a264d5c109ba183ca5c40258d020092235cb1728c90c9611c8a58816b067c11b823320c208e48488147016a3bac7f5808d1e96152419285ab194d06267878f011e0e11ac499409d861e0624187809c85f3067c26485d12fad0ad632a865907b62214abb936724120ad41ed8249119e08bc07c86c305f1257618c9330910b02c41ed8249291121be3488613110a60c213bcae9173503c60788276814b02941fe895c902721bc623400fa4ee204c00780ba87530ea45df4187830e0d4c6eb96128ea33b7c1a78ebe86af0d5c3a8854e953f046c42f4a8f82364c02544c679146e5c141324a878bce04d2369c5250e4a1b4a540d331226644e2536cae72dd1297ebde8cce94a70f1425547138e2630c439b8789187a30bc39288ed164248941e183e507be2e5c601871d112e0c042558ac716b6294c2db8c3894a70a7c28e8a498b7a30ca389cc310e6e2f3c6178789187a074460183df0e4a23b48948b210cce19f461b8c3b1b4a1c4cb848b96948b1cb4579836a94870fdc1e3894306a223cc4829142947f16b459b46498bbe185c3244345913e1eec44595870bae174c1a2921e947314746c24a378cf21dca519c7372aaa14748db4a2f839a219a514d145252a351a513c13f01fa5292507c7192ab927366048c07261a300a4dbcc0907922c9a4d5c6791aed26665f78c1692fb1834351495d87de305a49dc6ff06e9249e9ba8c3c924b0f1c5ce48e580aa5c8a2b4c6810ad1236e6fd8bd091a3356c60448c39a5a183c26e925882f705ec99848b587ea2d8243bc3d71375217e399941c90ab0ffc5ad41a98c1a184c0d446f184824fcc3788358908f046c5f042bbafc22322000c00105750096000802484970004125434d80020d32417c0012f6d09ce000827284df0004137437b80020dea1b4c00106d120260008cbe8fef0004671479380022a22216c00108591e360008ab68eaf00044db473f80022fda154c00105511cee0008b06882b000420a428380020a0a0ecc00103b1025e00080968e2b00046bf42b180020ac2388c00119711c3e000892486bb00041ae4709800226aa381c00113991bee0008a0e871f00041c746e1800261d2135c00104d51b4e0008a388a5b000429646cd80022aaa332c0012891197e00094988cbb000455046558002471a326c00129fd18f600097808c1f0004b8842bf80020afa301c0012d5d17f600089988123000404845e98002502a2f3c0012a011796000940e8bc70004a6b45dd800225f22c6c0010bf9155e00085568ad300048c1453b80021992299c0010e29140e1fc8be289ab194c32d86d489872d841fd8bd489670ff4ab644ad992e2f840e88c1489131a041248062890f1c84228c71f174110fe390871f176110de00c8c1a82c7058cb904435a99a303a1c3c22313390d7e1fe8be0868735c459243358e5a1d5a16cc3fd16a50a2e34b878c841f1a5c1af420b99e61b72100c72315e1019e17f806683db)))) (q (q (ReplayFast.packedGroup 6 0x398426b87e30fd221b43e8809d006f0144781842308c6013475f806b006e1132085c2631711034e9738eda819f11942b84071809e013475f875100e2033c0238eaa819f007c036831d06e23b6c0f080cf05023bdc1918eaa819f01b418e801f06e23b6c0f08071009e01343a88edf042e3afc09e80511e0639840198eab02420c8c3fa8ef704ea00c406e83952b123c42038c04d1d7e0144781854b1e16151c254405d8326278a023d443024100de2a3854b2c5e3c2a018c037203a062c023850d1f523fac0c1909b13ba42440188f4b00ba3a240b284ef2b82425c85582bd1a2e41e43f1834f0fde5b4cb2290b280bb3d2c01b901d0316011c7f5850d01d200c4b2090b721665b2c3f484e70fa2593485840479fd600dc80e818b1f52011c859813f061a3d2c08887e324ee01742a590ab09de034a02ecf4b006e407402390b30316289c7d44047a16e00dc80e81550062544c02e8037203a00c402390b1006e407402e803122d212c401b901d01d22c0a02ed09100ba425c01b901d02aa062c7d480311e960c8c68b978d177a1fa41a38b9120f21f4406790b100e23a2406dc0ef2c8101c604d8bc92d0601c41e98eea819f00dc80e80312a25017601b901d03163ea4848813d006e40740aa803102ca544cb228f4b1d120c3485882831dd5011e74480ef22d100de7f5814f019e05da018cfeb00ba3bac02390b1006e40740858e8901b600c485981491f5204ec0b9810509c642ac16e94ac808f00c485981491f5201747758037203a05cc7f580471119042e085811d0ff2225401890b3006e40740a48fa9027605cc7f5888d2162045c85290b708da17342c0411d82923ea40b9811c821705247d480312166017477580478a96042a018c11f006e40740e78037203a05247d4813b00ba3bac02381730062055c7a59091024e426c48c87f10fca52d2093c05d03363baa08fc1491f520174775804702e6047c858803102ae3d2c84881271232061a093cf4b006e40743f887e501263faa08fc1491f523d2c01b901d01c60174775804702e6066c7f5909b035a097c93a831d21220d1c974405d80ba3faa08ec8dd1e95030e09d80d5068e59a202ecf4b006e40740a0818e807304eca34403782e6062c7d48193213600dc83c835300721f6c3f995d31e9500e60b981911fd6064c84d803720f23bac150808d018500de0c98191008e00dc01c812703fe147a01cc04f008e2bd401b829300ba062c7d48feb020a06447758193008a011c0b98461023e42cc09f854b215611e423e8477216242e48528b170072579c3ed87f32d925b4408e9091043e0d1c6e3906106620b1a08fc193032200dc242847b170500de0278193213606447758feb008e047c8598037041217d40cb8485090211ec0dc4037823e42cc027805d0a8e062c7d48feb020a06447758193008a011c0b9802d036e53240dd9061006e069c101984f21562bd40468485090242c485296fd08464c620d3c1932136011c0d3820c837342ac85890a5084610e208fcfeb03163ea408281932136011c0b9813f023e1fd4512811d21220d1c10393a72992069e9278416823f01740c58fa90a9642ac7f5819102e61f74069ceeb09be519458b90b0816b11f46f3860108bd01767f5817303163ea4082805d2166047c05a90b103223bac3fa87dd08d502d60c9909b03223bac2e180d3009e02d2069c0d3032f011c57a40d382e6062c7d48feb020a0174859811f0fea21c423f8479214a253c855405d8326426c0c88eeb008e05cc0aa80d3032e03dc042805d20f20b0415085c312d9065e0b9819101a6011c0cb805115e9065e0c890b1162e062c7d48eeb02e642ac23280e71e95034e242848108f6372a05ad07905820a844b64089863a2362023cfeb008e02d480e8147011205cc80e84df09de42c477582db2cf2069a05ac0b503223baa05ac04703163ea409e837f016a3a240c98b911a3d02d60c58fa906fe05cc0b290971e960c8cbc68193172102260238feb011240740c58fa9020a02d43f887fd01a63a240c881931dd6426c04681650752425a069c047011240747f5818b1f52041405a87f50fba064477580d32c1502d60c58fa902e62894227408981123a2406d8033008e051c7f590ab042205cc85b81971dd63454a3287db29a202d485c419781123a2406d8feb008e065c7d4825f030f066c84d4089811242dc2de81b91dd6061ca5c41b9808e051c7f590ab02e603540f690b1022e429423181b883db069c93c96fc8373011c0a38049042205cc3864187add2043a044c08902933fac0c5901d02e605240bbc5eb1e9505260c5814f203902260448173008e3ea480e8feb02923bac0cd909b071a097a0a4c0d51f5205dc3eb87e281133fac0c88eeb1f52129c0238173020a02340c9909b144a1fc43e687fd2d020ea41b78e88808f05cc8488187203a02240a490b101c608e40dc823120c200dc03d808300fe297483c8047042242dc2b081ed148d069e0d390b68293424411882390112045c40690a50372061c80e90b900f6020c03f8a5d20f205cc0a48519094e137c855842326a2581a0a4c231047242940dc9061006e01ec041807f14ba41e402390b904224b8c34e9323084252e47f58eeb28ca1f6c43087c32c0e04ec0a490ab1f5237ac8594117a2f21a7408b41b9a17211cc23784692162) (q (ReplayFast.packedGroup 6 0x3eec87c908321e63d7483680d908ca03f409c82130f8902ce028804b0166286c1048069009e012c0368a2312ce0a641fd83f5006226a44df971305e1087e1fb83f312fd082e11e8694841301b4037989f0c5a34620fac209004201ac028804b009a01bc34e922f30e234c424f820b043e17042e38cdf0b2627b40f6934305f207d210fd22f00d601a4025804d00da01bc5578a4114f24c3466f8a650b860774498420b80960144690806d00de286cb548a57313e18b2104c02100960fac028869d245e61c4698848b093e08241058aad284a24148ee8a7700d6012c026897119be234c53185c303ba24ba105c3eb245e012c0289871093e1a74105804b00a261c424f922f07d650944ef91c113e5082e53a8a3b238248e43c7872b15450826b5489e684071bac28e878f238230c201fc9f90b5a16c44f989df2452279a010c021007e1dac3d5403f8b7600843b587b10b8248bc01f89ec83eb31e4516930d14cd07b6496891f261a248a01fca130e3227cc98589de8043286c010803e83b729e44e783f512dd02ce43198708043279c917802100de1104392806b17f2231201fc069009e0074010804b00da01bc50581db0f5e1e6c4f388ed05f602cc22082c10c1200fc4ef41db8f5e1a0c3b18069009e007400f804b00da1e6c3cb81db11da5bdc17d811f0582095c24a853a83b700840378443245907561ef89be839f4ad43bb41c585e6635c01841b9996633a498a8cee836f1e94b5440f381e602ca0d6c7311795069e3988579034b0d1447e41978c224ccc1bf896a831f5c6c640418b8e3a1c6c0038bc6830f02c44bd417797362f4c1c18c5e829305240bb922918a105de0c38177078616f467f816a83131a5cbf14187a8f61a0434e818882ef16eca3d8149270e127c0bb852f030e324a0c4c1491436127c538947a82ef0524a3d849f02ee061e340869d143629c20bbc1492a7a16f44bc82ad28f61eb487c841d048a18f43338c930f5a54f44bc82ad21f224e420d841d0c1a533429c415782a60e6a0a4c1490b76516a0a4c149078e055c5f892291809055e24f8149078e1c84a3d87670cee055c608860f0b6a16f435f899512f216c439b844527b5055e0a487210d7e16c44a585b51329053e34082e730c606ec1444149a8f62ea45c68141173a1d9c0a7849f0c1e2d3c35f814931460fd434b8791120a1ee4a3b8bf12622591c4c5414f97322e945c68ba90292628c3478141173a16f46e086bf0f2224143dc922917e24ecc5d34149828216ec5ce414182922e344bc8ba90d7e05044578b9b0b822eaa0a4c1410b862e6a0a0c6bf171a2ea42d68ba126e223cc902958702ba25e422895690b8e2eaa09dd2910b5e355a08fc3df0f610476428890928d5045e44e890914b6167a051c15d1b2649441d9409d878616ca038cc8317420e0c5ec4005813a170408b83c33172156c1f2800500e1024604884a080e31c94292898515ae2ae456d8ac111da1cb42558ab1156a448c5698ad1102a48e2002c11d022e1d8c39298b90aae0f942c485870ab6157c2da83c30b8202742928547000a01c4051964502ca61c46f197d12c49028e1f2867d0ec6002c38184ed0fee047c0e28cbd2c62028c47682568147002c1e182b906e6255cb6a88991ba2028a038d5151955001617e867d0efe1a743b1841b083a00044eb83152246001426d85110496613411d8070800b00143ea40a39c2a028a038c071027631c460b8c4127ce49446c9413b8282226409d8c0282832e74636813f9812225c593413b8eba22642468c0f163a1784349813b247104f62f086932472123409dc67b073d0476392811d2731049e3948030823f0254381411d8b821c9408e87af0efd04762e081170ab6161c08e80610abe1a0c342877d07221e7456a411d8e4a59143d7957d0efe5ad450341178b8216ca084c4371961034eb28816a8147028c7a640cf95aa0fbc60840a39f563fb46f681750132591480f409da44e1c941ef91550f361e0a04ccfed1f560604776407198ca302c44c8c7c806f02a404c401b809a3afc0278edf00363aac01b891d03263bfc1a994a2806f006c0b989e280373b2400d8e6100e23bd40268ebf00d601b476981d503ba04ec68e81a5068e200c1cd87e5063a135c755401b806e3bdc0388ef500a23c0c0278edf009a3afc0358069003e01b40378057093a05947558ec903ba3b6c7698f0f006a04e4109809d0212129c4fe8f0100363c1c0ed80ce813b0f8413d839b00620d1c113403780a23c0c0268ebf004201bc04e8eab01460c7426b87e30fd221b443480d3022e0f244a080b1088200dc7804117813a3aac0268ebf01460c7426b87eb10b60144781806b00d201b403783cd04b2042425389fd1e02006c4df932b1a5e093c4da8e2b0061042e97e803081a7028cc3b8a1a806f00dc0c440a39d56013c76f804d1d7e028c5c480d281473aac0388ef5003e096467e8edb064e261a04ece6100e23bd40288f03009e3b7c0268ebf00d6007c755810b1db6027405195891e2217dc60f97831409028e0268ebf009e3b7c755810b1db6007c010806d00de353418e84d70fd21f440f184430882096400384a701460c3c06e84bf006209ac3618a0a813b013475f804f1dbe39840858edb003e01b408b831d2cd6027208bc04d1d7e013c76f810b01a50276780804d1d7e) (ReplayFast.packedGroup 6 0x4a6456d4001800202b41d4838d0d0a01ec36c804d029f0534460407b80020ea41c683e70a2a05acc868a9480030e341f38785015a00041d4838d07ce1a143b187a5029e0bb4b67807b01da07ec20e81d912c507ee0fd986283b30bb44ae81d92e3101ee1f381df00fe01ec9c286f70dfe36320a7c38d075200040568401270a1e941f386f70dfe0a240a78377088605aa144c7a50539053e21c87a507ce1a143b1841d048a0b9c14496cf0992053c210444589b214ea200c38d075200043d283e717d21002221d48319f65b3a200c3e70d0a4a14c2986f70dfe10041bb8379083a467496944398f4a0f9cbbd80b12dae5f2415a86f70dfe10741bb84018ade05c21d9c5ab185d02b6942838d07661b3c3d280010752100421c83e7053a05acc868945321a0f9c05681b530a6020437b86ff10ba18b221cc3e70ade05aa21bd5a1047224f2200c3a907ce01340a680d287bb17242b69870853b5f0c540400187ba1e241d4838d07ce1a143b184010d3e09149f5843712ba0a740348001029d10de1f382e70d3e4faca6582450d0a106c90a903d03761086af2938488030ea41ee8789083e5a941ee878911da0f321d9c3b307190f761c696eb2da9077e1cb81df19c90ea61d488ed08010ea61d4838c87a71a5c1fa891318250ea61e997e52dd623b46028c5307ba2d741d49477185d105e2e18da287bb0914173840f019a495a1d4c29307ea0ea21e9d44711da5bac1e6cbd1180a074462743b387ce1e121d4c48d189230145ae8c4f31022424a12439b8e2631021cac3e70d0a29b21c8c5c118b90e364768c4c86f70534a89437382363ec2076c0ed0e750dc63d288e686df5fa437983f727810cfe1e4823f15110cce4da82c131890cc65fa945524710c6e2029138862b0bcc018430fa25660b2186c303075505ee2d687190de9013e0278ac68037006c0bd42dd8036122216dc01b15210b0600d89968573006c6e1429d80360f72086c01b02190a6600d85a88523006c5bb4281803629820ecc01b03b1018e00d806284f7006c48842758036223a139c01b125509ae00d8b4084c7006c57a425f80361b3212bc01b154d092e00d865c8463006c54e4227803614d210fc01b1535084e00d8a988413006c54b41f5803651e20f7c01b2d3107b600d829083b7006c54641d580362a120b0c01b2455041600d8a828167006c2984085803629f2037c01b14f501b600d8a7280d7006c5374069803629aa02ec01b14d100be00d802e80a3006c042404f959e4ecc47c88a51b66381c56793b311f222940f7860d07062b4499989768097012c3cd93e080970f5c971869b06165f04a0b971f2ebe5d2c19f404192a640da010c69b0a7500763348b0a8037007400d89e7004219f40ea91288043006c4f3802100d201bc28c81d52ded007600e81f50165007600d80b30f1200744f3801f800a1dba00ec01b03b6006cbf280413082103c025801b2fca6104207801b0cfa1d8c010801d003e136c272853b04ae01361f3816a80971d8c0108069003a007c03785190d061254272853b06f6095c1f3816c808301746b1401b8036286a01fc72d25a9006e01080b30f121eac118804b003601b40358041074a0144027804d123a284c4c3803f0e5a1c640f689a91a960e0c7f98fb120fa43340468353020a51b40b08db317fe1ffa0f6c98700da01ac1d2804f009a358c40c83eb080a259c46f89be808302cc3c4802103da1eac10982090462010448e8a13007e103c3968967287e24143dc937113fd010601080b30f1207b43d58231061201043a582271016149452a4041804202cc3c481ed0f562ab4545820900d658bc0208a63043e400a118c06b009601340b9951303b9089e18e806b009a01bc2c985950a8e2dec2f4421f8096006c026857900ba413c061c0c31f95082610980b300961e240f687ab06120084035804d25ca0a74395874b2c5e43f41048040842702cc3c481ed0f560c24025804d07d60ccc50d92e50e561d2c104c0b3004213d4025804d13f2247450989ed007e067438c8579033e4d8c2ea41f583ea26a20f6c1ed016626a44df81f58032284a0f6d32b0cc607b4b2389e683db4f841f580b313f2286c4f9941913be279c91780071415076e01098772ef6531c3638e248167288c059806b00d2012c026879b0b8e06d4005891c816702cc51140419516298c2bc8aac8043076c51180210082282c4fc89ff03ea286c38f81ed041227cc9c387df13bd082602785ad2ad225444f6873523da28120fac1ed11da279a0f6c06900a2013c025806d05f600c45a2860883b70084059c0b300d601a40b981b5009601340ee40b38b8e2472020c02103ea01040598209094e076c95885bb0b8e084c0f689208427012c026829c83b70144025869d30e234c443181db00d201b489c82f083b7012c028987110c6127c0ed821313b6258434b83ff122a170c2a089ca8427012c028987110c601ac034806d00de087c1098931155e170c9868a6484270fd44b34209a45e277a059c1f500423d74059831d03ea008487c805121e61194025801b01b201347dd80410d5a135c3f488730a16082428340b383ea008405990f8841316c487f40b380a243cc232804b003603640279083009a3eec973906d042618847ae404183ea0084028804f0082012c026801b143619f4c0992e70166))) (q (ReplayFast.packedGroup 6 0x4e408887e324ee024c149808921d23fd405d96571ded02ee06c95e68127022487480031f6a3d5407e8139205a038c0498a4b2c6d024e0018fb51eaa40b4071829301fa04e402281112c6e1fa43f2817d105a200c86f81af05660af4018907f042a623427f82de80df05d42f54035851e024a016c31d00063ed47aa8139006a011486092d700de00c40728221244259ec23990e1005a43c2044c16b2a2a055424280031f6a3d540b98df880a721940de4029a1c613bc525400f89be438a001c16b031a053400790c1000657dc7aa80fb0286594c8718049005243a4232808900a6036c7494089a182085c1108225043a41fc84b90f1011241a2029c0df0f8900a62af962e8007000c029802921c5014e2778ef7006703641394029805243840b5818d001e43047fa8f5521da43bc0a58ddd06f643a2014c16b001e43040018ff51eaa03fc8768029212e5b2c3f68895029a00cc8748e0f01b252c477b90f109060452019c18d06f500a67aa805300be341c072822e800743b40148e931fea3d5407f800f2182052c01990e30092119c3e28221043a425c001906880673fd407f816b01de003c860814b029a13bc13a80570f8a08441128a5921e100a600790c121da052c7fa816b029a063401490e304ea5a3407d8f5509be43a40e084af21c208cc0f287c480533fd4019800f218243b40a5804908ce00a491087e92d963d52014cff50116003c860816b029a088411281e5212e43c414681db21d1003e0b5814d031a3864014907f0176003c86f40bb831a6434a2e402986ba015437b8363045623c471483a10052599a007c2b11dee3fd4046818502d6063406b80571c320d7402a814d0542086405d87db001e0d1c4e283a121da3d54878814508ea2642007c2b11dee3fd40c2808d054205ac0c680d701761f6c40b821900ae38641ae83251d263d5407f81ed21e2003c3f196cb2ce643b46f590e281af035c1b2d483212d07b67aa82c1047207b487490ed01b2582210cc16b031a38641ae8055029a0864b1890f0864b0a840c280551096271c12c87db102e274cab59068856307e40b5428d9baa4382140c4ef1ded0796860821d03ca41a213ac47104e7137c87441e5a182386410b8221044a41fc84b81e521e108ce024805709de438a117d0e909ce3bda0f2d883131a0ac20ddc46708da438c21390e0811306ec480822f1c3203d413990ed1eaa0794860815323360c9486f90e30466179c7fa8fb50a96060c04483a484670d942ff41e586fe008c01581bb045e0a040f241c195de529a0dec42308c610ca037c22f00dd035606a946482c3109c27084c52a32070422240a5846e0582016c48104e65624a9b8233005a06f413a828d2a65013e210804f08720ff463e8c710b5a326a027c0a507ae1da4210844b15b62b6455c83fb0e721c8455a8951049e2b54301804f15ad112e1fe83472da910e65678acd0b5a2b62210c3df0149103663e83ff07ee0ff45b18c0b28522f5a200c007185d0f9e2fe873f08350e7e349839f24710b9e3538654858702c4161919d05ce0914c0343d99a8e21ac4668b7e875353343a4973916e6480c2db97772efe163409741c58f5a07121aac48f09221eca151c2a3150d06ae21781aa86731c94bf8801e85474ea45a340bf8a560c64299406780ce0f7c2c7936f081a5b52033c3df00c61e242d9406380c6019c02a83d90cfa1e1a033c0bf1899018e05f8c4d07be019c127867d00c5019e5ae833918a6019cbf283df000219f462286971732313c5918ac9122608f41ff878712121bdc95288251892177c33a9803280a0d64625860d185e144415140678672365c6238c531732313c7048b5d17a2236c38e8697287e0bfc7058b0f120e2b0c306883d00ce0d54c1e8c4a867302fc62283df188e31343d288ef1c3e473c38b8c2f1732313c5e88c490e660bfc2ef924d184102fe00080bf18910b5ebbd8c2e817f02fc62342d58d5a0bcc0188d8f164502fe16a86ad1646314c16b92a5116e313cc2e833916fe5eec05f42d791d21ab4627985d0e362fd461042d585ae0b521c6c4950df50ce6591940517310b5e34787890d5a313c3d789130c2e242445b952b2faa30ba16ac669189e1cb438d861705aa24dc466886b0bde0b5c5cc81cd16450b5e1ec830b1a750b56627872d0cd227844f28b2305aa0b3c16b80bf06722e641ec830b232a2bccc1443398c2e1c6c396868f039a50144a38867170222cc0a58471225660ac19c42ed85da30541c683a90f4a30421d4cc130b76302c604896905550e562d58c46871b0bb460a85bb30ee239c0008c1305563014b549201078630345c68395071a2c7a1cacbcd0a3a1d7c2ef894d1062256458e438d9b021bb461442ed8ed616ec6098c1505da4c3415542ed8556151c25389cd18550aae2e08c06853b1c8438c8ba7000e324209ad3a9026a04cc29e802b01021102144c0552dc5091e2d682aa83f7147414f41d995ae0fdc60940ad848e5d62000c001015a5ba43cd96a4815b0764000c0ad000107664768c0511da327c47681fb03b230ba0fdc00111da312433483e7189e1ab4c2e8761188e1a142d584f9091a25a4621828903f635ca144c48d048a17145648d93113a4a9443d881122ae12e20fdc691048219220ecc3e7226d02b6356839480f70b349034001871a1a74000404d8896) (q (ReplayFast.packedGroup 6 0xc04396948d16c6170c62b81fb0b6e31d2062c0c504ae3192062c59700cd025e0278c4718f2171c3d5809718f603145b180d9049e5d8c554973d073a371408790da81b335d469e40c598fa1cb438c8697018a2f5c8fb89050f7203646329229186a44bc1e1806a81b331f438c872d0d2e03145eb8c7d23ee24143dc8719261e274461a40c5880a0c44a0d858f16520f0c33c9566812f025c2de8c64812f31f463d87190b2e025c087913b0b86315a04bc99b18f631f4605809716c6103c3968c73181631ec38c80d916520f2451b800311f20fa445283092e62065c63a409783ae51dc594404f81be085c07b809715aa07dc5668ac9009e19f4195912915720f7c56b871d15821cb418080a70a3647f2027c2170f121eac56c821703ee2b3456780df0f1203dc04b8ad515922b5c38c872d31524dd40f68acb0a36229410a8ac72382506491c891315a61a5ca04845730c22c3422e8ab515a21834062920302c22c2449e8abf0392385c027833a842b4e8410a882725c60cdc90d843d046e480c31640df842e1e2404b8ad503ee2b345648acf087216ac392867d244a00041958ac70786037a10cd51d2689085e56d81f3812e2b5456481f3036e2b6210ace1703eb0e7486d41f383ea2b3c0fb8acd03e62b5a07bcacf15ae07dc10b843915b22b3410a8adb0aea246c48b87190e5a62a407b81ed15962b4c452897d2811085e04b8ad51592085cb7b83c30cfa000419580df87be2ac455c8ac1047e025c56a85112fa248b4568809b085e037c89e421783ee2b3410a8adb012e2b543af8ac9158e12342d58ad70e5a000419585b315622ae41ef867b0e3a2b044c28a53060208fc55a80a70dde14745659203073e2b4a10ac09715aa2b240db81f7159a2b6456b85c1159607ce0f9860d02f507ce0fb8acd02f62b44b8d861111f22b4c4448cd12f79025e04b86ad03ee2b3456481f3159e085456580bd15b61a3caaa890523ba4c5456387af2af9085604b8ac903e62b3c2ba81f7159a018456b96f7158e16ac8ae85c115b507ce0fb843915b2025c56b8da915b6047e2e080bc812f2b5c04b81f7159a07cc479811f159e10e410a8ab90b8204845654215800e2b22108c42f06b507ce56c87190cd607dc21c8770812f025c567411f861e2b6a04bcad7159207dc5668097158e25a40028aca812f1ab456b800115622b240038ab90e4a1d8cabe96f70d061ebc08f83c315822b440f98dad0dda333444083eb06fe385c55a82cd0e8a1aa404b853f038201720fbc2f5159107d62e08aca83db23e4483936083cb55f446241dba542513cad482b30d02197a04bc251012e0afc16341c1862660120dec64b167906ee1ff8c94835f632c831832721790046237801083275d1c202952682c32b4441f8ad880431d94010414583e230e20a1c7a7000504e611f805904ca027c98e87d2813f016404f8268824323e445288fd0e6215e46d98344822b48fc92893e6821b08fc1e4815d22ca28fc1d8889f0dce23f44f7410b82ba50c4080d16511e6481451f40fd9a1224144268c01113e0dba07dc7370a3a2f9c47987770c6618dc9a540f7a472242c3dd85d70ba61cd46d48719120e241445287b927663442076c2d105a64882073c89d1142492437840e585e6042a071c3e928f6000a06fd2bf1ac9036e5668bd50236315206cd7870585035e1a18c5c81470fbc05140bf876a0432037c4f100dd02ee38d91a8809b1e2402640938ed202fa01cc175007102363b081f681131d7c080406f81d61052032c34b15c5017e86390fd0ea64402019c3bb06324e2a016c6f7127500a686d86b12239003e3928c46800700b487680031f6a00a42a590e3050200b487680031f6a00a42a590e30066003a014c0031f6a00a402f8ef703023fd202fc00f00be00b48768f551fea139c70795ee805300b487680031f6a289c7aa400f805a00a47078065000600b48768fb509be438c2a58ef71eaa003c0738a4b01ee03f409c80450f8a01bc87094a1129d003e01690ed08ce003a037c47f042207940a9805080cb139c014802d1c1d00a6014802d21da000c7da8f5501fa04e470c928d022237b4238846d08ea119c0dd87e302e643a487090f121c613143f784e102420d1c0b0907f06a60d3c86f90c101da0b045254029805a43b40018fb51eaa03f4022854b21c600a4b0482728053000c7da8f5501fa04e408887ed112a00b4876854b21c6151c70c80650b0a00a48168089294601bc86097f50442085c84b907f09d602d431782a7069901be0b9821100de43c4111836480df054c0018fb51eaa03f409c82c108fa43a427781f500dd02261088347070a4e4c860402980063ed47aa80fd2bd6067c01690ed00063ed42a5802880df3bdc749828321dd00b604490e900063ed47aa8ff5005a40b4071806e805b3fd4016808921d205540498ff500063ed47aa80fd02720444a5187e324ee1fec06b819103263bdc86f808d01760fb45df40d780063ed47aa80fd027204443f192771fea05bcae096fd1ded024e0018fb51eaa03f409c804502e606040c18ef721be570466f89dd1d2613bc01890c101be438c1109906805b022487480031f6a3d5407e8139008a024c0aa80d71fea06040c18ef721be337c4ee82bd0062430483f8d0b01ca0d3c3e281111bfa118401687e881af000c7da8f5501fa) (ReplayFast.packedGroup 6 0x301cc4a91dd109a2cda187cc3109f21d1435687630f361634097904721ee05e47fe412f89ce34d4097860a85bf06ac09f80bd0d5a07cc88e82df186213e48898cff09ce1e6c5be42df8356447435681f3027e1e6c16f84f9222633fc2738b7c85bf1cc47248e4507061c74619851d05be0d14875831f10f10afe1618001035608ac2bc8731057e2c845178c3685bf14743af800116421cc438e83c307be300c12ac301047e057412a42bf85860c742d58102845730c42d58c5483cf0c0411541ab827e0afc0db82bf03e604fc38e8001165e0b0c635875f03563174398851d03ce3044180815d047e0f1412ac3b10c8a095442741e787be5bdc8948c811876194c2ef96f1249a0bfc5ee41ab98d60004597831d0da606ac608866507be0c5c1ce89932dee32040f38c3b039a16ac83141ab8da60bf42928c6b00022cbc0ae823f078a0ec442892a50356611a169c43b308d0afe15f82d285b716ec63542d3863a040c161c5bb027d0afe0f9875f0b2e04fc38e800100c62c8c6028301047e0f149f3884f10a6227c12a8c2083e707cc09f42bb8b76360209fc01f18a61c74396804f0576000416983c3027e0c0444b83f711322c9c374851b168504fe027813f07060aec0008bcd163a0b0c15f8c0d05b6301c4c4833918210b6e392872d0a4a20549fe92391abe2d6215fc04f0576000415f42d98b6a301a169c5b3057d04fe0278001057604fc470912b284a0fdc1618b1c827f04fc15d8001009e1cb438e87590aea2bac15f413f85760004027872d0e3a04fc15f87250b660f0c44c8b1d05861d642ba85792732301a161c72d11d22384952912b28064ff4a129239179a2d6460794cd2e5a556215fcc05112e2c8a15dc31d0576095c08142bb8b2e0a9e913806282070aec6338c6d0206302463282a718e21cb415f82c318aa15e405c8c6b05ae1834308828d05a631a45b086f30e925a4c34b844923e50b5e38e954528090b4e396875d0c220a346348b610e921a5c3c5890717da018c28d87250bc90b0e3328062857f31b41538c7118ce040c6048d8117aa623c63482bf0586183447b42c3a812315215fcc650af21334033804e854f319c0e6825918da040c60482a71b022f5417f8733128e31ac15f861105861d0463442bf8f4a256c1e1878118890a9e12c8c6718da23bc3a282a718d60b0c1ec8b6082070aec12c8c6518da319cc918103057e36043a282a705862204acc98871b4d0b0e6338c6d0c1a336c3088c6b18d200f44638d19255e03e4c3d42bf98ce0f141808a0112b60b343068cdb007a31aa153cc6506e20a346359405254a23a44c48726820719d42ef8c6d0e3a27c41e2823f06021d841d3895718e20a9c396828d280a22044ad8a17116622ec952822107161f1c41188e9020601643aa857d0f890a36306861105190aee0008b26843b1d7c10e42b380022c92158c68f05761aca153c72d078a0c04a468b60818f0bcc6d38030806f031c01b42a18b86301a147c3df18250a36a668c68850716dc62d4281b15a60b40ec42758b7a31aa139cc0d03a22f62134cc1328522f7a0e0c1c10b1a0e3c128802e84cb060c1d842558e621474bb885a684a71cc438e8301134908e611e8241163908ce3ba87770dca1b9c31c85a50761035e06b8030845f0bb45ac422ba40a14742d386430f8d087618183ef0439087e10a8c6a843b14748b085a70a3a5daa10bc69109f908560038b9c817f0f5c05f42059c2a3fb4bab901e83db369c97e813b01ad075e1ff850282c30b645b741078d1e0f14180871d039a1bb430b81610f922e041c48a17020e140427f8d9e832f123411f85df0e5a1d748f14193847e0f146a388bb104605bc0b6c09b1ac905861808d47047e0f14c0c413d885e0802091d71f056903ce51c88f281e315e48ae402d8e821d942089123040a5334b9c87a9005a5ddc2c6968c81bf2dbc06ed42516d5036642683512a522db40008b10810b2af462340218042036499593e1010a05ac19980de80ff211c630402180fe008403585c881b31b1c010813c817f0c2c9e84021af720c2ca1d89bb009633ec34d84db004215a412a80f302e101fe2e0932b00fe015410f824f083e4f2a03fc07f27c102ce06e82de810b0c2c07c80f11a5d01fe03f80df00aa194cbb7407f80aa087c32d865300fe5d2c1d182390dae531c3d5407f8616015403f807902c205b412a8253043e021405987470326048c06c88e51a5e6314b7c8459017d03661858055010a1d1c10f824f04920b6c0eb833d01b2065a0ebc74700f20154ad9975b032f6314b7c845883274f2c0b6824f00aa087c20f416d86160efa0b0c6c7027b0154bb740f784aa00ba078c23519a5037e0cd830b08124cc419e80df01e2323c0b640df833250f41859395067a064c0b9806b1026126a06cc0f92a9103161cb839900a1003e6ed81332d3657b41b485c900aa003c3d0941707d1029e6278c05014e314438c956916e1029e396867d00022c8c11f80a7298e2e641e28a5316ba031491c85b718950316180875f120e241442683b10b362fb462440a780022c8c39680a716ba0fd4529913105ae2e62053c001164608fc39680c517321c741808417014d03160008b230ebe5dec2db8c2f027a312a04bc04f18f2311c04b80c50b7a3194605867d2d520cac89487a5173e0f0c63e899b0e3a))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c008805b0a361bbc28e80d9308e02cc04540d9847e1d74246867b0b8616dc1cf8c5a81671c943b1843b18b200dc12f408b8b861c4a02dc0790e3a0a7c005800f010616dc63f4011878a08fc180872d0eba1c742ef81cd0cea0364c16878b01161f1c02d82011166206c41894051aca016403a861d07160042045c1cd078a08fc180871d0a36148c29080dd103e213c4558d6525de0ec4045859b027244f445c88bb07120e2c41c80b3065e30644154139885e071cbf540dd90d6200206cc5df120e235c40a40958126000403c802d001605cc6238b2918ca302c04b87af18ee55f43478b3b186a065c63940838126000403c872d01062ca46058a5316c5020e041809300f21cb406c809507a62d6206cd43f01b90256180808300f2003c000802d00161c7445a83f512262c444b292390c8218cc31d83c516ce2d9404a888711c603643068bf50263170c5af40d9a8125e9c6688b5e812b0734396875d0e3a22c440e883311aa501402c8075065e148c30e861b1b3d020e0498001120a21340418b291816349ca944083812601e401680950106027645a8c088107025403c89070e5a020c1fa8b5d013a2d7c28e8ae116c9027639280011622149440a8b64810701e40498001163a2d64602869704721c940418093180a16cc1e18001163a26f403c890523ba241c452890910424a94396871d180e15e4519931517ea30343ac84690261025603c8905109a477448388a512122084952809300021cb4016871d01b2025404e89bd163a2d646038c050d2e08e42bc8a33262a2fd42d98c0d0eb211a41e18131839a19d430e913d071601642118de4813b2134000809c81b30b8c604409580f2241442680010e5a025404ed52901b22c8c04e84aa812b024c0008b1d180a1c94041c525102a3032007c093133602542bc8083001d02560498079005a255c1e685b307860004402872d00161c7418e8095092604c41c483831b7a0c0411f81931212241c482884d0762057c0d68821254a08fc5ec85df039a351c33a8359027106b63ae863b24f614740d5c5c302ed064e04981311b7a0c041c1807913360004402802d12ae1cb4005871d305a244c24b863b0b862f4c5ec924d0a3a1c4c13c8200826301e40498001100a00b44ab83cd0b660f0c396875d0e3a1d6447188e1106644ac489863b02620c040e8807517b104c60058bcd129a25642e18e20812b1cb438e94250f82241c6de93ba812700b4033800a80f301e463180838b86002a03cc00b2daa5f9460b8301005a31c463e871d0e6201e46208a1d249901e60168c710a3a1cc400596d52fca305c0008b3500f21ebc413842f0402321a03cd57d18a500b62de800a801f301c0e88bd2801700b4623801f005a311c0db8c77005a0c740498193188e010c04a81b700021c9456793990a7e14f45a3852900161e6c8e481e50ca254cca57807d0102020c00782fb1341002e3538c470a5600043928acf0ec660043be816903562fec3888131001601e43874193805a311c021809302d60256c5a88c4812700b418e8c472dee010c392957d036e0004567876301261e543cb879b012a64342b78715279214f40b2830f087a134c31884df09ce5ef41389327069102563b18683092a14ec62387252dee0f7c6a98001159e06ac0c9800b012a2704118837c8357311c3928acf0ec60e746e282a30409064e6a9835d241a05a40e08375027f02a48c3402d827e170401640938e4a149429f80439b5e010c900402d805a310c0f9802d0e622b0c0c9871d0eb2238416187310e3a0c740498102825f0c041e2823f04ca54a2049c12f00c63012016c0930e62064c0d5871d0af21d64470802d2dee0f0c09f80bd03e60c740008aeb07be040c0978b1d0dda3032097c75f03cd024e01696f70786064c12a81aa805b024c0c981ab027e1ab438e812f1862000427c8b2518b2185c0e6988f1702316c348802d16bd04be3928193035604fc05e86ad03e61c7418e87630af21cc43ac88e911d64a943dd812f0bb606b40cf959f2b42146488a879b06ba2ff416241ada1ae1e6c86190cf09ce05fc778412f89f200045908d47186d024e3928193035604fc05e81f30e3a0c743b1839d035a024c2bc87310eb2435c47587950f361eec54390c31f5a05f408d86af0bb5024e3568c3117a6000427c8b250b7630c43928c550456028c86d90d1180e1e543cd8cff012604ba0d6c31d073a1c940c981ab027e02f40f987632dee0a8c1e181ad04ab000459286ed18b106b6abe85791f5a1e6c86181831fdd064e0d5813f017a07cc38e831d070600040c9817716361cc40d682bb15d65bdc6c083c307be1d7c28e825517990aee18e81771b0625a415d41ad9b22064e00081ab027e0afc34181932392239c16a4193857e1a0c161813f0e8a00041bf81ab017a07cc38e831d0ec6064cb6b83c307be0b7c6a981030a7e14f428d842f035a0c0418986a908220702189cb75108a1a444ba83f31b0a1cc43a688c906861ad20d6cc07035a3032187d20d06ed0b7e18e81030e3a1d7c6d18c4316463014398825483270004392877b1646018c602819318910afe161831d057e1c94561810307660b7a15fc2c300020dfc0d586ad03e604fc15f82df0af21d4c6188c55164a13e4189830f2232626c890431389f21d143b1819f0e2a176435d88ad1152) (ReplayFast.packedGroup 6 0x41b34221800214e210fc0010c31086e00086fc841f0004297420b80026152102c001170907ee0008cca83e7000497e41eb80024bc20f3c0010f55079600087ac83b3000467b41d7800232120e3c001142907060008b32837f000461f41b7800228620d7c00117c106b60008bf2834b00045b64197800232ca0c9c001184d059e0008b9482c30004677415f8002323209cc0011a01049e0008d04823b000460a41078002326a081c001192503f600083e881ef00045d440e5800233b2071c00118a100be03694c905320f0425184a5063200ba06ec0010f6103661f080d39386034a06bc00118f503460008c6e819f000464b40b38622100c1bb40a78b5a1c643988579034a610a051c7310af20d1204fc00124e102560008ade811700044cc8c9a810700040714079800212b2031c00118c101160ff8bc280770004515402d80021eb4072401f98c62f4c1f88c0680230bcc09340058e5a14742bc8d38800300142e08000800b004401682b28003004400080051646027c5894011808a00b40088c430b82314a008c005008a00b400880071736170401d401180c6007c3b1808b192a31dc6358c5d2ef61d0c2928709187617f45ee80111821018e392832b2fe200ea022c02d0f12020c03c800500c6011439285b307ca2e6c5c685c301290116002801f17323114626977b008a30ba031c78900c501e63c48c4700f2027e1f285b2812b025402780051b82226407e83c30b565b5c5cb4083805a027c347866f0eba007c051977b000e3114617848d072a13e408b887b116e624cb8e825b0105028e002878917362e645d087250b662e9c03093531361027e623800700f1025600f80051739024e2e1804e81230bcc06b408d8c1a34da031c01f054d010e07f92d1022100b60168079188e001c1958c76805b0014021802d1731010ec3f8042808b007c0318c53079a301405389291591010e01680432ef6313c6268969185d010e00f8c44805b001400f802d043e0cac5ce402d800a00b4022803b036e2e940218ba7174215e439893b712a90116bbd8007065630ec64a8c81262a226c6488889114a15e405d94710e362fd42fc8c88805b1cdc39280050a8e00040168c01113e4c5438996d72ef60f0c1ef8b1313022e845c6878f0cea08fc4868899023a24145c3804f104221341d583af060e0c140af804505165bcc5a785b71745011628e888b008a227c98a87bb091e16741aa87b5068a32dc3e5857b0aee592c04f87bf0436099a016c005005a02345a783f507fe0fec5c6804f2fca2e1a046c3eb000e0cacb5180d0805b1e243928547005a0e6c98a889b113e2224b718737121648643c48005011619f48949227174e0f0c64e8b8d28e227645d1844922462e1a016c6ab0f1200143b186832ef612541c68091171a00b429d83f1049a2e1c02e82d303d600ba024c67b0415011602480450aa9022e0028ba481075e646244079800a2e7a033c79b21ed016e0eb8160805b00b4116403d819e2f72016c02d007700145d5401f8b7600142de8289003e2e62016c3f717190076a6480f70781005e4688c70801b16b40ae98a111e6610c37286e727e21682005c00d0c090016005800519050046051800e800b002c0028c4e801f171c0274005801e171c005802d18da1c8c2ef8001166200741e28011009e001400b8c5e805b00040058b31003a08fc1e28011001e16fc0279247109e313c392852701b9007618e8011068e0e74007800100162cc4609828f04ae31b464181cd003a00ec01682cd00160c740df95372f8200f4394403b80160a3c609825718da00740078001063a00ecabf953724825db401e8cc7216900ee005828f1826095c636801d00022cc464181cd063a00441a3839d005b06bc79b401d98f216ac61e96f7189d0046007800b17be0044609828f2de2194c8948c4e8023002c5ef800f00022cc43b18c8300221834acc888107d6384431383a90e510046000800b1662320c0e68675047e0f141808bdf001e284463c8011280a56644408a1712b622ec43583eb0442208c4668e1100b232443948393299a13fc00e8c8a802300040058b311906073411f83c506021d840078bdf0e8a2844008952907620fac7088c91198e1a84a66860716d61ca4179869107e600ec82f804f0b3a16fc6364011839a19d4391823f078a0c04428884f254a208441a913d25de016403a832f08de08841c9400f80160044007802d1906002c5ef804f191632640008b3100b60c041e283f7041e5664bd08b6a80b7002c6458c9900022cc4609826904ae2dac2e498b12812059c484402d801e013c0058c9900022cc41fe88bd120a2134c0f802d1825003e00580111916016c609830100022cc41e28c9900022cc4107800f16d500460058c9900022cc45068a110022016c60992392362320a02dc25700cd00460058c9900022cc4008802da44e313a008c04f18260764963981e801f16dc4868bde8017003c2e3800a801f000403c872d0016024c0078083012a004458e805b181a00b416b405b8af20a82016c60d0c2210d2008c079012a020c00780010e5a00b4005871d060200445938b2b0bbe170c59285790a3a07ec04697a11659004603c8095001e024c005801100b6029c4f28c4d020e312202dc011005a3112008c02d063a040c392830100f20254005800f0106)) (q (ReplayFast.packedGroup 6 0x4bbc03a822308de0e0400a8de4822b040c084818f192a02b457b839081e702b40b84093815a042408187750ee616b41a9403d831e024c5d2803d1929024e05680930212040c18080f30c7218dc1a985ad022903ce0818109012602b494188f3240a457c51f8c76807b02b401e817107c21d9438487450126042408180dd053a6004473835107d603cc048417181ba000a01ec10901260e9c056817302062f7401e8303275631da056c0930212040c1e181bb074e05741e38c4d069a050402a8c81272e30ec34380b1015a05c40cf8c770b5a079445485d70bb215d427a985f057106ee0848103037616b463b41bb837630441718c7707220794443809317ba04246d88c9083cb040c3dc9371190106ee64a818f8126063c0848103182222bc63b418f8212040c0c781bb01264fdc1ae41bb97ba024c08481032806063e48287b9031e31da09ac75b228a556c47940938126013c2e3813481930324081417b8b5a0f1c18a41478e3216b428e873102f615e4a388b8f0aa2175c2e98469028e603209acc5d02061a2c63b8109020616b489d8c9482133134084922918d5042616d82bf04ea313464882e903760d1c08181e5158a24d41b18109023616c409a8fce857f0ba462682750ede31ac13a8c4d0a4e0ba40dd834700ca17f41af806b026a037417283db057d0426648810903750d8e64882e90376309400c8ce686bf09d40274355a40610720ddcc6b0b7a06ea0fbd6470a4e0154a8683e10a86215cbd741bb989a2f742dd81f7037648a461d41bb98ee325408186770b620d546488b4b03760d76a148b6886ab040ca088b4b19210d4e081867119e90d466998102869f1d6c3dc830f11a90ba62da8c6a85cb102c017427fa8522a0415142638a3a4c92125c72d0e6e317a0ced1ff2b0e30c20bac4e70ac504de7d8902502ea3fca075c9bd13e205740274087858603ac4da408581921dc2021c085077a5d8cb9d840929921c1c34f824f10521da41d381730b8e092c8de80cd131e01a436586c519825b3413f800b08aa021c1ce828f05ca3fcc7a88137008502161de8aa92e761024a64869f049e20a43b4834f0f12092c8de80cd131e01a42e186cb19820ba4b66827f08aa116c131819d273a02121a7d3c5077a5d8c55480c9069e0f0c1a888f30eee34cc390821a86a30d3c554973b0812532412788290ed248142e3824b237a263c1a886c526d209fa1a8cc71252231021a7c409005d0996132811c869b0f24597434b81ba00c21a1c7490c09096e12d8c46867b0f2425e41d583aa4f8a19dc791238230ba19cc6770b62111a123c8a111fe091a199c0dd012215e40084331800e020a0e9c30b00aa1da490581d30e121494b31853e8437086c2d785b11789019e0339118865f01542938d2b2a1a270c296859282c714a4295816300b90cae3729842864f001c15a432582822e720cece1b03390c660b28cea862f2d7ca148bd2862b0484a1843138e361844198430f8dc618d2183c3090eca0154706835d06f90c1696d933901750bde4fa9310852f0d4448283c728d649148a14075839a21ac41a9405227a01d4197822508de367a14ac089052a084c636429585ee2e9c35680cf01120f6c06e82cd241230f417d888311f61c841828b6b0d2219ac1668e5306b20a5414b90891e1e57048ce83e2860b0f6c3f091392f6a2f7c1f596d5306a0bee2d7806b18d90bdeb8f80898d5a0222178d1dd0f72091a171c0dd28290b4e39780d682ff42640bf8ee6857f0afc04842c3936a0bdc26a42bf873a2f744c98372841b03d4a0d82f305e208dc26a83c080cb0194bfc879f0e82019463a874518f21c1ca0d8b29041a0f5c6e28b9f311e31ca106c74100ca31d43a28bd702e60afc3a187072f820ee49dc82d316c5019603282c30e8a2c6c383820d07861e7c1dd420d8e8a1d0410683d717be06bc5ed8b87228a23ec952980317b108363ca80028113037400840658f2a02243a1870500ca08342d885ad185e4534622420d8b161af2032c7430e0a1bdc03282e30a7d01963a282fb07ae0e743ca879f0e821d0c0328305041a26bc5a343058e0e509a17dc79f0e0e0eea171cd2b1bd102263cf870701120eea16fc3d702d5022604480ce85af15e406742d3b0fa3e62044c745035e0afc2bc83d701ee1c7417f800f0e82057c2f08745035e0afc04482c58b76034215fc7450e821d0c3838c5b18be0b0c59282bf16be5f041eb81771736623c62c42bf857e1d0c1618b2518be1c643a08c5b0e8a2f4c16283c3146e23ec45f873d18b10b163a182c3057e2c943a2879500060f2c5cd80bf02d50b0e38383db0f3e4df20f8c6130cd660c443781f1117e17ec47485cb0d450afe3a180628123037404842bb8ca6194432794cd069a53e2159c77325b61c845c9402b8b5a2542011c02b004604a465a42ad83ce000a153c689035d0a960358148821b16b408642a383e60c52137c6ad01b907b636086c904dd000600081ec80ff000403f41438002050a0e2c0010389062e000818a853f0004a9e41b9800206e20a4c001029105060008140851f00046f9428b8002204a144c00106bd09e600082ac84e300041524269800238ba132c0012501097e000899484b700046704257800251ea12ac0010f7908e6000862a821f0004087423180022de2116c00116a9004e00080128457) (q (ReplayFast.packedGroup 6 0xa1c8ce81bc82fb107420d836d064905de0808b4c829341447e7817d21fd0026004826f000e0b52099c2cf16390026004800f009e102499d8331180900261d3800f2676002419880e28013003c004800718a5002634783eb0012001c59141098a4e5434b23876f0aba09aa036c76700da08c2065c163245901a6000804a80bb14ac0ff805d00d2094425080cb046207b416340bf84de09fa043c0bf05bd01c66388c091a962f52015c02b0b763604084813280931834043402badaa0a3c2438dc500e201240a480dd1c1200ac6c041499ba616e2038d6d51b8a365c147848702ee55a417a8d808093079c2da8d81002a5b540d58e171b8a079c14784871c0619dc987941923824c2447d88f902920fac1fe884100b61e2c36f8821170e269c3b4804905e6190437980711636016603a81cd00b106aeb6a85bd1b020a3c2438dc52ad206aa06ec3c30549005606e8014864b335400a4087810e005206fc0df00290006356800084ff1ab413f402d8d5a00b2021c043002907b60f6801480231ab400842bb85760052063c6ad018d00860108014812f025c00a41438d5a050a190c4d500290c6e1ee8014862b110c00a429d8d5a0a720e2c6ad0389012e025801485f31b6c00a42f39186005200dc01b00290096012801485e326d400a42efad260052175d87100290a4614880148127024c00a42e98f1a0052173c75700290b96c24801485c71ab419442dd904e00520fec1fd00290b6e4e8801485971b8400a42c9b18a0052161d89d00290afe2158014855f0cdc00a42a3a436005213ed7d1002909debe4801484eb51dc00a42558c1e0052118c603002907be0f78014845b0bbc00a422ba4fe005210bd2e30029083692c801483e7189400a41f18c4600520f2c2eb0029074e368801483771a7400a418f8d3600520c5c67f0029062635682f282ff1ab431441758a2e00520b8c5150029058e288801482971b6400a41318daa0052096c6dd002901260248e02821317040984049826204241e18071029623ec0b1812d02e253dcbaa8b131b9201249a78ba282c7052c479912b051e04241e196d51c1250643c583eb0d2e5d4c6e4412d829623cc89588fb254a04c408483c3051e0c84096972b0c1a05c4b6a8163247250241c18bda82e30b740004163adaa48e4c57414bae360a3a0a4c523051e16bc479920524d904de27b8431096904ce2e0828f02ee04cc6e285ad01f604da099c177051e385c6e282f1110e04cc5d38db1170d04ce2d6851d0eb61c849df88f3240a234c32181212ab62f7a098c109051e05dc0988ba7170e1c640998e030292385c6e285ad1b62221c3dc82b527a62c4a0a4c28f02622e9c38c8dc52ad204de2e396d482674c2c147413182120a3c390812d056a4c2c701412d851e0f2c5988383054d04261478141078e36f206ec9d128ee020a048d403179d021e288827d0d3252ea039c5ad1a1100f62e3803d02e6025c0398091034901ce01e81e700e6037c06e90050622101418d973d0b8626d41618087041a56841648f0f20a2436c88e8abd0296267a06fd71f26560b7c0d982c281bb37240fa40918b5a16c45b08b5d24522d6a039c03d02e6025c03983eb034a00f45b580df0e3224143dc93b316b6048c5888a37228a0f0c0108b4e80e706949f08b6f169e2d8c39085bd16c255a4098406787ae074a01ec03d27c200045b78015034a2d3c01e913916224514479912b305604c201ec001002a0fac0d280df120a1ee401e8b4f0996451444183c316220ad40358012807b001c5ae40018002042417997b5021216ec01e809116b608b40278b61034a01cc2038001299e50ac17980153156537c5b184f9314e5bfc4ae88a90aea04b42ec879b02ea0be2000c5bb0212171c0278001007a024400980dd00e60fac4ae803d0b8e0b8c0488015183a33fc9c5879b00ce3f3c35c811b1a25037600083db06c1000601e8091002600540008b6301ba42b427c8b5a81bb00f40488013000202442e38cff203200c43cd84e702fe003a000c0150f3207cc5888b5d000e54941e585c10001024608480dd02660b9c00a82f3054600441a587190692610c47c88fd114a1eec6a285c1012104ce01e801501ba50cc2dd8231064e0bcc115834a817b139c289850f0cc20b2a053c2af231e5b32039c6a700ca03743d1403d81ba00f40a480150b8202f414980650b76171c35386553002505c1f5839d00e600c4a158cdf299e04cca6f8abd159e371409b4073873a02f41498295009e029c06b828f00e6018a053c10f0e32610c05388f918ae2f5c5cf883d153d029e38c984311f223cc90280a702c609da053cbd3014e2f520b1c8a50e321ccc0f889b31b7100f60a480150b8202f41498089007a00c416783492a4a5054199839d2aca2c6a0a4c0152e3e01942fe85c1017a0a4c2e39801080e159c0448091007a013c01882cf06922a3c58d400b8e0e002a085c5ad0215024e24a8092822b0524192410387c2058a079c66d042d032638c818a808750a402140238e96008a056c3ff0311024e33f842c807b019412a4015989a00f46088015015a0f5c0b84015807a063c0818c95174a304439082e3012631dc47d88f911fa1eec07983db165e032400a8b6902130374a19401590424a945ee82ff020604242d68721141202b411e8cb7022a320437c9405143e) (ReplayFast.packedGroup 6 0xc049f981a523ce5334166808c8067018c98a80d0803716ec06885c100c606bc007811d03da033a00cc1bf0032006c007401980323102010c225167d006e00d8c03007a30cc0ae8033022a008461a810f02ed00f600c85bb188100ce20080218032310400d8c030b7630d4619810f00662d6cc5088f3004100ce00c8c410b76043c619801b180630d43b2810d16420954245923f113e23f4010d71b186d006e00c801b188200cc2dd97cd021e2e5c61a80bf187a008409085c11861006e61a801b0067006462085bb1865006e5ad801b01da2c8200dc6790066006c1fc8bce806719e42d6801b00664f4c38c8c3c806723e4444883d003231040328bcf187a1ccc6d88c31005e380c5cb98c913060512017c05507ae0c2c082401b8b5a00641a38c410b8230f4618871901464d3200cc1bf00321da400d804f005e00f442a803316422d6cb858b9707ae30bc1978709021e30cc1018926807b0064a148033805e00640df8087006600f4479912b00360244027403d935607ca017c0ed0031008601993bf28962c5200dc02f0032006c01e89050f7200bc00c80430f12079c023802101bd011e0df848700a500f600c8047080a0fac0178043007a35648fb8be480a706fc0198a371641011e0df801922724f84019802f008600f434b8b971356170c390935f186100be00c804701321e2499d802e808f06fc347804707d630cc02998ac808f006404c81bf024e19ac347913927c200ccab38737008d026602780bb025206fc093866b01322f3c06e970c813306fc0938019062202dc9988855013104a600c82090175049e200843e8177013c0df868f186602ec5e780b716b621549fb80538676014c48240bb837e30dc38f804f0966252448281fb00a71ee402940b7a8520062017c02f04261024171961b006102660df80331461014e00381bf0cd60064076803303e500660df8c03187a1c6400c83f7009e011c61a83f7009e06fcab48a48808f170c6184019837e300c00c8297068e049c0238baf174e2ecca128909120e4a9445f88a5013215fc5d88671160a166499980b7268a014c4214099808e06fc6018297024e2ecc5d39425120e229405d8bb0808f30bc00c8055037e300c14b809918620d1c3c4870903ce35bc09580471b1604a4afb9398824f06fc6018019052e02646188789185e049c38481e71c460d54095c17302562dea093c099186206fc6018297037e16d42e18bad043614240274099985e06fc6018297186a0264243956905ea2eb204cc0190a8e06fc60187370f1e241456e8c35120e229461e8719171e55a41bf8ceb07c207dc59c4019979e300c00c8c3c8103079c0278163092a0c6c0ee4033972e1f640df402784ae53dcbaa942f02d600042e3990d040e0784c35802b073a067c169818f28fa088401980f70382020404c95c12c8a009c2e08ab28133013c04c825d024d026602781f11daa06047c94081829a07e43a7964f14a2098414d8e7e8067095c0b5942f2eaa0e7401585c7009e0a9c11083f900660004169818f0b7651f42438a3501022e6401380990b825112040c04f0b5a50bcbaa80330002063c1e58b311646009c04c811910be20ec3dc8084804f03a441795d92c8a06d4329818b004e02041df84411499026610585828067013c9e180332bb20262110cb4f034a0f2c588402d80024cec076802d038a36a4008420f8eca1aa42f141ff83ce04c20fecc0b10fa2d8a0f9c4870ee5075604a8002829701542a140b583aa177203bc25509da0832034c5c10e8a1a9c3b2849500d2058c118818b05960b7413e843d2b820bac48181fd03e6052c05a83d5086e01da0f9d4e91a5d07c67ee856f1fa507b60ae851d0e620c0c10e811b07de0cb441d888706ad0766bfd8b9c8393033c63c8c6d0b5a171c0278001039205740d581768393000460941ab822a001c62741978d1a17840ae866d091a13e46a7889d10f622dc1ac986f31265c74359824104861854aa34161890e1dd2093cfe51f420604770405183e607c40284115878e045208bcb470a7a15cc213939e81db5c7c05f40e5808600f205fc0bf0035030639982ff1b660d3c47140bf800202fc99883112da902fe05f8487056a03040f683db01ca00041ed82492e7a5a7c54040e5987a0becc1a8bde818302fc24383db03da0dac48287b9308601ac0e440bf817e000408340bf856a06fc1ed82b50426045c33680bf22720fac060820f0561030630b81d8817f44e41ed82b50426045c1f59867017e16ac07240bf8d1e0f6c15a81ff0426045c39683eb237e242445b971d10f619b427c82b10c3e000499d8143049212dc09380c12e7a02fa060c68f0e5a46fc48388a5107a187c38e83a704b20f4442c9331034a06dc0d782fd018203b2093c3eb0d1e0f6c12c82932d3e4f14027839d228e068c57f81b7070d045e000812702c2065c63c868f091a16ac33684f92696045c62f887b116e624ca95971d013618341668295127e06ac1db8221057a4f3a0ffc0f7174e000415a83db03da01ac10d8d7d11e644ac1b58baa83db0fac89c41c9856a043a0dec42f030d03265d082b5019209bc08a8002819319a45d38617019202c41e181ed268a17bc21781c9099e14dc27a82cd079e232c3dc81bc83db0f0c334886b11f206f63b980f682cf1c6438e816680430f5c01041aba7de)))) (q (q (ReplayFast.packedGroup 6 0x19ac0068c09000e037415988f3225660ac2dd8c16801b00340168c0b011a006c1378071056a01cc34780610cd602642e1804f01125a54a148010811309bc03882b500360f0cb4f81890112088401883ff2a460b3cb818b2a8133023400d848700e20ad4039868f005a19ac6e982d32acd0236003802d188d01ce000802d18f90186000802d00e2006c0918b2918fa315c3479555188e241400387b9228a2e7a016c071003601840278073024600b4a148037237a263c355824f2e7620a4204849502fe08a46bc800b017a170c053407380c2013c006801b0162171c60b95690541018600d85ad001a018431f868f00e602dc60b88f3240a234c155407380c21a3c00d8001005a50a4b6a4061803616b40308073005a000499d942902e6093c828990d2656055c01590da80e7018400d85ad00e202dc24a88fd0f76176427a9367016e23cc8958173001a01cc1408c1680e70034030801b0b5a02dc47e87bb0bb213d40b98073000e3012039cb1d171a095c07e8073321a07a483381cd181901ce03884950131018600d800d00e2067c04684f50ba2018405b849511e644ac0398c1701333014003936704ae03f408f89c880c305cc00d85ad0b2e01c43b48001005a4cec32680c90b9223cc895807318a62cd40038bab223a0f2c030814280e716b4260817900e502360b9801b0b2e19ac04680010b92032447d88b70d661834a0482b6811b026424781a30342006c2d6866b016e23ec47e88b70f761acc35b85d308ea088c00689bd1372006c2d68071094e30146f28007011a2e341498c0d0df22672058c0b1003502de006801b0b5a02da04cc1a30342006c2d680e70132174c45491dd0f720cac2cf40e7819200042cb8173003617242d6866b11f623cc45b920522561acc2d1860d02f250240398d028193006c2d6971b30860a746244099803616b40068099016f610c058c29d1809026600689bd1372006c2d6866b11f623cc45b92050d661adc46984750446301c0d48892812301c40648b12801b00341d380910b2e171c99d83310516006c04a8c5301f62dc2048c00d0b8e01c424a83a70b2e006c33580910b5a0a2c9b38c7d000e032427a868f022a352c268855917ae2d8c2db95de812300342e3933b00e2006c335809118fa311c00380c91cae13443268b62812300342e3933b074e02642e3801b0122170c621913b0e3e312204cc071003634a404640918036314c0038052801b01c424a85970036013c0ae8091000e0a2c2608099001a04346298b5d041e2c8a04cc091000e311a048c04f00360e9c08a8047173e01c424a801b009e011c180872102ba0e9c038889903fa0cf463e820f165101c600d801900e2000407380070162024404c81150b8e2e7c027815d1631026604880710002302a048c019003602c42d780e7000e01c400080b705da08bc5c68091110609642e38098816f006c00c80b10b5e039c0038071000204545a688f3240a364c00740b18162319403885c7009e006c05880e7042a1c8400380011812249400c85b109d22d8405b8bd504de239a05bd31111e6457c47d88b710f613e42d8866b07de4ef418683ad0c82191cb8e82f7016e12e2073c0b1188a01c400c801b188e170427c8ac32dfd037e01581f480e3006c06f8071016200640898c45042a2c9c6368a2918cd037e038801b18a62cd40038bab193228a464340718162006400d866b01da01c46388c53182e16bc003811517561c843bc88f3240a037c631931518f9037e03880b118e2314c07680070036305c08a80190b5e2eac390866b0ef223cc902915f0b8602fe60b8b37009d01c607680b1003619ac05f80df173a302403884d116c209140738a43009d039e00d866b250623cc89588fb116e13445b0868f2486065206fc01b0226006205fc01b016200640038113188902ee6079409180d02c605880b985ea16ec62940b7844663da058c2f50076006462385b5188603c4627401b81c602c43c48001003609bc0678007066203dc38e81d7043e185c05b81af00561ccc0de8218816f033c058800104de001c07b811d11ce06942e08063016e013c12982c4816f171c058c0cf020e038c00380f70e3a035cc168909254a22dc05b952b0032075c10f80b0816f02e42a380cf0c1a184c05b815e8173035c03180cf020e15e405c81d6816f502403140b1800e03dc2f69405085e061c0e0408d81620f0c0468090816316b400380910192220c479912b005a02c40a18053305662b412f85c3009902c62d6800701220324441802d0b2e072413781210006170412f408d8d0e02c425385ad016e52ec0b985c72676023205bc5ad169a23cc89588fb116e024412c8007005a19ac2cb804f008e2d6434893f7013200640588687297613d43598c0d0c2e072402940998d2223f43dd88f3240a23ec45b887b0cd616b42cb84f9097647fcb7680f32e3a5bfc2ec86b301d656f41688d668123001c01685ad01fa095c0c481430b8e013c0238b5902664252016c5ad005902362738aba80a70a7c2d68c87147a23cc9028c1722be28fc0278bab193205ec2e18c62808f05742d68101046500f691c815e8037041c2dd801b0b8e013c2e080190cda035c01e8411034a0344019811d0d22039a01ec0190b82006c2e380d701a2013c019811d113a22840cb80e3116e49240af800701ee) (q (ReplayFast.packedGroup 6 0x19dc2dd810f001617042e389eb18aa317c5af804f0e324eccc5388fb11f223cc4548821240a62840ce9313180e056c28d86f301da01942fe8b251736009c11e8cb700ea3162023c045001600042dd85c704ea0b74027842f0b82315462c8b250b5a1be40868b9b0096301a022c0470017002c00080611826012400c85bb18da033c2e38275008901860248019001600042dd8c6d019e1d94076804b16622e9c0138247104608c413e8c83047605b2024c00b019e16ec6369315113e23f4b8d8c82808b2cc4086804e8017002c022988a801f16c40e7400b8e3601142bc87310b760344338800b0032043c9d98a0f11f218343088889114a31a45c797bd06fe1124007400b808a16ec06886710e3615e439880490c1a1a8c47187b90ee601840054049808a16ec2bc806b18d20124bde40618002012c2dd806080d700042dd80d100d60c12024c045004216ec06886710e3615e4398844900921a8c47488e311c24a943dc887f268a1dcc2a6842f0016146c0a54049808a00042dd80d10ce21c6c2bc873100921d6447187b90ee601ae005804b00c309d44db40498042000402285bb01a219c438d837f0092221c3dc87730786002c025827b136e2a4c055400b81a2002c49280ed181101261bf84490af21cc4007c54d0aa6146c0078119008a16ec06886710af2151c0b9811b01b60a342ee86bb16c2076403540458af21cc402285ad00925c6c47d88f911fa4a9444488a50f760d142f993ad028d01260228719261600642d6851d0af21cc400089fb00922f640608ba1009630340f68303069e221c45488e3028d01260228719261600642d685790e6200041a3834511fa09d404240458b8e011402785790e62151c00081af00fe4eb40f68263110e047400c883301da012c0e0802701ee25640eb40458a3a15e43988547004200042dd801b00c2070402280330032062c0b180692976075c916811d015e10bc21e820101ee03146a140458002151c2bc80610382063c00d97d30e8a013c39880210eca226c4508889114a492490f8119008a0474097804901ee0fcc2ee830700ba0692022c021016a1aec07b837f0089012600081c1031e006cbe98745009e00843b283a7025e03dc2ee830700ba0122030c0010b76006c1a3804f0eca0364076807700e601aa010c02101c5011e2e080628043311c2e085c71586327c02380ed000216ec403804f189e30144f089e518861c6403881ed02f64c2c1f08021003209dc5ae40478b76311402380010b82018403d8019009616ec4038161189e310c0908b9880f7313c9868c4280c3327c000804700ca009c02585fd0a360064989889f11fa4ecc62740478b8e013c2dd8095188a011c60240278786009a022c71d0eb100de20e841b01fa01140f18d6c801b133c006402d8c9e195c098401b8826013c1a38411080e16ec1f5802d006e006c030806b00e603445ce8b612e0219c4633407380e2018c07b8253034901c608a810a80d707ac08e8c09171a301c0b385ad0242147439880a302c20c3c4758879063e1d62030c5bb080e104c2088347006e006c01683eb01b2012408e8c09163a301c38c85ad034e4f4a024c5bb006e013c030806b00c607040d280490e36075a024c23f068e071c0db804f02ba1d143b2873f0a360c7400085bb0042043c0c580d3078628e42a2881b11c218dc0248bf480431cc4c5088a711c2174c2eb875917ea11cc010406b868e043438c85ad164a028c47e808480c31d143b2873f0a360c242dd80d1164e315438c873115ba221c471854d0a9e1d645fa844902320dfc306834114be0de201bc04f019e31b45b58c1318f216b4c5088f326e2320a016c04f006e033c6368c1318f20434598802d008d00de027801b0af2301c62a8063021a042c592802d81b2045200dc04f0002302c63280d716c6315c1298b9f01b209a4a09810f04160aba008cbdf17a615e45eb400d9b320062005ca3501a100264ea80d0800f31c42d681068003006c0388011000200b4003800900161264914806b0532262c1e183eb081228c40e2400b802200b4003800900020034038801b0cd631c4593868f00c22f5439c8a35173a1c848a2935d11f610a495280372e7620a46338d3f280a31a430686a5001500260b9800927c10186008800d005a50a4030400784de001c008800100e2006c0398499245201ac14c898b07860fac5188c5280e7001c027802d00220004006801b18e22c9c5ce80c7228a23cc89584b328522f52003c011001a001c1048c44805b03b4008c0730b7a006c008802d0112096403d804f07ee023c046800707c2311c0018c490356228c6d4408f80360044521802c811b02445cc408980f60cc4591801b005a01ec198868f002219ac1e49695189d00b6016807100e6326404493872e5213d4217808d16de1a446b08c86811b01c403980890ece1932044c02d00f60cc4629407b805a4cea039c02d001a31c43478011003619ac6368073078e5a52039c00d18da006c10a807311f60a2c6be4073801a00b44ab8b9d061231c4636801b0d1e004433588b700e626dcb4a4073801a31b4038801b0cd60f846338cdb148a24dc03d88b4805b00342dd89f1002201c400d866b005a085494184950b8e013c63397fb011e2d841078b2680c309bc063402d8b7600346224011980a003460482d90036) (ReplayFast.packedGroup 6 0x23cc895942511f621ecb4a86933012002400a8347073a021c05d401580020a8c00c85b107d61c6400a8031025a13d4013979101c25ec44de8965005b269c43a8a02802b000411a8abd01f205c449e8149185900261d38943009e170c5af8283003d001638c8335161e238c31995528007008400180050b860022002c0b7000a0342005c001002900160008005016e002c00a810e8017000406780490e5a013c0028e530a12047407682db0382006433d848d1b560694a1480de80130b5c0314003800a03dc05b8009009e0124010805d0006156c2ae855f019e13340d7802d0032002c0eb402d800206ec10b82a302c61254049876d046e13cc0ed87008017177c02480cf0e5a0344494848d0ce60474076870b0382100c6d581a480070084001800102ea002c55e40038002002405b805d0042000c2b68e4f012608e488e4003801202dc02e8003009e0084bec84e71579000e00481b5029a45a4c86800501ee013c05b8049000643f413c8289050a1d2c059400b800206ec03e817501ea03a40779115042e2bec6ca8018800700048b4990b21ae3dbc191800302ca447413e811703f5002604480010a8e002400c800b01c602b416d80908017000405b85470012006424a816300921cdc0688c010a3a222c2a6844900e20aba004c0b70092008400480b701a200040248021262a227c48585ab195a00f434b81a501ca16dc0484005816e012400282df001600b40198091013203342db80350032043c03180d1195a1a4c0af40358002062c0b1809c806700b40058005006a00cc2c5825b21fa413c0cd81992006030c7854033806a02dc0108049005a092c3c7890523ba002c0568033003100d605b8021009200b4125878f120a4774005800505be01ec01a8019037227540c9806d035900d6000818b042e058c24a82af00820a4c06682a91b7635bc6a680351b4100b62e1800b8002001416f8049009e09e405b802100ba00b400580190316085c0b1849500a2047403c850906121d2c14585cf1c8617a2028cdbb00ee40da016c0b701a1002e00282df0092013c13c80b1120a477405a8020800b0004002804f00920144032815310ee09e40aa80b70546067c02a802100ba02c448587bb001613d42ec939903f5002e0008005016e017402880650586013c024815310ee09e40a68155321a0c8401682e7019e29fc02f800b0e96019a032c0012a26230409640058002014415180b70042034411c8049033e170c0318005019d01460008049004201940d981b100a2075c0af80cf062602262e1806280cb000405b80d100920084027808907d6300444f806502c60b0400c8877016b364c08e4089809e02dc0688089009209e41ff9437034902269f080b51ff10196032814d0019019600081b5118203a411582f900ba193c2b58565011100360a9887700ce019418483191ada5df4b7c800c816f0bd407140b582ba0472058c0492806012491c878f27ee509409c8737040902b600085bd092a058c16e82af054610ec2db965d00e1027624a9459083101d604c930900ea4c2c57b8721028101d603a8c070096097c2558b5e806f027404a400b801600da003c00b000d02ae00580be80a7002c02940a7801607fa040c00b0101027e005817c8133002c132409780160ab204ac00b18e1022e005808a803f002c00f40918016027a00bc00b002d023e0058df6811b002c139405b8016016a044c00b07cd0216005831480ff002c14f4079801601e203dc00b04e101de005880880eb002c5a84073801620da038c00b1af501b600581d080d7002c0f3406980162882033c00b08350196005841c80c3002c64c405d80161722025c00b18c501260058106808f002c5d5404580162cd2021c00b190d00fe0058c528077002c5b740218016000401d809702e617240058c470076319463e800101ae00fc63c94252382006448287b9004231cc96d83c304ee09a403382d2807f002c63e8001007e302c1fb8096807f002c010800100861034027403b80160194027840d01ae00ec5cf872100420374022942918160c040058c7d01ae00fc63c4045801600ec06e8065009e31f406b800117ae0114109806d13562d5c63c404580162f5c01d8b9f18fa035c6a58c0a807700040308c4700160422010c00b0042019401d8b9f0212311a01dc00b16c631f4032804f008a315c05689050f7221341ff80d7004200049fc8c0b042601b43b78b2900764f32022c5b50043002c0f3800101ae025c6328c7d16c64fdc8e082af0031006e0b2827c8017002c63c804700d6012439885470016008400085bb008a2f5c06b8b9f18ca006c38c851d26160064034827505ba302c594813d18e5011600585bb18ca01ac0278049001607b460580450e32012428e8047001603b45948b9f026a002cc2b40478016035c38c806b0092151c00580210002063c3b2804726160064025807117ae1d1400d80d90bba0c1cc07805d04fa04fc118407180021c64024806b009e011c985801900961cc4005821d181501ae0058065800201860b980968093002cc2c404780166042022c00b01ad009e2d888f52765002e00585bb008a0124149804701da1704be68027164a315462f8b9b048e20e418b895918b1011e02485c7009e011c00c8045001616ec17685c118aa317c6c991ad2765012602280470032))) (q (ReplayFast.packedGroup 5 0x260cf800507861cb400187190042003c0088e571d464d8c2ec85d7200a3dcc23885750af215fc07f81110fc621b493b800b003219dc98884fb169623cc89592390f16114c34b910f0a0a0022005c001055e09d400582db015208c40ea8055049a0ae2008c0010b5a16c400c818b092a0abc13a82db052226da007c09b000a0f0c0b740058002025c39680030042001431986770f16006448382a302c6229430686a30aea006c55e40058002025c001802130125a543498005033e059413e80190b620ce47b98ea3200a15f42bc857f294e1f8c436927708a65254887800989de3c3a002c001000a000c01087190ee623cc895942507d623e44529809001218345fa800f16be0abc2da8b650026170c1ad804f009a10bc02d831108b2008c00e400f80021c643b988f9114a18345fa88f3225650941f596950d266024007804f01ca033410680830066170c00f400f80021cb438c877311f2229430686a30aea2fd4479912b284a23ec43d96950d2660240b9894316ae003c00c818b042e032c1c681e5014a023c603812502b1003e30686a30aea2af400085b10c1a1a8c2bf857d0e3213d40e980272f2200c40d197b1005a26f2004c001000a000c01087190ee623cc895942507d623e444496950d26602439682a3003216c4004804f02920464008800f0aea00a2007c00100061c64010877311e644ac4a182a3003250941f588f9114a5a5434981bb12be003c27a80a7002a00ac0438840802b000415d9429181d004600081bb16ce016ca04834316be112417040098002000c01082a3003216c438c877311e644aca1283eb11f2229447d887b30121cb400482cd025a0b2427a8d41004e003cbc8896501c227a42be97b080130004001980901ca0a8c00c87190ee623cc89594252d2a1a4c00a8009181e5024a6685bd002e04ec00f40098002000c0108015019a015c04b98090e321dcc479912b284a001400480e501060c7415180190b6223f43dd88f9114a23ec410887b2d2a1a4c31f86410e5a01b40198b1b13462f6c65b833f2812023400f8011026e072c5c7833913d257d2019c1c30b6e16f462d956918d1005600080210006025cc0487190ee623cc8959425000a00240728083054600641f588fb10425a5434986411a1a0c248dd8b1116ce2d7c133874905de15e404d91911bd617c46ca800e801300041518019037603b415f82e507c209b402682e90b8601d401b40058006008438c877311f2229404b837f000a2e3c30680090002000c01082a3003216c40dd8165010a05cc0c8818d176d002601080030e321dcc47c88a506fe257c2bf857d0aea0014306872d171e) (q (ReplayFast.packedGroup 4 0x31b403080010032470498492390f16322c34b8b6b000e317cab4871f1905001e03085c32406013c2128bde80030004151860d05ba08446414005800a02e4002800b01da0114004834700061c640108095000e4f4c47e800d0146012a006c005001603b402280030e32008400393d311e6481447d882111f2025433c80690012170c3a5804f001a006401791ff24da011c0ad86f3079650a401d8043047a0162006c001001603b43b4818b042e1254165806f30d60202005c001000a06ec00180210016020c007821705ca1834006871900324c4447c88a517ea23cc8af92050b6201fc02580ab0b6a0252006c0030042002c00285bd0019003e0008005001601fc00180210106025c13682e9001b014c04a400b8002015400480050016395c00680971386022c116802503be09d401f810301410036005800f1ee640140068011031a013a008c00103f23c3c0b9818506f6053c87f82f1013d0036802831d00120d1c7e7978d02e625cc0c180e92c8a139c87f81b522d20034014400f801600840048347063a0f840b4816520a23dcc80285910fc649dc3f780391f9e003ca5c8b8b01aa3c3a007c001042e0a8c0b18495015e07bc0a88abc8017000400281bb000600842d685b1012a006424f818b044e0aba004c073000b001400483c302d5) (ReplayFast.packedGroup 0 0x1ac00082f5000a313a000c0050006008400085ad18d9000600280030042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37992 : (runProg 6 (evenMask 217) (s37992,get4 s37992 0) p37992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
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
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h42 h64 h74 h77 h78 h96 h103 h110 h111 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37992 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,(R (R Z7387 u64 64) u77 77),(R u1 Z4 1)⟩,⟨Z956,(R (R Z4450 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1574 u32 32),(R Z5506 u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2649,Z6526,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z172 68),Z3694,Z7603,(R u68 Z172 68)⟩,⟨Z1119,(R Z4656 u112 112),Z1119,Z1119⟩,⟨(R u68 Z1859 68),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2783 117),Z6821,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3880,(R Z7796 u64 64),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),(R Z5041 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2050,(R Z5866 u124 124),Z2050,Z2050⟩,⟨(R u121 Z2935 121),(R Z7015 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z716,(R (R Z4261 u32 32) u96 96),Z716,Z716⟩,⟨Z1397,Z5290,Z1397,Z1397⟩,⟨(R Z2264 u42 42),Z6206,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3206,(R Z7186 u77 77),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,Z7438,(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z4467 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1659,(R Z5547 u42 42),Z1659,Z1659⟩,⟨Z2684,(R Z6598 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R Z253 u14 14),Z3741,(R Z7663 u110 110),(R Z253 u14 14)⟩,⟨Z1146,(R Z4698 u124 124),Z1146,Z1146⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5665 u42 42) u112 112),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2843 117),(R Z6877 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z517,Z4088,(R (R Z7851 u64 64) u110 110),Z517⟩,⟨Z1299,(R (R Z5115 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u57 Z2100 57),Z6006,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2953 57),(R (R Z7062 u74 74) u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z765,Z4314,Z765,Z765⟩,⟨(R Z1444 u124 124),(R (R (R Z5346 u32 32) u96 96) u114 114),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2318 u47 47),(R (R Z6292 u64 64) u77 77),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u111 Z3257 111),Z7227,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨Z88,Z3581,Z7468,Z88⟩,⟨(R u53 Z1038 53),Z4512,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1761 u114 114),(R (R Z5597 u32 32) u96 96),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2729 53),(R Z6670 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z306 u39 39),Z3801,(R Z7696 u64 64),(R Z306 u39 39)⟩,⟨Z1176,(R (R Z4966 u32 32) u96 96),Z1176,Z1176⟩,⟨Z1954,(R (R Z5761 u42 42) u112 112),Z1954,Z1954⟩,⟨Z2894,(R Z6917 u77 77),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4140 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1338 u74 74),(R (R Z5150 u42 42) u112 112),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2186 u74 74),Z6074,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 Z3036 121),(R (R Z7106 u64 64) u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4374,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1499 u77 77),(R Z5380 u42 42),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u111 (R u103 Z2444 103) 111),Z6358,(R u111 (R u103 Z2444 103) 111),(R u111 (R u103 Z2444 103) 111)⟩,⟨Z3352,Z7278,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3620,(R Z7511 u64 64),(R u4 Z155 4)⟩,⟨Z1090,Z4606,Z1090,Z1090⟩,⟨Z1818,(R (R Z5623 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u117 Z2750 117),(R Z6730 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3858,(R Z7747 u64 64),(R u4 Z351 4)⟩,⟨(R Z1208 u32 32),(R Z4995 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2009 103),(R (R Z5786 u42 42) u124 124),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2914 57),Z6971,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4200,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1373,(R (R Z5239 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2224,(R Z6138 u74 74),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7153 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z911,(R (R (R Z4429 u32 32) u42 42) u96 96),Z911,Z911⟩,⟨(R u78 Z1543 78),(R (R Z5441 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6442,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3390,(R (R Z7319 u64 64) u77 77),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3475,Z7405,(R u1 Z9 1)⟩,⟨Z966,(R (R Z4455 u32 32) u96 96),Z966,Z966⟩,⟨Z1593,(R (R Z5513 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2663,(R Z6532 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z176 1),Z3719,(R (R Z7629 u64 64) u110 110),(R u1 Z176 1)⟩,⟨Z1124,(R Z4666 u112 112),Z1124,Z1124⟩,⟨(R u68 Z1864 68),(R (R Z5643 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2805 u114 114),(R Z6828 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R Z7817 u64 64),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5049,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2054 u39 39),Z5954,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z2939 121),(R Z7027 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z736,Z4266,Z736,Z736⟩,⟨Z1409,(R Z5317 u42 42),Z1409,Z1409⟩,⟨Z2272,Z6226,Z2272,Z2272⟩,⟨Z3211,Z7193,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7448,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z4484,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1692 65),Z5562,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6610,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3759,Z7671,(R u78 Z263 78)⟩,⟨Z1157,Z4716,Z1157,Z1157⟩,⟨Z1928,(R Z5670 u42 42),Z1928,Z1928⟩,⟨(R u117 Z2847 117),(R Z6899 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z535,Z4104,Z535,Z535⟩,⟨Z1310,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1310,Z1310⟩,⟨(R u121 Z2117 121),(R Z6028 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2982 121),(R Z7070 u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z4320 u32 32) u96 96),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1450,(R (R Z5350 u32 32) u96 96),Z1450,Z1450⟩,⟨(R (R Z2346 u77 77) u110 110),Z6306,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7237 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3586,Z7477,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4564 u42 42) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,(R (R (R (R Z5611 u32 32) u42 42) u96 96) u114 114),Z1765,Z1765⟩,⟨(R u53 Z2736 53),(R Z6675 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u103 Z322 103),Z3826,Z7710,(R u103 Z322 103)⟩,⟨Z1180,(R (R (R Z4981 u32 32) u42 42) u96 96),Z1180,Z1180⟩,⟨Z1966,(R (R Z5765 u42 42) u124 124),Z1966,Z1966⟩,⟨Z2900,(R (R Z6931 u64 64) u77 77),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z564 4),Z4154,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1344,(R Z5155 u42 42),Z1344,Z1344⟩,⟨Z2193,Z6094,Z2193,Z2193⟩,⟨(R u121 Z3040 121),(R (R Z7114 u74 74) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z864,Z4386,Z864,Z864⟩,⟨Z1509,(R Z5407 u114 114),Z1509,Z1509⟩,⟨(R (R u111 Z2450 111) u112 112),Z6378,(R (R u111 Z2450 111) u112 112),(R (R u111 Z2450 111) u112 112)⟩,⟨Z3359,Z7285,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3637,(R Z7530 u64 64),(R u68 Z160 68)⟩,⟨Z1101,(R Z4626 u114 114),Z1101,Z1101⟩,⟨(R u4 Z1828 4),(R (R Z5627 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),(R (R Z6744 u74 74) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3862,(R Z7758 u64 64),(R u68 Z365 68)⟩,⟨Z1215,(R Z5013 u42 42),Z1215,Z1215⟩,⟨(R u103 Z2013 103),(R Z5814 u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2920 57),Z6980,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110),(R Z4214 u42 42),(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110)⟩,⟨Z1379,(R (R Z5243 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2230,(R (R Z6154 u74 74) u110 110),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7161 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z4434 u32 32) u96 96),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1548 u96 96),(R (R Z5466 u42 42) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2574,Z6466,Z2574,Z2574⟩,⟨Z3417,(R Z7337 u77 77),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z7417,(R u1 Z14 1)⟩,⟨Z970,(R (R (R Z4459 u32 32) u96 96) u124 124),Z970,Z970⟩,⟨Z1597,(R (R Z5517 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2668,Z6550,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3727,(R Z7642 u64 64),(R u65 Z207 65)⟩,⟨Z1128,(R Z4678 u114 114),Z1128,Z1128⟩,⟨(R u53 Z1891 53),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2810 53),Z6843,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4062,(R Z7832 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1274 121),(R (R Z5060 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u103 Z2059 103),Z5970,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2943 121),(R Z7036 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4286 u112 112),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1418,Z5331,Z1418,Z1418⟩,⟨(R Z2292 u124 124),(R Z6246 u77 77),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7201 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7456,Z35⟩,⟨(R u68 Z1010 68),Z4494,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1724,(R (R Z5589 u32 32) u96 96),Z1724,Z1724⟩,⟨(R (R Z2718 u114 114) u124 124),Z6630,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z274 78),Z3763,(R Z7677 u64 64),(R u78 Z274 78)⟩,⟨Z1162,(R (R Z4908 u32 32) u96 96),Z1162,Z1162⟩,⟨Z1939,Z5704,Z1939,Z1939⟩,⟨Z2878,Z6903,Z2878,Z2878⟩⟩,⟨⟨Z543,Z4118,Z543,Z543⟩,⟨Z1315,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1315,Z1315⟩,⟨(R u121 Z2125 121),Z6042,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),(R (R Z7081 u64 64) u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4348 u114 114),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1472,(R Z5357 u114 114),Z1472,Z1472⟩,⟨Z2362,Z6326,Z2362,Z2362⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7247 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3594,(R (R Z7485 u64 64) u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4576 u42 42),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1789,(R (R (R Z5615 u32 32) u42 42) u96 96),Z1789,Z1789⟩,⟨(R u117 Z2740 117),(R Z6694 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3830,(R Z7719 u110 110),Z334⟩,⟨Z1189,(R (R (R Z4985 u32 32) u96 96) u114 114),Z1189,Z1189⟩,⟨Z1973,(R (R Z5770 u42 42) u112 112),Z1973,Z1973⟩,⟨Z2904,(R Z6942 u110 110),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z581 68),Z4170,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1353,Z5199,Z1353,Z1353⟩,⟨Z2213,(R (R Z6106 u74 74) u77 77),Z2213,Z2213⟩,⟨Z3068,(R (R Z7127 u64 64) u74 74),Z3068,Z3068⟩⟩,⟨⟨Z887,(R Z4394 u112 112),Z887,Z887⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R Z5433 u32 32) u42 42) u96 96),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2472,(R Z6398 u64 64),Z2472,Z2472⟩,⟨Z3376,(R Z7292 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3645,(R (R Z7563 u64 64) u110 110),(R u68 Z164 68)⟩,⟨Z1108,Z4636,Z1108,Z1108⟩,⟨(R u4 Z1836 4),(R (R Z5631 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),(R Z6763 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R Z7768 u64 64),(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),(R Z5019 u42 42),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 (R u103 Z2023 103) 111),Z5837,(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,⟨(R u57 Z2927 57),Z6987,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4228 u112 112),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1387,(R Z5248 u42 42),Z1387,Z1387⟩,⟨Z2235,(R Z6170 u77 77),Z2235,Z2235⟩,⟨(R Z3179 u64 64),(R (R Z7168 u74 74) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z935,(R (R Z4439 u32 32) u96 96),Z935,Z935⟩,⟨Z1566,(R Z5478 u124 124),Z1566,Z1566⟩,⟨Z2584,Z6486,Z2584,Z2584⟩,⟨Z3424,(R Z7351 u77 77),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z7430 u110 110),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R (R Z4463 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1601 u96 96),(R Z5522 u42 42),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2678,(R Z6568 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R Z225 u77 77),Z3735,(R Z7656 u110 110),(R Z225 u77 77)⟩,⟨Z1134,(R (R Z4684 u114 114) u124 124),Z1134,Z1134⟩,⟨(R u117 Z1905 117),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2833 117),Z6867,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z493,(R (R Z4070 u32 32) u96 96),(R (R Z7839 u64 64) u110 110),Z493⟩,⟨(R u121 Z1280 121),Z5083,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2082 u112 112),Z5986,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2947 57),(R Z7051 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u111 Z750 111),Z4300,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1423,(R (R (R Z5342 u32 32) u42 42) u96 96),Z1423,Z1423⟩,⟨Z2300,(R Z6270 u77 77),Z2300,Z2300⟩,⟨Z3246,Z7218,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3570,Z7461,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4502 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1738 u42 42),(R (R Z5593 u32 32) u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2725 53),(R Z6650 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z295,Z3780,(R Z7687 u64 64),Z295⟩,⟨Z1167,(R (R Z4939 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1948,(R (R Z5755 u42 42) u114 114),Z1948,Z1948⟩,⟨(R Z2884 u64 64),Z6911,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4134,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,Z5130,Z1329,Z1329⟩,⟨Z2176,Z6058,Z2176,Z2176⟩,⟨(R u57 Z3012 57),(R Z7093 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4369 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1495,(R Z5374 u42 42),Z1495,Z1495⟩,⟨(R u111 Z2440 111),(R Z6346 u64 64),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3331,Z7263,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3602,Z7502,(R u4 Z149 4)⟩,⟨Z1076,Z4590,Z1076,Z1076⟩,⟨(R u103 Z1802 103),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2744 117),(R Z6710 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3839,(R Z7728 u110 110),(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),(R (R Z4989 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2004 103),(R (R (R Z5776 u42 42) u114 114) u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2908,Z6957,Z2908,Z2908⟩⟩,⟨⟨(R Z595 u74 74),Z4182,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1365,(R (R Z5222 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2219,(R Z6122 u74 74),Z2219,Z2219⟩,⟨(R Z3075 u64 64),(R (R Z7141 u74 74) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z891,Z4408,Z891,Z891⟩,⟨Z1533,(R (R (R Z5437 u32 32) u96 96) u114 114),Z1533,Z1533⟩,⟨(R (R Z2478 u47 47) u64 64),Z6422,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3384,(R Z7298 u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3661,(R Z7577 u64 64),(R u68 Z168 68)⟩,⟨Z1115,Z4648,Z1115,Z1115⟩,⟨(R u68 Z1851 68),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),Z6795,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3876,(R Z7786 u64 64),(R u68 Z379 68)⟩,⟨(R Z1233 u96 96),Z5034,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2044,(R Z5843 u112 112),Z2044,Z2044⟩,⟨(R u121 Z2931 121),Z7003,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z708,Z4240,Z708,Z708⟩,⟨Z1391,(R Z5269 u42 42),Z1391,Z1391⟩,⟨Z2248,Z6186,Z2248,Z2248⟩,⟨Z3183,(R Z7176 u77 77),Z3183,Z3183⟩⟩,⟨⟨Z942,(R (R (R Z4444 u32 32) u96 96) u112 112),Z942,Z942⟩,⟨Z1570,(R Z5494 u114 114),Z1570,Z1570⟩,⟨Z2634,Z6502,Z2634,Z2634⟩,⟨Z3430,(R (R Z7369 u64 64) u77 77),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R (R Z7391 u64 64) u77 77),(R u1 Z5 1)⟩,⟨Z958,(R (R Z4451 u32 32) u96 96),Z958,Z958⟩,⟨Z1590,(R (R Z5509 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2659,Z6528,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z173 68),Z3696,(R Z7604 u64 64),(R u68 Z173 68)⟩,⟨Z1121,(R Z4658 u112 112),Z1121,Z1121⟩,⟨(R u68 Z1860 68),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),Z6823,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3881,(R Z7807 u64 64),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R Z5042 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2051 u39 39),(R Z5867 u124 124),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u121 Z2936 121),(R Z7021 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z717,(R (R Z4262 u32 32) u96 96),Z717,Z717⟩,⟨Z1398,(R Z5296 u112 112),Z1398,Z1398⟩,⟨(R Z2266 u42 42),Z6210,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3207 u110 110),(R (R Z7187 u64 64) u77 77),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,Z7442,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z4468 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u1 Z1663 1),(R (R Z5548 u42 42) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2698,(R Z6600 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R Z254 u14 14),Z3746,Z7665,(R Z254 u14 14)⟩,⟨Z1151,(R Z4700 u124 124),Z1151,Z1151⟩,⟨(R u117 Z1914 117),(R (R Z5666 u42 42) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6880 u64 64) u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z526,Z4092,Z526,Z526⟩,⟨Z1300,(R (R (R Z5117 u32 32) u42 42) u96 96),Z1300,Z1300⟩,⟨(R u57 Z2102 57),(R Z6014 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2955 57),(R (R Z7066 u74 74) u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z767,(R (R Z4317 u32 32) u96 96),Z767,Z767⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5347 u32 32) u96 96),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2319 u47 47),Z6294,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3259,Z7229,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3582,Z7472,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4556 u42 42),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1762 u114 114),(R (R (R Z5608 u32 32) u42 42) u96 96),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2731 53),(R Z6672 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z307 u39 39),Z3803,Z7700,(R Z307 u39 39)⟩,⟨Z1177,(R Z4972 u112 112),Z1177,Z1177⟩,⟨Z1957,(R (R Z5762 u42 42) u114 114),Z1957,Z1957⟩,⟨Z2895,(R Z6920 u77 77),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z560 4),Z4142,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1339 u74 74),(R (R Z5151 u42 42) u114 114),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6078,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u121 Z3037 121),(R Z7107 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4376,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1500,Z5389,Z1500,Z1500⟩,⟨(R u111 (R u103 Z2445 103) 111),Z6362,(R u111 (R u103 Z2445 103) 111),(R u111 (R u103 Z2445 103) 111)⟩,⟨Z3353,(R Z7279 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3632,(R Z7518 u110 110),(R u4 Z156 4)⟩,⟨Z1093,Z4616,Z1093,Z1093⟩,⟨(R u4 Z1822 4),(R (R Z5624 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R Z6734 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3859,(R Z7753 u64 64),(R u4 Z352 4)⟩,⟨Z1209,Z4997,Z1209,Z1209⟩,⟨(R u103 Z2010 103),(R (R Z5796 u112 112) u114 114),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2916 57),Z6973,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4202 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1375,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1375,Z1375⟩,⟨Z2225,(R Z6142 u74 74),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7156 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R Z4430 u32 32) u42 42) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1544,(R (R Z5442 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6448 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z7330 u77 77),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,Z7409,(R u1 Z11 1)⟩,⟨Z967,(R (R Z4456 u32 32) u96 96),Z967,Z967⟩,⟨Z1594,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1594,Z1594⟩,⟨Z2665,Z6538,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z3722,(R Z7632 u64 64),(R u1 Z180 1)⟩,⟨Z1125,(R Z4668 u112 112),Z1125,Z1125⟩,⟨Z1871,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1871,Z1871⟩,⟨Z2806,Z6833,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R Z7822 u64 64),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5052,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2055 u39 39),(R Z5958 u74 74),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2940 121),(R Z7030 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z737,(R Z4274 u42 42),Z737,Z737⟩,⟨Z1410,(R Z5324 u124 124),Z1410,Z1410⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6232 u64 64),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7196,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7449 u110 110),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4486 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2715 u114 114),(R Z6614 u110 110),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z264,Z3760,(R Z7672 u64 64),Z264⟩,⟨Z1158,(R Z4722 u124 124),Z1158,Z1158⟩,⟨Z1931,(R Z5693 u114 114),Z1931,Z1931⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z6900 u64 64) u74 74),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z538,Z4108,Z538,Z538⟩,⟨Z1311,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1311,Z1311⟩,⟨(R u121 Z2119 121),(R Z6030 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2999,(R Z7074 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4322,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1469,(R (R Z5351 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2350,Z6314,Z2350,Z2350⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7239,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3589,(R Z7478 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4566 u42 42) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1773,(R (R (R Z5612 u32 32) u42 42) u96 96),Z1773,Z1773⟩,⟨(R u117 Z2737 117),Z6682,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3827,(R Z7711 u64 64),(R u103 Z323 103)⟩,⟨Z1181,(R (R Z4982 u32 32) u96 96),Z1181,Z1181⟩,⟨Z1969,(R Z5766 u42 42),Z1969,Z1969⟩,⟨Z2901,Z6934,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z566 4),(R Z4162 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1346,(R Z5178 u114 114),Z1346,Z1346⟩,⟨Z2198,(R Z6098 u64 64),Z2198,Z2198⟩,⟨(R u121 Z3041 121),(R (R Z7117 u64 64) u74 74),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z877,Z4388,Z877,Z877⟩,⟨Z1518,Z5408,Z1518,Z1518⟩,⟨Z2465,Z6382,Z2465,Z2465⟩,⟨Z3372,(R Z7286 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3641,Z7537,(R u68 Z161 68)⟩,⟨Z1103,(R Z4628 u114 114),Z1103,Z1103⟩,⟨(R u4 Z1831 4),(R (R Z5628 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),(R Z6746 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3863,(R Z7759 u110 110),(R u68 Z366 68)⟩,⟨Z1218,(R (R Z5014 u42 42) u112 112),Z1218,Z1218⟩,⟨(R u111 (R u103 Z2014 103) 111),(R (R Z5825 u114 114) u124 124),(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,⟨(R u57 Z2921 57),(R Z6981 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110),(R Z4216 u42 42),(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110)⟩,⟨Z1381,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1381,Z1381⟩,⟨(R u111 Z2232 111),(R Z6162 u74 74),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3158,(R (R Z7162 u64 64) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z917,(R (R Z4435 u32 32) u96 96),Z917,Z917⟩,⟨Z1553,(R (R Z5467 u42 42) u114 114),Z1553,Z1553⟩,⟨Z2576,Z6470,Z2576,Z2576⟩,⟨Z3418,(R (R Z7342 u64 64) u77 77),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R Z7422 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1598,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1598,Z1598⟩,⟨Z2671,(R Z6554 u110 110),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3729,Z7647,(R u65 Z208 65)⟩,⟨Z1129,(R Z4679 u114 114),Z1129,Z1129⟩,⟨(R Z1893 u39 39),(R (R Z5648 u32 32) u96 96),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u53 Z2817 53),(R Z6847 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z464 u42 42),Z4066,(R Z7833 u110 110),(R Z464 u42 42)⟩,⟨(R u121 Z1276 121),(R (R Z5075 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2060 103),Z5974,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2944 121),(R Z7041 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 Z741 111),(R Z4290 u114 114),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R Z1419 u32 32),(R Z5334 u114 114),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6250 u77 77),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3237 u47 47),Z7204,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3564,(R Z7457 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4496,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1734 u42 42),(R (R Z5590 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2721 53),Z6634,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3775,(R Z7681 u64 64),Z277⟩,⟨Z1163,(R Z4914 u112 112),Z1163,Z1163⟩,⟨Z1942,(R Z5705 u124 124),Z1942,Z1942⟩,⟨(R Z2880 u64 64),Z6905,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z544,Z4120,Z544,Z544⟩,⟨Z1319,(R (R Z5125 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u121 Z2126 121),Z6046,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3003 57),(R Z7083 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z786 78),Z4350,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1473,Z5358,Z1473,Z1473⟩,⟨(R (R Z2370 u14 14) u42 42),Z6330,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3317,Z7255,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3595,(R Z7488 u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R (R Z4579 u42 42) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1790 u39 39),(R (R (R Z5616 u32 32) u42 42) u96 96),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2741 117),(R (R Z6697 u64 64) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3833,Z7721,(R u4 Z335 4)⟩,⟨Z1192,(R (R Z4986 u32 32) u96 96),Z1192,Z1192⟩,⟨(R Z1974 u110 110),(R (R Z5772 u42 42) u112 112),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2905,(R Z6945 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z589 68),Z4174,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1358,(R (R Z5209 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2214 u47 47),(R Z6110 u74 74),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3072,(R Z7131 u74 74),Z3072,Z3072⟩⟩,⟨⟨Z888,(R Z4396 u112 112),Z888,Z888⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5434 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6400 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3378,(R Z7293 u77 77),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3647,(R Z7566 u64 64),(R u68 Z165 68)⟩,⟨Z1110,(R Z4638 u124 124),Z1110,Z1110⟩,⟨(R u4 Z1837 4),(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),Z6791,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R Z7781 u64 64),(R u68 Z373 68)⟩,⟨(R Z1230 u96 96),(R Z5022 u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u103 Z2026 103),(R (R Z5838 u112 112) u114 114),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2928 57),Z6990,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z705,(R Z4232 u114 114),Z705,Z705⟩,⟨Z1388,Z5250,Z1388,Z1388⟩,⟨Z2239,Z6174,Z2239,Z2239⟩,⟨(R Z3180 u64 64),(R (R (R Z7169 u64 64) u74 74) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z938,(R (R Z4440 u32 32) u96 96),Z938,Z938⟩,⟨Z1567,Z5479,Z1567,Z1567⟩,⟨Z2585,(R Z6490 u64 64),Z2585,Z2585⟩,⟨Z3425,(R (R Z7352 u64 64) u77 77),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z7432,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R (R Z4464 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1602 u96 96),Z5528,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2680,Z6570,Z2680,Z2680⟩⟩,⟨⟨Z228,Z3737,(R Z7659 u64 64),Z228⟩,⟨Z1135,(R Z4686 u114 114),Z1135,Z1135⟩,⟨(R u117 Z1907 117),(R (R Z5652 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2834 117),(R Z6868 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z512,(R (R Z4071 u32 32) u96 96),(R Z7842 u64 64),Z512⟩,⟨Z1282,(R (R Z5089 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R (R Z7052 u64 64) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u111 Z751 111),(R Z4302 u124 124),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R Z1441 u96 96),(R (R Z5343 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2302,(R (R Z6278 u77 77) u110 110),Z2302,Z2302⟩,⟨(R u111 Z3247 111),Z7220,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3574,Z7462,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z4504 u124 124),Z1023,Z1023⟩,⟨Z1743,(R (R Z5594 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u53 Z2726 53),Z6654,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z302,Z3783,Z7691,Z302⟩,⟨Z1169,(R Z4945 u112 112),Z1169,Z1169⟩,⟨Z1949,(R Z5756 u42 42),Z1949,Z1949⟩,⟨(R Z2885 u64 64),(R Z6913 u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4137 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1335 u74 74),(R Z5131 u112 112),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2183 u110 110),Z6062,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3013 57),(R (R Z7094 u64 64) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4370 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1496 u77 77),(R (R Z5375 u42 42) u112 112),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u111 (R u103 Z2441 103) 111),(R Z6348 u64 64),(R u111 (R u103 Z2441 103) 111),(R u111 (R u103 Z2441 103) 111)⟩,⟨Z3337,(R Z7264 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3603,Z7504,(R u4 Z152 4)⟩,⟨Z1079,(R Z4598 u114 114),Z1079,Z1079⟩,⟨(R u103 Z1803 103),(R (R Z5620 u32 32) u96 96),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2745 117),(R Z6712 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3840,(R (R Z7729 u64 64) u110 110),(R u4 Z345 4)⟩,⟨Z1205,(R (R Z4990 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u111 (R u103 Z2005 103) 111),(R Z5779 u42 42),(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,⟨Z2909,(R Z6958 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z612,Z4184,Z612,Z612⟩,⟨Z1367,(R (R Z5235 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u111 Z2220 111),(R Z6126 u74 74),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7143 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z892,Z4420,Z892,Z892⟩,⟨(R u78 Z1534 78),(R (R Z5438 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6426,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3385,(R (R Z7306 u64 64) u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3675,Z7586,(R u68 Z169 68)⟩,⟨Z1116,(R (R Z4650 u112 112) u114 114),Z1116,Z1116⟩,⟨(R u68 Z1853 68),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),Z6801,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3877,(R Z7787 u110 110),Z387⟩,⟨(R Z1234 u96 96),(R (R Z5036 u112 112) u114 114),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2045,(R Z5849 u112 112),Z2045,Z2045⟩,⟨(R u121 Z2932 121),(R Z7005 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,(R Z4244 u124 124),Z710,Z710⟩,⟨Z1392,(R (R Z5270 u42 42) u112 112),Z1392,Z1392⟩,⟨Z2249,Z6190,Z2249,Z2249⟩,⟨Z3197,(R Z7177 u77 77),Z3197,Z3197⟩⟩,⟨⟨Z948,(R (R (R Z4445 u32 32) u96 96) u114 114),Z948,Z948⟩,⟨Z1571,(R Z5495 u114 114),Z1571,Z1571⟩,⟨Z2635,Z6510,Z2635,Z2635⟩,⟨Z3441,(R Z7377 u77 77),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R (R (R Z7394 u64 64) u77 77) u110 110),(R u1 Z7 1)⟩,⟨Z961,(R (R Z4452 u32 32) u96 96),Z961,Z961⟩,⟨Z1591,(R (R (R Z5511 u32 32) u42 42) u96 96),Z1591,Z1591⟩,⟨Z2660,(R Z6529 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z174 68),Z3716,(R Z7622 u64 64),(R u68 Z174 68)⟩,⟨Z1122,(R Z4660 u112 112),Z1122,Z1122⟩,⟨(R u68 Z1862 68),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),Z6824,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3882,(R Z7811 u64 64),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R (R Z5044 u114 114) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2052 u39 39),(R Z5872 u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2937 121),(R Z7023 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z719,(R (R Z4263 u32 32) u96 96),Z719,Z719⟩,⟨Z1403,(R Z5310 u124 124),Z1403,Z1403⟩,⟨(R Z2268 u42 42),Z6214,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3208 u110 110),Z7190,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R Z7443 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4476 u42 42),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u1 Z1666 1),Z5555,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2699,Z6602,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z256 78),Z3756,(R Z7666 u64 64),(R u78 Z256 78)⟩,⟨Z1155,Z4704,Z1155,Z1155⟩,⟨(R u117 Z1917 117),(R Z5667 u42 42),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2845 117),(R Z6883 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z529,(R Z4100 u114 114),Z529,Z529⟩,⟨Z1302,(R (R Z5118 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u121 Z2112 121),Z6022,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2978 121),(R (R (R Z7067 u64 64) u74 74) u77 77),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4318 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5348 u32 32) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2320,Z6298,Z2320,Z2320⟩,⟨Z3292,Z7232,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3583,(R Z7473 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4560 u42 42),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1763 u114 114),(R (R (R Z5609 u32 32) u42 42) u96 96),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2732 53),(R Z6673 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3806,Z7703,(R u103 Z317 103)⟩,⟨Z1178,Z4975,Z1178,Z1178⟩,⟨Z1962,(R Z5763 u42 42),Z1962,Z1962⟩,⟨Z2898,(R Z6923 u77 77),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z561 4),(R Z4150 u42 42),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1340 u74 74),(R Z5152 u42 42),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6082,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u121 Z3038 121),(R Z7108 u74 74),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4382 u42 42),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1505,(R Z5390 u112 112),Z1505,Z1505⟩,⟨(R u111 Z2446 111),Z6370,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3355,Z7281,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3633,Z7526,(R u4 Z157 4)⟩,⟨Z1098,Z4620,Z1098,Z1098⟩,⟨(R u4 Z1825 4),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),(R Z6736 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3860,Z7754,(R u4 Z353 4)⟩,⟨Z1211,(R Z4999 u124 124),Z1211,Z1211⟩,⟨(R u111 (R u103 Z2011 103) 111),(R Z5802 u114 114),(R u111 (R u103 Z2011 103) 111),(R u111 (R u103 Z2011 103) 111)⟩,⟨(R u57 Z2917 57),Z6976,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4203 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1376,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1376,Z1376⟩,⟨(R u111 Z2226 111),(R Z6146 u74 74),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7157 u64 64) u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z4431 u32 32) u42 42) u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u78 Z1545 78),(R Z5451 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6450,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R Z7332 u77 77),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7410 u64 64),(R u1 Z12 1)⟩,⟨Z968,(R (R (R Z4457 u32 32) u96 96) u124 124),Z968,Z968⟩,⟨Z1595,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1595,Z1595⟩,⟨Z2666,Z6542,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z186 1),Z3725,Z7633,(R u1 Z186 1)⟩,⟨Z1126,(R Z4674 u114 114),Z1126,Z1126⟩,⟨(R u53 Z1879 53),(R (R Z5645 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),Z6837,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),Z3886,(R Z7828 u110 110),(R (R Z436 u74 74) u77 77)⟩,⟨(R u121 Z1270 121),Z5053,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2056,Z5962,Z2056,Z2056⟩,⟨(R u121 Z2941 121),(R Z7032 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u111 Z738 111),(R Z4276 u42 42),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R Z1415 u32 32),(R (R Z5327 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2290 u112 112),(R Z6234 u77 77),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3233 u64 64),(R Z7198 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,(R Z7452 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z4488 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1706,(R Z5568 u112 112),Z1706,Z1706⟩,⟨(R (R Z2716 u114 114) u124 124),Z6622,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3761,(R Z7674 u110 110),(R u78 Z268 78)⟩,⟨Z1160,(R Z4724 u124 124),Z1160,Z1160⟩,⟨Z1935,Z5698,Z1935,Z1935⟩,⟨Z2859,(R Z6901 u77 77),Z2859,Z2859⟩⟩,⟨⟨Z540,(R Z4112 u124 124),Z540,Z540⟩,⟨Z1312,(R (R Z5122 u32 32) u96 96),Z1312,Z1312⟩,⟨(R u121 Z2121 121),Z6034,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3000 57),(R Z7076 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4334,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1470,Z5355,Z1470,Z1470⟩,⟨Z2351,Z6318,Z2351,Z2351⟩,⟨(R (R Z3314 u96 96) u112 112),Z7243,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3591,(R Z7479 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4567 u42 42) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1787 u39 39),(R (R (R Z5613 u32 32) u42 42) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2738 117),(R Z6686 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u103 Z327 103),Z3828,(R Z7717 u64 64),(R u103 Z327 103)⟩,⟨Z1182,(R (R Z4983 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z1971 u110 110),(R (R (R Z5768 u42 42) u112 112) u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2902,Z6937,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z577 68),(R Z4164 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1347,Z5193,Z1347,Z1347⟩,⟨(R Z2210 u47 47),(R Z6100 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3061,(R Z7119 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z882,Z4390,Z882,Z882⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5418 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2467,(R Z6386 u110 110),Z2467,Z2467⟩,⟨Z3373,(R Z7288 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3642,(R Z7538 u64 64),(R u68 Z162 68)⟩,⟨Z1104,Z4632,Z1104,Z1104⟩,⟨(R u4 Z1833 4),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),(R (R Z6747 u64 64) u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3864,(R Z7762 u64 64),(R u68 Z367 68)⟩,⟨Z1221,(R (R Z5015 u42 42) u114 114),Z1221,Z1221⟩,⟨(R u111 (R u103 Z2018 103) 111),(R Z5826 u114 114),(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,⟨(R u57 Z2922 57),Z6983,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u110 110),Z4220,(R (R u78 (R Z702 u77 77) 78) u110 110),(R (R u78 (R Z702 u77 77) 78) u110 110)⟩,⟨Z1384,(R (R Z5245 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u111 Z2233 111),(R Z6164 u74 74),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3175,(R Z7165 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z924,(R (R Z4436 u32 32) u96 96),Z924,Z924⟩,⟨Z1564,(R Z5468 u42 42),Z1564,Z1564⟩,⟨Z2581,Z6474,Z2581,Z2581⟩,⟨Z3420,(R Z7344 u77 77),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,Z7423,(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R (R Z4461 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1599,(R (R Z5519 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2673,Z6562,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z213 65),Z3732,(R Z7648 u110 110),(R u65 Z213 65)⟩,⟨Z1130,(R Z4680 u114 114),Z1130,Z1130⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5649 u32 32) u96 96),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2819 53),Z6854,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4068,(R Z7836 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1277 121),Z5076,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u103 Z2062 103),Z5978,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2945 121),(R Z7042 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z748,(R Z4291 u114 114),Z748,Z748⟩,⟨(R Z1420 u32 32),Z5338,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6262 u77 77),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u111 Z3243 111),Z7213,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,Z7459,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4498,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1735,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1735,Z1735⟩,⟨(R u53 Z2722 53),(R Z6638 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3776,(R Z7683 u110 110),Z281⟩,⟨Z1164,(R (R Z4924 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1945,(R Z5753 u42 42),Z1945,Z1945⟩,⟨(R Z2881 u64 64),Z6908,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,⟨Z1325,(R (R Z5126 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u121 Z2128 121),Z6050,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),(R Z7087 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4352,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1475,(R Z5360 u124 124),Z1475,Z1475⟩,⟨(R u111 (R u103 Z2438 103) 111),(R Z6334 u110 110),(R u111 (R u103 Z2438 103) 111),(R u111 (R u103 Z2438 103) 111)⟩,⟨Z3319,(R Z7256 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3596,Z7499,(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z4584 u42 42),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z1797 103),(R (R Z5617 u32 32) u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2742 117),(R (R Z6698 u64 64) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3835,(R Z7722 u64 64),(R u4 Z339 4)⟩,⟨Z1195,(R (R Z4987 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z1975 u110 110),(R (R Z5774 u42 42) u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2906,Z6948,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z590 68),Z4176,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1363,Z5210,Z1363,Z1363⟩,⟨(R Z2215 u47 47),(R Z6114 u74 74),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3073 u64 64),(R (R Z7136 u64 64) u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z889,(R Z4398 u114 114),Z889,Z889⟩,⟨Z1531,(R (R Z5435 u32 32) u96 96),Z1531,Z1531⟩,⟨(R Z2476 u47 47),Z6402,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3380,(R Z7295 u77 77),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3649,Z7567,(R u68 Z166 68)⟩,⟨Z1113,(R Z4640 u124 124),Z1113,Z1113⟩,⟨(R u4 Z1838 4),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),(R Z6792 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,Z7782,(R u68 Z377 68)⟩,⟨Z1231,(R Z5023 u114 114),Z1231,Z1231⟩,⟨Z2030,(R (R Z5839 u112 112) u114 114),Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R Z6991 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z706,Z4236,Z706,Z706⟩,⟨Z1389,(R Z5251 u112 112),Z1389,Z1389⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨(R Z3181 u64 64),(R (R Z7172 u64 64) u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z940,(R (R (R Z4442 u32 32) u96 96) u112 112),Z940,Z940⟩,⟨Z1568,Z5486,Z1568,Z1568⟩,⟨Z2613,(R Z6492 u64 64),Z2613,Z2613⟩,⟨Z3427,(R (R Z7361 u64 64) u77 77),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R Z7433 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R Z4465 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1603 u96 96),(R Z5543 u42 42),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2681,Z6578,Z2681,Z2681⟩⟩,⟨⟨(R Z249 u14 14),Z3738,Z7660,(R Z249 u14 14)⟩,⟨Z1136,(R Z4688 u114 114),Z1136,Z1136⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5663 u42 42),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6873 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z514,(R (R Z4072 u32 32) u96 96),(R (R Z7845 u64 64) u110 110),Z514⟩,⟨Z1288,(R (R Z5102 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z5998,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2950 57),(R (R Z7056 u74 74) u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z752 u77 77),(R Z4303 u124 124),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5344 u32 32) u96 96),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2304,(R Z6286 u77 77),Z2304,Z2304⟩,⟨(R u111 Z3254 111),Z7225,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3575,Z7466,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z4506,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1749,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1749,Z1749⟩,⟨(R u53 Z2727 53),(R Z6658 u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z303 u39 39),Z3784,(R Z7693 u110 110),(R Z303 u39 39)⟩,⟨Z1172,Z4951,Z1172,Z1172⟩,⟨Z1950,(R (R Z5758 u42 42) u124 124),Z1950,Z1950⟩,⟨Z2892,Z6915,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4138 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,(R Z5148 u42 42),Z1336,Z1336⟩,⟨(R (R Z2184 u74 74) u110 110),Z6066,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u57 Z3014 57),(R (R Z7103 u74 74) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4371 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1497 u77 77),(R (R Z5376 u42 42) u114 114),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u111 (R u103 Z2442 103) 111),Z6350,(R u111 (R u103 Z2442 103) 111),(R u111 (R u103 Z2442 103) 111)⟩,⟨Z3341,Z7272,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3606,Z7507,(R u4 Z153 4)⟩,⟨Z1087,Z4602,Z1087,Z1087⟩,⟨(R u103 Z1808 103),(R (R Z5621 u32 32) u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2747 117),Z6717,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3841,(R Z7732 u64 64),(R u4 Z346 4)⟩,⟨(R Z1206 u32 32),(R Z4992 u42 42),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u103 Z2007 103),(R (R Z5780 u42 42) u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2910,Z6969,Z2910,Z2910⟩⟩,⟨⟨Z615,Z4192,Z615,Z615⟩,⟨Z1370,(R (R (R Z5237 u32 32) u42 42) u96 96),Z1370,Z1370⟩,⟨(R u111 Z2221 111),(R Z6130 u74 74),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7144 u64 64) u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z895,(R (R Z4422 u32 32) u96 96),Z895,Z895⟩,⟨Z1535,(R (R Z5439 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2507,Z6430,Z2507,Z2507⟩,⟨Z3386,(R Z7309 u77 77),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3691,(R Z7587 u64 64),(R u68 Z170 68)⟩,⟨Z1117,(R (R Z4652 u112 112) u114 114),Z1117,Z1117⟩,⟨(R u68 Z1854 68),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2781 117),(R Z6805 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3878,(R Z7790 u64 64),(R u1 Z389 1)⟩,⟨Z1235,(R Z5037 u112 112),Z1235,Z1235⟩,⟨Z2046,(R Z5855 u114 114),Z2046,Z2046⟩,⟨(R u121 Z2933 121),Z7007,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z711,Z4248,Z711,Z711⟩,⟨Z1393,(R Z5275 u42 42),Z1393,Z1393⟩,⟨Z2259,Z6194,Z2259,Z2259⟩,⟨Z3199,(R Z7179 u77 77),Z3199,Z3199⟩⟩,⟨⟨Z952,(R (R (R Z4446 u32 32) u96 96) u114 114),Z952,Z952⟩,⟨Z1572,(R Z5500 u124 124),Z1572,Z1572⟩,⟨Z2646,Z6514,Z2646,Z2646⟩,⟨Z3443,(R (R Z7384 u77 77) u110 110),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R (R Z7397 u64 64) u77 77),(R u1 Z8 1)⟩,⟨Z964,(R (R Z4454 u32 32) u96 96),Z964,Z964⟩,⟨Z1592,(R (R Z5512 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2661,(R Z6530 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z175,Z3718,(R Z7628 u110 110),Z175⟩,⟨Z1123,(R (R Z4664 u112 112) u124 124),Z1123,Z1123⟩,⟨(R u68 Z1863 68),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R Z6825 u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3883,(R (R Z7814 u64 64) u110 110),(R u1 Z405 1)⟩,⟨(R u57 Z1254 57),(R Z5048 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2053 u39 39),Z5923,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2938 121),(R Z7026 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z722,(R (R Z4264 u32 32) u96 96),Z722,Z722⟩,⟨Z1404,(R (R Z5314 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2270,(R Z6218 u110 110),Z2270,Z2270⟩,⟨(R Z3209 u110 110),Z7191,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7447,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),Z4482,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1689 65),Z5557,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6606,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3758,(R Z7669 u110 110),(R u78 Z262 78)⟩,⟨Z1156,Z4714,Z1156,Z1156⟩,⟨Z1924,(R (R Z5669 u42 42) u124 124),Z1924,Z1924⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6895 u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z531,Z4102,Z531,Z531⟩,⟨Z1305,(R (R Z5119 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u121 Z2115 121),(R Z6026 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2979 121),(R Z7068 u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4319 u32 32) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1447,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1447,Z1447⟩,⟨(R Z2321 u47 47),Z6302,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7233,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3585,(R Z7475 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4563 u42 42) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1764 u114 114),(R (R (R (R Z5610 u32 32) u42 42) u96 96) u112 112),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2735 53),(R Z6674 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z321,Z3823,(R Z7704 u64 64),Z321⟩,⟨Z1179,(R (R Z4979 u32 32) u96 96),Z1179,Z1179⟩,⟨Z1963,(R Z5764 u42 42),Z1963,Z1963⟩,⟨Z2899,(R Z6930 u77 77),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z563 4),(R Z4152 u42 42),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1341,(R (R Z5154 u42 42) u124 124),Z1341,Z1341⟩,⟨Z2189,(R Z6086 u110 110),Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R Z7112 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z859,(R Z4384 u42 42),Z859,Z859⟩,⟨Z1507,(R Z5406 u114 114),Z1507,Z1507⟩,⟨(R u111 (R u103 Z2447 103) 111),Z6374,(R u111 (R u103 Z2447 103) 111),(R u111 (R u103 Z2447 103) 111)⟩,⟨Z3357,(R Z7282 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3635,(R Z7527 u110 110),(R u4 Z158 4)⟩,⟨Z1100,(R Z4624 u112 112),Z1100,Z1100⟩,⟨(R u4 Z1827 4),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,(R Z6742 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z361 68),Z3861,(R Z7755 u110 110),(R u68 Z361 68)⟩,⟨Z1212,Z5000,Z1212,Z1212⟩,⟨(R u111 (R u103 Z2012 103) 111),Z5813,(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,⟨(R u57 Z2918 57),(R Z6978 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),(R (R Z4204 u32 32) u96 96),(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨Z1377,(R (R Z5242 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u111 Z2228 111),(R Z6150 u74 74),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7159 u74 74) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R Z4432 u32 32) u42 42) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u78 Z1546 78),(R Z5465 u42 42),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6462,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,(R Z7334 u77 77),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3493,Z7411,(R u1 Z13 1)⟩,⟨Z969,(R (R (R Z4458 u32 32) u96 96) u124 124),Z969,Z969⟩,⟨Z1596,(R (R Z5516 u32 32) u96 96),Z1596,Z1596⟩,⟨Z2667,Z6546,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3726,Z7641,(R u65 Z202 65)⟩,⟨Z1127,(R Z4676 u114 114),Z1127,Z1127⟩,⟨(R u53 Z1888 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),(R Z6838 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z3935 u42 42),(R (R Z7829 u64 64) u110 110),(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5054 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2057 103),(R Z5966 u77 77),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2942 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z739,Z4282,Z739,Z739⟩,⟨(R Z1417 u32 32),(R Z5330 u42 42),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6238 u77 77),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7200,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,Z7455,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4490 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1712,(R (R (R Z5588 u32 32) u42 42) u96 96),Z1712,Z1712⟩,⟨(R Z2717 u124 124),(R Z6626 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z269 78),Z3762,Z7676,(R u78 Z269 78)⟩,⟨Z1161,(R Z4728 u124 124),Z1161,Z1161⟩,⟨Z1937,(R Z5699 u124 124),Z1937,Z1937⟩,⟨Z2872,Z6902,Z2872,Z2872⟩⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,⟨Z1313,(R (R Z5123 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u121 Z2123 121),(R Z6038 u77 77),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),(R Z7080 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4342 u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1471,(R Z5356 u112 112),Z1471,Z1471⟩,⟨Z2356,Z6322,Z2356,Z2356⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7246,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3593,(R Z7482 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4568 u42 42) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1788 u39 39),(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2739 117),(R Z6688 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z328,Z3829,Z7718,Z328⟩,⟨Z1186,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1186,Z1186⟩,⟨(R Z1972 u110 110),(R (R Z5769 u42 42) u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2903,Z6940,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z580 68),(R Z4166 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1349,(R (R Z5195 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2212 u47 47),(R Z6102 u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3067,(R Z7126 u74 74),Z3067,Z3067⟩⟩,⟨⟨Z885,Z4392,Z885,Z885⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5431 u32 32) u96 96),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2469,Z6394,Z2469,Z2469⟩,⟨Z3375,(R (R Z7289 u64 64) u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3644,(R Z7556 u64 64),(R u68 Z163 68)⟩,⟨Z1105,Z4634,Z1105,Z1105⟩,⟨(R u4 Z1834 4),(R (R Z5630 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),Z6762,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3866,(R (R Z7765 u64 64) u110 110),(R u68 Z371 68)⟩,⟨Z1224,(R (R Z5018 u42 42) u124 124),Z1224,Z1224⟩,⟨(R u111 (R u103 Z2021 103) 111),(R Z5835 u124 124),(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,⟨(R u57 Z2926 57),Z6986,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110),Z4224,(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110)⟩,⟨Z1386,(R (R Z5246 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u111 Z2234 111),(R (R Z6168 u64 64) u74 74),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3177,(R (R Z7166 u64 64) u74 74),Z3177,Z3177⟩⟩,⟨⟨Z928,(R (R Z4438 u32 32) u96 96),Z928,Z928⟩,⟨Z1565,(R Z5469 u42 42),Z1565,Z1565⟩,⟨Z2582,(R Z6478 u110 110),Z2582,Z2582⟩,⟨Z3422,(R Z7348 u77 77),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,Z7428,(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R (R Z4462 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1600 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2677,(R Z6566 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z214 65),Z3733,(R Z7651 u64 64),(R u65 Z214 65)⟩,⟨Z1132,(R (R Z4682 u114 114) u124 124),Z1132,Z1132⟩,⟨(R u117 Z1903 117),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),(R Z6862 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4069 u32 32) u96 96),(R Z7838 u110 110),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),(R Z5082 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2066 103),Z5982,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2946,(R (R Z7049 u74 74) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u111 Z749 111),Z4298,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1422,(R (R Z5340 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2295,(R Z6266 u77 77),Z2295,Z2295⟩,⟨(R u111 Z3245 111),Z7215,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3568,(R Z7460 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z4500,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1736 u42 42),(R (R (R Z5592 u32 32) u96 96) u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2724 53),Z6646,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z289,Z3778,(R (R Z7684 u64 64) u110 110),Z289⟩,⟨Z1165,Z4938,Z1165,Z1165⟩,⟨Z1946,(R (R Z5754 u42 42) u112 112),Z1946,Z1946⟩,⟨(R Z2883 u64 64),Z6910,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,⟨Z1327,(R Z5128 u42 42),Z1327,Z1327⟩,⟨Z2164,Z6054,Z2164,Z2164⟩,⟨(R u57 Z3011 57),(R (R Z7091 u74 74) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z811,Z4362,Z811,Z811⟩,⟨Z1484,Z5361,Z1484,Z1484⟩,⟨(R u111 Z2439 111),Z6342,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3323,(R Z7261 u110 110),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3601,Z7501,(R u4 Z146 4)⟩,⟨Z1070,(R Z4588 u42 42),Z1070,Z1070⟩,⟨Z1799,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1799,Z1799⟩,⟨(R u117 Z2743 117),(R (R Z6700 u64 64) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3837,(R Z7726 u64 64),(R u4 Z340 4)⟩,⟨Z1198,(R (R (R Z4988 u32 32) u96 96) u124 124),Z1198,Z1198⟩,⟨(R Z1976 u110 110),(R (R Z5775 u42 42) u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2907,Z6953,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z592 68),(R Z4178 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1364,(R Z5215 u112 112),Z1364,Z1364⟩,⟨(R u111 Z2216 111),(R Z6118 u74 74),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R Z3074 u64 64),(R Z7139 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z890,(R Z4400 u114 114),Z890,Z890⟩,⟨(R u78 Z1532 78),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6418,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3382,(R Z7296 u77 77),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3651,Z7576,(R u68 Z167 68)⟩,⟨Z1114,Z4644,Z1114,Z1114⟩,⟨(R u68 Z1848 68),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),Z6794,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3875,(R Z7783 u110 110),(R u68 Z378 68)⟩,⟨(R Z1232 u96 96),(R Z5029 u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2041,(R (R Z5841 u112 112) u114 114),Z2041,Z2041⟩,⟨(R u121 Z2930 121),(R Z7000 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,Z4238,Z707,Z707⟩,⟨Z1390,Z5256,Z1390,Z1390⟩,⟨Z2247,Z6182,Z2247,Z2247⟩,⟨(R Z3182 u64 64),(R Z7173 u77 77),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z941,(R (R (R Z4443 u32 32) u96 96) u112 112),Z941,Z941⟩,⟨Z1569,(R Z5490 u112 112),Z1569,Z1569⟩,⟨Z2623,Z6494,Z2623,Z2623⟩,⟨Z3428,(R Z7368 u77 77),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3530,Z7435,(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R (R Z4466 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1604 u96 96),(R (R Z5544 u42 42) u112 112),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2683,Z6594,Z2683,Z2683⟩⟩,⟨⟨(R Z250 u14 14),Z3739,Z7661,(R Z250 u14 14)⟩,⟨Z1137,Z4695,Z1137,Z1137⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5664 u42 42),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2836 117),Z6876,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z515,Z4076,(R Z7848 u64 64),Z515⟩,⟨Z1289,Z5107,Z1289,Z1289⟩,⟨(R u57 Z2099 57),Z6002,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2951 57),(R (R Z7059 u74 74) u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z758,Z4306,Z758,Z758⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5345 u32 32) u96 96) u112 112),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2316 u47 47),(R (R Z6290 u64 64) u77 77),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u111 Z3256 111),(R Z7226 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3577,(R Z7467 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z4508,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1760,(R (R Z5596 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u53 Z2728 53),Z6666,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3789,Z7695,(R Z304 u39 39)⟩,⟨Z1174,(R (R Z4953 u32 32) u96 96),Z1174,Z1174⟩,⟨Z1951,(R Z5759 u42 42),Z1951,Z1951⟩,⟨Z2893,(R Z6916 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4139 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1337 u74 74),(R Z5149 u42 42),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6070,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u57 Z3015 57),(R Z7105 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4372 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1498 u77 77),(R (R Z5379 u42 42) u124 124),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u111 Z2443 111),Z6354,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3351,Z7276,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3613,(R Z7508 u110 110),(R u4 Z154 4)⟩,⟨Z1088,Z4604,Z1088,Z1088⟩,⟨Z1815,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1815,Z1815⟩,⟨(R u117 Z2748 117),Z6729,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3854,(R Z7740 u64 64),(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),Z4994,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 (R u103 Z2008 103) 111),(R (R Z5783 u42 42) u124 124),(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,⟨Z2911,(R Z6970 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z619,Z4198,Z619,Z619⟩,⟨Z1372,(R (R Z5238 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u111 Z2222 111),(R Z6134 u74 74),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7150 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z901,(R (R Z4424 u32 32) u96 96),Z901,Z901⟩,⟨(R u78 Z1536 78),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6434 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3388,(R Z7318 u77 77),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3692,(R Z7596 u64 64),(R u68 Z171 68)⟩,⟨Z1118,(R Z4654 u112 112),Z1118,Z1118⟩,⟨(R u68 Z1857 68),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2782 117),Z6807,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3879,(R (R Z7793 u64 64) u110 110),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z5040 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2047,(R (R Z5860 u114 114) u124 124),Z2047,Z2047⟩,⟨(R u121 Z2934 121),(R Z7008 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z713,Z4252,Z713,Z713⟩,⟨Z1394,(R Z5285 u112 112),Z1394,Z1394⟩,⟨Z2261,Z6202,Z2261,Z2261⟩,⟨(R Z3205 u110 110),(R Z7182 u77 77),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z954,(R (R (R Z4448 u32 32) u96 96) u114 114),Z954,Z954⟩,⟨Z1573,Z5504,Z1573,Z1573⟩,⟨Z2648,(R Z6518 u110 110),Z2648,Z2648⟩,⟨Z3445,(R Z7386 u77 77),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37992 ok37992)
