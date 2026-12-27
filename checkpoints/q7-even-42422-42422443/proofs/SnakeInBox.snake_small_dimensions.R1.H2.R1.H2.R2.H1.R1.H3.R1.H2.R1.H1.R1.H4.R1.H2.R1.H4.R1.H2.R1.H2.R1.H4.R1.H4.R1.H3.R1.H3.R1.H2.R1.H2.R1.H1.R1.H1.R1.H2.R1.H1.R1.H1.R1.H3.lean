import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36816 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 8191210149419573297200) (lf 90117)) (node (lf 11476983971) (lf 9060401236) (lf 11476983971) (lf 11476983971)) (node (lf 105015844192414) (lf 13690896460) (lf 105015844192414) (lf 105015844192414)) (node (lf 107598678076773038304280612) (lf 846764700271378444) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5033385995) (lf 3408207) (lf 17181638844) (lf 5033385995)) (node (lf 368683) (lf 927836091842150444) (lf 368683) (lf 368683)) (node (lf 5302231115) (lf 131956025983066) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 990906276760911886) (lf 2056363) (lf 2056363))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833321) (lf 7527082324569524437036) (lf 132503030833321) (lf 132503030833321)) (node (lf 131406606508239) (lf 1022407285701640218) (lf 131406606508239) (lf 131406606508239)) (node (lf 9445818464107210014928) (lf 972865490777276442) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120409073868939) (lf 12080021509) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015642841255) (lf 126455917625396) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 1022439173552586808) (lf 1794139) (lf 1794139)) (node (lf 1711436586065756268) (lf 972874287541518372) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597579) (lf 3457315) (lf 120960776011824) (lf 1597579)) (node (lf 99517413499043) (lf 1106006) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 13825114190) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 999902480765272076) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887797121270329483268) (lf 3473751) (lf 140752253861950) (lf 9887797121270329483268)) (node (lf 11068532859376786292772) (lf 100066162016310) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8043708269824413548682) (lf 139654083887216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177933) (lf 1153009475469443092) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777027746147745798) (lf 100066162434102) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12282405043) (lf 9298086849239174463532) (lf 12282405043) (lf 12282405043)) (node (lf 7583965263) (lf 124809066577952) (lf 7583965263) (lf 7583965263)) (node (lf 111830139851395718072385586) (lf 6789149504627947126816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832377997) (lf 1135007170581987382) (lf 14832377997) (lf 14832377997)) (node (lf 101717040857256) (lf 9371864823832450269238) (lf 101717040857256) (lf 101717040857256)) (node (lf 9224371956933029675162) (lf 1022425980218163268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902529086) (lf 7674638259462424887334) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 581639) (lf 3522863) (lf 990896383974686776) (lf 581639)) (node (lf 100616656707747) (lf 1035953267681312868) (lf 100616656707747) (lf 100616656707747)) (node (lf 1026932878649892996) (lf 9298239990318203011150) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789388489) (lf 972865489971970062) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927828394321764486) (lf 3424613) (lf 999920076843630662) (lf 927828394321764486)) (node (lf 6936768500368374268044) (lf 1026933975342153806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301381) (lf 1022431474018287628) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 5903651740395191353366) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825475609) (lf 1294343) (lf 3825475609) (lf 3825475609)) (node (lf 11363716796102272647188) (lf 9371972904725949218860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1080978823360086160) (lf 1044959919126413348) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007157) (lf 1153022670414479392) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282391) (lf 1144016568860000314) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911211163) (lf 126456051843126) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 1022439175163199568) (lf 52232909938767) (lf 52232909938767)) (node (lf 9408965512754617893054) (lf 7674701309857208188966) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1253509) (lf 3522875) (lf 140752253812792) (lf 1253509)) (node (lf 7046766629) (lf 16107233392) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 14630469718) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 7305739393590442262542) (lf 811083) (lf 811083))) (node (node (lf 14026940559) (lf 3441009) (lf 140753059381352) (lf 14026940559)) (node (lf 4228177935) (lf 1294422) (lf 4228177935) (lf 4228177935)) (node (lf 44535523139599) (lf 1022418280415428628) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488242360368) (lf 855787293360242710) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1270064574753816586) (lf 11543814188) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9002857884217955877012) (lf 113261777895476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531287650685304852) (lf 1022421580829409328) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986798647) (lf 8191246169420499304480) (lf 7986798647) (lf 7986798647))) (node (node (lf 8191075032088930599054) (lf 1144026464464650316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1135011022429913260) (lf 1135009369000951866) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 193520355377184) (lf 6493893502061884063756) (lf 193520355377184) (lf 193520355377184)) (node (lf 3547567) (lf 990893084902883376) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 990899681972748336) (lf 286739)) (node (lf 1351717) (lf 1089620) (lf 1351717) (lf 1351717)) (node (lf 4228325425) (lf 8855419052257054507084) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229124) (lf 7674584201973245181964) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403045515) (lf 3211601) (lf 140752388063326) (lf 10403045515)) (node (lf 352291) (lf 11544018988) (lf 352291) (lf 352291)) (node (lf 5302214667) (lf 126459138850916) (lf 5302214667) (lf 5302214667)) (node (lf 7584194661) (lf 140751985033230) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (node (lf 1080961228892078224) (lf 9371756731943835041836) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 113813078204559) (lf 124807187480602) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464106941382832) (lf 118759873527834) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684894363) (lf 1144013269854748677) (lf 12684894363) (lf 12684894363)) (node (lf 9076653869361651925158) (lf 138550545711156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844703002650) (lf 124807724630084) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304224719069) (lf 972878685588095012) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 999920075367235632) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 1026940570868416602) (lf 125905692598437) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 13825130574) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 972891878117212172) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11611021453) (lf 3473755) (lf 120960776175684) (lf 11611021453)) (node (lf 103915728511147) (lf 102265185271866) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928820162629) (lf 124807724097604) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 972874286467776532) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488019) (lf 113260301967438) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550856883) (lf 1144008871808499756) (lf 12550856883) (lf 12550856883)) (node (lf 101553901283135817486237712) (lf 140752723378208) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 8560036935707285307424) (lf 2007251) (lf 2007251))) (node (node (lf 14832607381) (lf 918836587625283642) (lf 14832607381) (lf 14832607381)) (node (lf 101716906541208) (lf 12214501430) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103053766861) (lf 1022439174357893188) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304358953199) (lf 7010591501604692099110) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1630343) (lf 3522869) (lf 972886383511781432) (lf 1630343)) (node (lf 819747502366670982) (lf 15301927012) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 98531217785703672605851654) (lf 704596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 7674584203072756809742) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214731791) (lf 3408231) (lf 999917878491463760) (lf 2214731791)) (node (lf 8707709974640019669132) (lf 1144027565653999694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 140752723214348) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114734831) (lf 1153009475603660822) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563877015) (lf 139648581017726) (lf 14563877015) (lf 14563877015)) (node (lf 103915996995733) (lf 9298239971626505338924) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107603027) (lf 124807187578918) (lf 6107603027) (lf 6107603027)) (node (lf 7852564565) (lf 999902482107449376) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365609119) (lf 927853678659469319) (lf 122608365609119) (lf 122608365609119)) (node (lf 9224218816401005428890) (lf 138550679928886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612367) (lf 140754334384208) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249059068) (lf 1153030367398641702) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1384593) (lf 3473729) (lf 118760008024126) (lf 1384593)) (node (lf 11342766245) (lf 1144046255808168048) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 15301640278) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 8191183109130111352846) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 3539313) (lf 11879587985) (lf 11879587985)) (node (lf 11142328850567661961254) (lf 14631026778) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 52232238784527) (lf 124809066479636) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419363537) (lf 972881983183503382) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14698143899) (lf 1144008871808172037) (lf 14698143899) (lf 14698143899)) (node (lf 34638441930775) (lf 12080283700) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 936845487771353136) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 1153035864554209312) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140077751713934) (lf 981897977524863054) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 9371927876426256826426) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 972855594232954892) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 882808892869345328) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 8191246178216592326704) (lf 1335429)) (node (lf 55528357437477) (lf 119855827861590) (lf 55528357437477) (lf 55528357437477)) (node (lf 175926021652528) (lf 125358016593996) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074083391570215076) (lf 7010555458514021908492) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624369291) (lf 3375445) (lf 972891881472655422) (lf 13624369291)) (node (lf 11611234467) (lf 927840489888661556) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 138553766936676) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 972859992816402452) (lf 8389501029) (lf 8389501029))) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 1022407286104293408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958547) (lf 8191291202118238208026) (lf 958547) (lf 958547))) (node (node (lf 14832328853) (lf 927841587856785462) (lf 14832328853) (lf 14832328853)) (node (lf 9076653868811560468630) (lf 102266795671606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350227) (lf 15235481788) (lf 122610379350227) (lf 122610379350227)) (node (lf 141304224522429) (lf 999902482375884836) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 565253) (lf 3391789) (lf 936852088934760504) (lf 565253)) (node (lf 8412526037914533249156) (lf 14630469637) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 119860592590926) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 140751985016844) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 3375457) (lf 140752253911108) (lf 1171471)) (node (lf 103915728511141) (lf 12483543098) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 1022401787203895308) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 990896381558767636) (lf 1957999) (lf 1957999))) (node (node (lf 819742003801809030) (lf 10604306518) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12550824083) (lf 11543429164) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 1022418281489170468) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023603) (lf 972874287273082912) (lf 2023603) (lf 2023603))) (node (node (lf 990895282853200020) (lf 1080966174076698682) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 11585104751532957909018) (lf 1135007169977696310) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553297944780) (lf 124809066889286) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304358887615) (lf 990893084231794726) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 598041) (lf 3522871) (lf 990906279579484216) (lf 598041)) (node (lf 1035927981061849222) (lf 15436128358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927851487757353094) (lf 1144039658134208596) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 909421) (lf 1153012773601722382) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3309929) (lf 140752254009424) (lf 3288473613)) (node (lf 3288686607) (lf 126454441230420) (lf 3288686607) (lf 3288686607)) (node (lf 8707854109071898132676) (lf 124807187382286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718415) (lf 7674593214670058078230) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458905) (lf 927836090298646572) (lf 12416458905) (lf 12416458905)) (node (lf 101716973625493) (lf 9372080991117006307372) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 936839988602601510) (lf 6107586627) (lf 6107586627)) (node (lf 16980549813) (lf 972881983854592032) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014032031887) (lf 1026932871938015237) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 113262180548666) (lf 139100906021045) (lf 139100906021045)) (node (lf 139652943790286) (lf 127558584303720) (lf 139652943790286) (lf 139652943790286)) (node (lf 3162371) (lf 1044953871946678310) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646761) (lf 3227975) (lf 999906882033008708) (lf 1646761)) (node (lf 11879653541) (lf 16912539772) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 1135033558256894038) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 120958896685070) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3506547) (lf 1204243) (lf 1204243)) (node (lf 11142328850567259275278) (lf 1135032461027147876) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 100949364644900102929465414) (lf 1022405086409916438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856689) (lf 972886381230080022) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14698111115) (lf 819754097288069172) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730989123407855654) (lf 1135006070466068532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419007622332438) (lf 1044931878828441648) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007707) (lf 1153049058693939232) (lf 1007707) (lf 1007707))) (node (node (lf 10805829785) (lf 13825064965) (lf 10805829785) (lf 10805829785)) (node (lf 4228341815) (lf 131953878499386) (lf 4228341815) (lf 4228341815)) (node (lf 1892579) (lf 6789068428839538032652) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 999902483181191216) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 990906279042613296) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 131950455947350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 138552156323916) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7674674273965792755724) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887652990688889487364) (lf 3539285) (lf 999917877283504190) (lf 9887652990688889487364)) (node (lf 12550758539) (lf 12080889908) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 138553901154406) (lf 14698537163) (lf 14698537163)) (node (lf 8389500973) (lf 6493974571253223391252) (lf 8389500973) (lf 8389500973))) (node (node (lf 12147957909) (lf 94568604295212) (lf 12147957909) (lf 12147957909)) (node (lf 3557187603) (lf 8855355984270085161004) (lf 3557187603) (lf 3557187603)) (node (lf 8781650092016033906830) (lf 1022421579755667488) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974899) (lf 8560289133987883630618) (lf 974899) (lf 974899))) (node (node (lf 10805747853) (lf 1080963975053443126) (lf 10805747853) (lf 10805747853)) (node (lf 11511025036863824265240) (lf 8043699250522946633782) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733373595) (lf 17181728956) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513899808129212) (lf 1153035864822644772) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1613957) (lf 3359023) (lf 1044938479991849016) (lf 1613957)) (node (lf 3691307043) (lf 1135026961187028999) (lf 3691307043) (lf 3691307043)) (node (lf 918844288368394372) (lf 9298185947122674466894) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282160193960348811304) (lf 6125039686479826386958) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113810124955787) (lf 3490145) (lf 120960776192070) (lf 113810124955787)) (node (lf 130304812916909) (lf 13691502668) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301387) (lf 124807187365900) (lf 121510062301387) (lf 121510062301387)) (node (lf 925807) (lf 120960775782420) (lf 925807) (lf 925807))) (node (node (lf 2214797335) (lf 131951999623280) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 119858310889516) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823360118984) (lf 1022431475628900388) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859795) (lf 846777895753285664) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615247) (lf 12483354682) (lf 88521357615247) (lf 88521357615247)) (node (lf 105016045559979) (lf 8486529194683838267446) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523604059) (lf 118761215254608) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106334) (lf 855787294433984550) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1253511) (lf 3391803) (lf 999917876880851000) (lf 1253511)) (node (lf 3825541159) (lf 1135033558995271782) (lf 3825541159) (lf 3825541159)) (node (lf 1035941177349128326) (lf 1144046255204073556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909411) (lf 972874286065123342) (lf 909411) (lf 909411))) (node (node (lf 5436219409) (lf 3506539) (lf 122060556402782) (lf 5436219409)) (node (lf 4228259855) (lf 139648580960340) (lf 4228259855) (lf 4228259855)) (node (lf 8707854107422429315212) (lf 1022431474152505358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 7674674279463350894614) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269787) (lf 1026915281966759980) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 8043699249423435006004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119860928987282) (lf 1044959919260631078) (lf 119860928987282) (lf 119860928987282)) (node (lf 8523800679) (lf 8560172043696106668064) (lf 8523800679) (lf 8523800679))) (node (node (lf 122606218043535) (lf 13690830853) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058221) (lf 12482936890) (lf 12685058221) (lf 12685058221)) (node (lf 139652943691934) (lf 140752723886174) (lf 139652943691934) (lf 139652943691934)) (node (lf 3416479) (lf 846777896827027504) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1812045835) (lf 3391821) (lf 120960239239248) (lf 1812045835)) (node (lf 15637815465) (lf 17046757502) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 125358956118106) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 1153025967741452302) (lf 1958059) (lf 1958059))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 401425) (lf 1135039058096914544) (lf 401425) (lf 401425)) (node (lf 122609573945547) (lf 1022424877619511318) (lf 122609573945547) (lf 122609573945547)) (node (lf 141303419314385) (lf 1044953870872936470) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 102815008776331) (lf 981883683873701940) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015777091735) (lf 9298140896832749518900) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777816) (lf 1022424879901212728) (lf 1777816) (lf 1777816)) (node (lf 2056411) (lf 6789194542823244169252) (lf 2056411) (lf 2056411))) (node (node (lf 87650737709102135901454371) (lf 1135020364117164039) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911309471) (lf 8043708269816829296716) (lf 105015911309471) (lf 105015911309471)) (node (lf 59930430971973) (lf 7674521151578461880332) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326221) (lf 7305766433879904206896) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 8560145030894435418160) (lf 155653)) (node (lf 12013854883) (lf 119855827861588) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044470) (lf 1144026463994544204) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076771388835266596) (lf 7674566187574735667212) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9597722763) (lf 3440975) (lf 122060556173406) (lf 9597722763)) (node (lf 3020251171) (lf 94568603893804) (lf 3020251171) (lf 3020251171)) (node (lf 6107537483) (lf 9298239996915272777818) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 1153035863346249742) (lf 1663147) (lf 1663147))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 810742496698466348) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609573945487) (lf 1022408385213284378) (lf 122609573945487) (lf 122609573945487)) (node (lf 9445818464107210014896) (lf 972867689800564762) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8043618172539877081226) (lf 12080685108) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642841239) (lf 9371981916323250487348) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905947) (lf 1044959920468590648) (lf 52232909905947) (lf 52232909905947)) (node (lf 208915598884980) (lf 8560081973902582349860) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 1335443) (lf 3195173) (lf 999917876343980080) (lf 1335443)) (node (lf 125905692565667) (lf 138547525812310) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 1135020364117213262) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 140750105968652) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11610988683) (lf 3359067) (lf 1153043563148984382) (lf 11610988683)) (node (lf 11068532859376786292748) (lf 12215107638) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1679437) (lf 9372081028500401651824) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 972867689397911572) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777044238822162438) (lf 102265185689658) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550840499) (lf 9371873825534146887724) (lf 12550840499) (lf 12550840499)) (node (lf 7583965261) (lf 124809335013408) (lf 7583965261) (lf 7583965261)) (node (lf 2023669) (lf 7305658338692754096160) (lf 2023669) (lf 2023669))) (node (node (lf 14832607393) (lf 1135007170716205110) (lf 14832607393) (lf 14832607393)) (node (lf 101717040857240) (lf 113261912113206) (lf 101717040857240) (lf 101717040857240)) (node (lf 9224371956933029609626) (lf 1022431477776384068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902398014) (lf 990888686185218086) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1171591) (lf 3375413) (lf 8191210153817619808312) (lf 1171591)) (node (lf 127004935774371) (lf 1080989263820882020) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 138552290541646) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 990879888481452046) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927828394254614662) (lf 3457381) (lf 1153043563685855302) (lf 927828394254614662)) (node (lf 8707709976289488486564) (lf 1080977170870698062) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 124809066414092) (lf 130306155323589) (lf 130306155323589)) (node (lf 1040495) (lf 7674539171474529533974) (lf 1040495) (lf 1040495))) (node (node (lf 10268893333) (lf 1294471) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447603) (lf 126455380754476) (lf 103916265447603) (lf 103916265447603)) (node (lf 1080978823225868432) (lf 140752723410980) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566565) (lf 855787294031331360) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326807) (lf 1144016568994218042) (lf 122606352326807) (lf 122606352326807)) (node (lf 9224227824150620029098) (lf 131953610063926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 1044959922079203408) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304359002353) (lf 990896382766727206) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1384581) (lf 3350935) (lf 1153043562746331192) (lf 1384581)) (node (lf 3825606697) (lf 1135039056419192944) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 1135026961187029078) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 7674674275065304383502) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 3457393) (lf 140752388325470) (lf 10805715085)) (node (lf 7449600039) (lf 139648580960342) (lf 7449600039) (lf 7449600039)) (node (lf 52232238784583) (lf 124807187431444) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312604388730732592) (lf 118759873495062) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671579283) (lf 11543830572) (lf 10671579283) (lf 10671579283)) (node (lf 9002857885867424645268) (lf 9298086853637220974644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308434414017740820) (lf 1022424879364341808) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986667575) (lf 8560181050895361425440) (lf 7986667575) (lf 7986667575))) (node (node (lf 8191210140627843104918) (lf 1144026464598868044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 8412697184591615311930) (lf 1564735) (lf 1564735)) (node (lf 23622975520) (lf 6789041407241773760524) (lf 23622975520) (lf 23622975520)) (node (lf 3383707) (lf 8560118009296671146032) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 8560172052492199690288) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 1106004) (lf 55528357404707) (lf 55528357404707)) (node (lf 4228325409) (lf 119860458373196) (lf 4228325409) (lf 4228325409)) (node (lf 9003074085041039229092) (lf 972867688861040652) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476787339) (lf 3244369) (lf 1153029269497610302) (lf 11476787339)) (node (lf 483371) (lf 1144008873956327468) (lf 483371) (lf 483371)) (node (lf 6107521091) (lf 9371981942711529554020) (lf 6107521091) (lf 6107521091)) (node (lf 8389533805) (lf 999920073085534222) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 131953275011216) (lf 819749695953223724) (lf 131953275011216) (lf 131953275011216)) (node (lf 122609439662223) (lf 1022421579353014298) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818463007429755056) (lf 140750106083354) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14832378011) (lf 1144013270325116980) (lf 14832378011) (lf 14832378011)) (node (lf 9076653869361651925142) (lf 139650057355316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844702937114) (lf 124807858847814) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304224719037) (lf 8560118002699601379364) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 106501) (lf 3211559) (lf 140752253747248) (lf 106501)) (node (lf 125906229502117) (lf 1035947770123173978) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1135020364117229646) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1153035863212032012) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13758505101) (lf 3490139) (lf 999917877686157380) (lf 13758505101)) (node (lf 97318390292621) (lf 102265185288250) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1022395190134030348) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 972878684514353172) (lf 16980484301) (lf 16980484301))) (node (node (lf 6715326495144419672198) (lf 10603888645) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 981879282807259180) (lf 12282388643) (lf 12282388643)) (node (lf 114912858317001) (lf 140754333990944) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007219) (lf 1153012774809681952) (lf 2007219) (lf 2007219))) (node (node (lf 14832607373) (lf 927843786880041018) (lf 14832607373) (lf 14832607373)) (node (lf 1531963) (lf 1144014369366638646) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1044959921273897028) (lf 14832853197) (lf 14832853197)) (node (lf 141304358953183) (lf 7231952430489609371686) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 204807) (lf 3408183) (lf 8191246182614638837816) (lf 204807)) (node (lf 1035920284480454790) (lf 1135032459349426276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768226848774) (lf 139646433149012) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1049465172316979368) (lf 7305658328797149446158) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473615) (lf 3424615) (lf 1044953874765250640) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 10603905108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 1022405085873045518) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194319) (lf 7674584207470803320854) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805780629) (lf 139648581034110) (lf 10805780629) (lf 10805780629)) (node (lf 99517816152213) (lf 9372026947921477763116) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933443) (lf 1022421580158320678) (lf 5704933443) (lf 5704933443)) (node (lf 7852564533) (lf 1044938478381236256) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 112155823800327) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 139650191573046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245034143) (lf 14765719651) (lf 122610245034143) (lf 122610245034143)) (node (lf 141304291885296) (lf 972891879862042662) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1646737) (lf 3522881) (lf 999903583498125374) (lf 1646737)) (node (lf 11879653543) (lf 16912449541) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 1135032458745249878) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 1153022669206519822) (lf 1941731) (lf 1941731))) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (node (lf 11142328842870677880846) (lf 1135026963469008986) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 52232104534087) (lf 1044959918052671508) (lf 52232104534087) (lf 52232104534087)) (node (lf 141303419363505) (lf 990896381692985366) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12550627475) (lf 1144008872278605868) (lf 12550627475) (lf 12550627475)) (node (lf 31339772698647) (lf 1144013269855010868) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 124809066709040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139654554501302) (lf 120960775880736) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 1318945) (lf 1026933973664432206) (lf 1318945) (lf 1318945)) (node (lf 516151) (lf 125356808634426) (lf 516151) (lf 516151)) (node (lf 811075) (lf 1152999579327774732) (lf 811075) (lf 811075)) (node (lf 3260681) (lf 936852088397889584) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 8560181059691454447664) (lf 1597573)) (node (lf 55528894308389) (lf 125353386082390) (lf 55528894308389) (lf 55528894308389)) (node (lf 175926021586976) (lf 9371972922318135263308) (lf 175926021586976) (lf 175926021586976)) (node (lf 1892455) (lf 7674638245168773726220) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 990906279982137406) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 98966650388532) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 139653278580836) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 1153003977911222292) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 102266124582956) (lf 3691421747) (lf 3691421747)) (node (lf 8781587041621250719886) (lf 1022408385615937568) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958515) (lf 120960775831578) (lf 958515) (lf 958515))) (node (node (lf 12684845197) (lf 100064618512438) (lf 12684845197) (lf 12684845197)) (node (lf 1515577) (lf 9297996782744185028662) (lf 1515577) (lf 1515577)) (node (lf 122610379350171) (lf 15235514556) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445872513900345131228) (lf 140750106165284) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1155205) (lf 3440941) (lf 118759873773624) (lf 1155205)) (node (lf 8412526040113556504708) (lf 14630821978) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342723) (lf 9298140911126400680014) (lf 112713432342723) (lf 112713432342723)) (node (lf 1908841) (lf 140752253452300) (lf 1908841) (lf 1908841))) (node (node (lf 9961593089371192508422) (lf 3408225) (lf 972891882009526342) (lf 9961593089371192508422)) (node (lf 97318390243469) (lf 1144016570537721914) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 1022405085738827788) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211047) (lf 1153025968144105492) (lf 7584211047) (lf 7584211047))) (node (node (lf 819742003734659206) (lf 119857371734106) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6863008549520194945170) (lf 1135001672419557420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178595473) (lf 124807187562532) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056419) (lf 990888685782564896) (lf 2056419) (lf 2056419))) (node (node (lf 990895282853200012) (lf 12482723845) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 11585104751532957843482) (lf 8855419040162426601526) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 1022439174492110918) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 8191183122324250886182) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 598057) (lf 3277113) (lf 8191291218610912624696) (lf 598057)) (node (lf 1384489) (lf 15435874311) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 15435874388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 846773496498749454) (lf 893027) (lf 893027))) (node (node (lf 5435957261) (lf 3359083) (lf 8560289163674697580624) (lf 5435957261)) (node (lf 4228259879) (lf 131951999451220) (lf 4228259879) (lf 4228259879)) (node (lf 8117504253868195217548) (lf 1022421578547707918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788341966) (lf 1153012774138593302) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 14563942553) (lf 94567060373548) (lf 14563942553) (lf 14563942553)) (node (lf 134702591025317) (lf 100067638165556) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586579) (lf 1022431475763118118) (lf 6107586579) (lf 6107586579)) (node (lf 16443547829) (lf 990896382364074016) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076303) (lf 1035940073541779532) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107373) (lf 9298086856935755857978) (lf 12685107373) (lf 12685107373)) (node (lf 122610177917086) (lf 17181728984) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227907) (lf 140751985229862) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7379454317793767374980) (lf 3260743) (lf 140750643232836) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 17046683653) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 16107044950) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 140750105985038) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 3539315) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1144039660281905252) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 1022407285433204758) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419347153) (lf 972891878788300822) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14698373275) (lf 837768495797583924) (lf 14698373275) (lf 14698373275)) (node (lf 105015777091763) (lf 1144013269855027252) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038389123694614) (lf 140752723509296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007675) (lf 6789149506826970382372) (lf 1007675) (lf 1007675))) (node (node (lf 10805829777) (lf 13825064967) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705591) (lf 138550948364346) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 7231790286609372577804) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 1044938479454978096) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 8191291214212866113584) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 704517) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97322144410151951708749891) (lf 139651667968076) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563847118798918) (lf 972878683977482252) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797105876965343236) (lf 3359063) (lf 1044953873557291070) (lf 9887797105876965343236)) (node (lf 837764100167843978) (lf 1135006072748081204) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893197963) (lf 139653412798566) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 7305631310497920057364) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 98966650126341) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959873587) (lf 112161729380396) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1022424878290599968) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7674584212968361459744) (lf 811091) (lf 811091))) (node (node (lf 12684894357) (lf 1080963975187660854) (lf 12684894357) (lf 12684894357)) (node (lf 101717107974313) (lf 8412634131997808754742) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610245066907) (lf 1022424880303865918) (lf 122610245066907) (lf 122610245066907)) (node (lf 9335178535360133824700) (lf 120960775913508) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 122887) (lf 3408175) (lf 140750106329144) (lf 122887)) (node (lf 56628540137507) (lf 1135026961925505114) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412634141899923931268) (lf 9371972923417646891086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 6493974567954688507918) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 711647915559436422) (lf 3514795) (lf 999917877820375110) (lf 711647915559436422)) (node (lf 130304007577741) (lf 1144026466142371916) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1022421578413490188) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 999917874464931860) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 131951999639664) (lf 3825410071) (lf 3825410071)) (node (lf 64324987297813) (lf 9298140892434703007788) (lf 64324987297813) (lf 64324987297813)) (node (lf 941365585509941392) (lf 936838890701586468) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 972878685319659552) (lf 1859763) (lf 1859763))) (node (node (lf 105014166282395) (lf 1135009369000722437) (lf 105014166282395) (lf 105014166282395)) (node (lf 105016045559963) (lf 8855464076158700388406) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376054863) (lf 124809066971216) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099734106302) (lf 118759873626150) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1384583) (lf 3440955) (lf 1044953873154637880) (lf 1384583)) (node (lf 7046766631) (lf 1144040758115811430) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 16912449620) (lf 1646665) (lf 1646665)) (node (lf 1007727) (lf 990888684574605326) (lf 1007727) (lf 1007727))) (node (node (lf 9731956877) (lf 3285391) (lf 127558114541672) (lf 9731956877)) (node (lf 7449485327) (lf 119857371365462) (lf 7449485327) (lf 7449485327)) (node (lf 8707854109071898083468) (lf 124809066430478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992432) (lf 972878684648570902) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738707987) (lf 1035922481355735084) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424759972) (lf 112162266251316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 140752723427366) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800663) (lf 1153029267484344352) (lf 8523800663) (lf 8523800663))) (node (node (lf 122608365592727) (lf 13691314252) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100905971885) (lf 1144016568389894202) (lf 139100905971885) (lf 139100905971885)) (node (lf 6376005665) (lf 140754334498910) (lf 6376005665) (lf 6376005665)) (node (lf 3449251) (lf 7010591507102250238000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2885787659) (lf 3440973) (lf 140751448539216) (lf 2885787659)) (node (lf 15637881001) (lf 1144052852743716988) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 9298185953719744233562) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 990900779202691086) (lf 1859787) (lf 1859787))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 925745) (lf 16912728188) (lf 925745) (lf 925745)) (node (lf 114912858300559) (lf 1022425977131155478) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419314353) (lf 140751985098774) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120407194820747) (lf 1026919680147488820) (lf 120407194820747) (lf 120407194820747)) (node (lf 135802505339063) (lf 9371927873127721943092) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564262040) (lf 936849884207251512) (lf 14564262040) (lf 14564262040)) (node (lf 2056379) (lf 846773497975144484) (lf 2056379) (lf 2056379))) (node (node (lf 11208532131) (lf 1135020364855738446) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 113263388508236) (lf 140200551866551) (lf 140200551866551)) (node (lf 59930430971941) (lf 8191048000041778364428) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162383) (lf 7674701315354766327856) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 1153025970023153712) (lf 155655)) (node (lf 12013887651) (lf 126452897726548) (lf 12013887651) (lf 12013887651)) (node (lf 139650796044446) (lf 13690912844) (lf 139650796044446) (lf 139650796044446)) (node (lf 134705812644005) (lf 972865489837752332) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476770955) (lf 3457359) (lf 17181671612) (lf 11476770955)) (node (lf 3959791659) (lf 981879287370694700) (lf 3959791659) (lf 3959791659)) (node (lf 5302214723) (lf 138553095848026) (lf 5302214723) (lf 5302214723)) (node (lf 9224444023323630321834) (lf 120960775733262) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 97318323159184) (lf 8043591158634331406380) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967695) (lf 1022413882771505178) (lf 131405666967695) (lf 131405666967695)) (node (lf 8892402629997261095088) (lf 972874286870429722) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805797013) (lf 12080021511) (lf 10805797013) (lf 10805797013)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 140752723574840) (lf 52232909840411) (lf 52232909840411)) (node (lf 208915598884972) (lf 1153018272636338212) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1597587) (lf 3227941) (lf 1044953872617766960) (lf 1597587)) (node (lf 125906229436579) (lf 139646903238742) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 1144027563506171982) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7674701295563557027852) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758472331) (lf 3391835) (lf 972891881875308612) (lf 13758472331)) (node (lf 11068532857727317475340) (lf 1135007172259708982) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921869) (lf 139654889193596) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484325) (lf 7010555462912068419604) (lf 16980484325) (lf 16980484325))) (node (node (lf 100615582834835) (lf 112160789856261) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 94563772039212) (lf 12148170915) (lf 12148170915)) (node (lf 7583965257) (lf 1022439171941974048) (lf 7583965257) (lf 7583965257)) (node (lf 2056437) (lf 972868789714862112) (lf 2056437) (lf 2056437))) (node (node (lf 12684796045) (lf 1144014369836744758) (lf 12684796045) (lf 12684796045)) (node (lf 833265998702641304) (lf 9298086854736732602422) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224362949183415074970) (lf 124809066872900) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544365527102) (lf 8560081975002093977638) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1237127) (lf 3424565) (lf 1153025970560024632) (lf 1237127)) (node (lf 127005875314855) (lf 1080989263955099748) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687948871) (lf 139651802185806) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461640) (lf 8191075022739054264334) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1187857) (lf 3506533) (lf 1153049061244076102) (lf 1187857)) (node (lf 8707655931444491223180) (lf 13825720398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 124809334849548) (lf 114912724033677) (lf 114912724033677)) (node (lf 909391) (lf 8191048005539336503318) (lf 909391) (lf 909391))) (node (node (lf 10805780631) (lf 138549069389948) (lf 10805780631) (lf 10805780631)) (node (lf 101716973740197) (lf 9371981911925203976236) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1022413883576811558) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 936852087324147744) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014166282383) (lf 927853678659469317) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150620029082) (lf 9298239977124063477814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 140751447810128) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304291885296) (lf 8191210143922015158310) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1646725) (lf 3375425) (lf 1153049060304551992) (lf 1646725)) (node (lf 7046832169) (lf 1135039056553410672) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1144034160575987798) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 972878684111699982) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 3482023) (lf 1153049062854688862) (lf 11879456909)) (node (lf 7449600015) (lf 1026940572411920474) (lf 7449600015) (lf 7449600015)) (node (lf 61028331806791) (lf 1022424877485293588) (lf 61028331806791) (lf 61028331806791)) (node (lf 141303419363561) (lf 140750106050582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671579275) (lf 1135001673023848492) (lf 10671579275) (lf 10671579275)) (node (lf 1499191) (lf 9371873829932193398836) (lf 1499191) (lf 1499191)) (node (lf 1531287650685190164) (lf 936845486160740400) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17114783975) (lf 972891879459389472) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104910) (lf 113258758045774) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341815) (lf 119859250413626) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 846754804666581004) (lf 1859683) (lf 1859683)) (node (lf 3178761) (lf 1153022671488221232) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 1153029268558086192) (lf 1138821)) (node (lf 55528894275619) (lf 139646433132549) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228259873) (lf 9371927886321861476428) (lf 4228259873) (lf 4228259873)) (node (lf 8707908163813707907236) (lf 7674593209172499939340) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624270987) (lf 3260753) (lf 990900782423916606) (lf 13624270987)) (node (lf 352267) (lf 837768497341087796) (lf 352267) (lf 352267)) (node (lf 6107521035) (lf 131956697071716) (lf 6107521035) (lf 6107521035)) (node (lf 7584194637) (lf 140752253468686) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131953274978448) (lf 8043600165833586163756) (lf 131953274978448) (lf 131953274978448)) (node (lf 131405532684431) (lf 1022424877887946778) (lf 131405532684431) (lf 131405532684431)) (node (lf 974965) (lf 1153029267081691162) (lf 974965) (lf 974965))) (node (node (lf 10403094669) (lf 837769595309211702) (lf 10403094669) (lf 10403094669)) (node (lf 9076626847213796245654) (lf 9372080995515052818484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696388194831515674) (lf 124808529936464) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304224653533) (lf 118759873609764) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 172037) (lf 3227943) (lf 1153043562209460272) (lf 172037)) (node (lf 6641602578041397330052) (lf 1080983766262743130) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530505150531) (lf 1144027563506188366) (lf 55530505150531) (lf 55530505150531)) (node (lf 8781695141208057757862) (lf 120960775716876) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13758734477) (lf 3539291) (lf 1044953873959944260) (lf 13758734477)) (node (lf 103915460059301) (lf 981886983952089146) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551661581) (lf 1022398488668962828) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484269) (lf 118759873478676) (lf 16980484269) (lf 16980484269))) (node (node (lf 711652314142883974) (lf 10603888647) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12282388627) (lf 1035922479141011500) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595533) (lf 1022408385884373028) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 846773497706709024) (lf 2023651) (lf 2023651))) (node (node (lf 846764701211852940) (lf 102263641784378) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576115739) (lf 1080963973643943990) (lf 34638576115739) (lf 34638576115739)) (node (lf 16980353243) (lf 140752723673156) (lf 16980353243) (lf 16980353243)) (node (lf 141304358953151) (lf 7674674288259443916838) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 204817) (lf 3424567) (lf 1153030368606601272) (lf 204817)) (node (lf 8486322021408760414342) (lf 1144039658604183652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127007486189767) (lf 14630469716) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110232232) (lf 7674593210272011567118) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5435957263) (lf 3457383) (lf 140751985573968) (lf 5435957263)) (node (lf 3288686631) (lf 119857371365460) (lf 3288686631) (lf 3288686631)) (node (lf 121509793800333) (lf 1022408384407977998) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 846767999477399574) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 810742499986800684) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447589) (lf 138550008840236) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 1022424878693253158) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 140750106132512) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014032031895) (lf 112159246417996) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399665325) (lf 112162668904506) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612319) (lf 15235514584) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249059056) (lf 1153035864956862502) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1384601) (lf 3547567) (lf 140750240579646) (lf 1384601)) (node (lf 12416524455) (lf 16912523388) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1144039658134208598) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 855787292823371790) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 11142328850567661961230) (lf 1144034162723766362) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 43435743043599) (lf 140752723279892) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191877809) (lf 8191210135125922136086) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111123) (lf 1144008871808172039) (lf 14698111123) (lf 14698111123)) (node (lf 34638307581975) (lf 981883680853770292) (lf 34638307581975) (lf 34638307581975)) (node (lf 12617996332616565440534) (lf 124809335144496) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1024123) (lf 140751985180704) (lf 1024123) (lf 1024123))) (node (node (lf 270361) (lf 1080977169192976462) (lf 270361) (lf 270361)) (node (lf 8523341879) (lf 9371972912422530613306) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 5903624713299868942348) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 118759873708080) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 1153030368069730352) (lf 1138823)) (node (lf 55528894341157) (lf 126452763508822) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441185969377509408) (lf 126457528238156) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 65428391796839) (lf 972874285930905612) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1155085) (lf 3473749) (lf 1153035866567475262) (lf 1155085)) (node (lf 11611234443) (lf 981883685417205812) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 9372081021903331885156) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 8191048004439824875540) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981044251920580612) (lf 3506559) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 918828887621337132) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297806) (lf 1022413883174158368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974947) (lf 999917874867585050) (lf 974947) (lf 974947))) (node (node (lf 14832328845) (lf 100064618528822) (lf 14832328845) (lf 14832328845)) (node (lf 3825655861) (lf 9371783759039157452854) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439179) (lf 124809469460574) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 7674701308757696561188) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1220741) (lf 3457325) (lf 120958897029176) (lf 1220741)) (node (lf 8412526040113757855876) (lf 14630838362) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 9371927887421373104206) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 5903624714399380570126) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 87420906365067) (lf 3440993) (lf 990906280519008326) (lf 87420906365067)) (node (lf 130304007577765) (lf 927853684028194892) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 1022407284762116108) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523751535) (lf 1153029266679037972) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 125354929872996) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 1144008871808516140) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 1022424878559035428) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056403) (lf 8191147090228696973344) (lf 2056403) (lf 2056403))) (node (node (lf 990895282450497676) (lf 12483338298) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 11585104749883086422042) (lf 119858981978166) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6376087639) (lf 1044959921408114758) (lf 6376087639) (lf 6376087639)) (node (lf 140204310257855) (lf 8560118003799113007142) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 79791760605869320014184452) (lf 3309881) (lf 1153035866164822072) (lf 79791760605869320014184452)) (node (lf 2751782949) (lf 15436144742) (lf 2751782949) (lf 2751782949)) (node (lf 1035937878814244998) (lf 1144040757645852756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893003) (lf 7010555459613533536270) (lf 893003) (lf 893003))) (node (node (lf 3288604689) (lf 3391851) (lf 1153043564356943952) (lf 3288604689)) (node (lf 3288653839) (lf 1294420) (lf 3288653839) (lf 3288653839)) (node (lf 8707800064226900869260) (lf 1022424877082640398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 7674638250666331865110) (lf 1974385) (lf 1974385))) (node (node (lf 14564139161) (lf 94567060389932) (lf 14564139161) (lf 14564139161)) (node (lf 134702591025301) (lf 102266661453876) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569923) (lf 124809066627110) (lf 14698569923) (lf 14698569923)) (node (lf 138554908639412) (lf 7305793446681575456800) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 122608365592731) (lf 1080976069681348684) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021037) (lf 9371873833230728282170) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652943790238) (lf 17181925592) (lf 139652943790238) (lf 139652943790238)) (node (lf 3260675) (lf 999920074696146982) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1138699) (lf 3342663) (lf 118760544895046) (lf 1138699)) (node (lf 15637749925) (lf 17046741118) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 16912449622) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 7674701296663068655630) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 401453) (lf 15436333158) (lf 401453) (lf 401453)) (node (lf 100949364644900102929465358) (lf 1022408384944848918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347121) (lf 120960775798806) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 102815008776339) (lf 918833288956182580) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107957911) (lf 8412697181293080428596) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777864) (lf 124807187726392) (lf 1777864) (lf 1777864)) (node (lf 2072827) (lf 7674593222366639472676) (lf 2072827) (lf 2072827))) (node (node (lf 88521290481808) (lf 13825531982) (lf 88521290481808) (lf 88521290481808)) (node (lf 8523341883) (lf 139650460008506) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 7674512144379207122956) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 140750106263600) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204363) (lf 3293467) (lf 8560226095687728234544) (lf 1204363)) (node (lf 95119098552483) (lf 1089622) (lf 95119098552483) (lf 95119098552483)) (node (lf 13356277955) (lf 9372081008709192351820) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 1153022669072302092) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 140751985426494) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1144013272002838580) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 9372081023002843512934) (lf 14698504387) (lf 14698504387)) (node (lf 16175177957) (lf 972865490374623252) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 98966650126343) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 9371864818334892130348) (lf 3959840803) (lf 3959840803)) (node (lf 5436465229) (lf 1022425977802244128) (lf 5436465229) (lf 5436465229)) (node (lf 811059) (lf 972867690203217952) (lf 811059) (lf 811059))) (node (node (lf 14832378005) (lf 12214902838) (lf 14832378005) (lf 14832378005)) (node (lf 101717107974297) (lf 8486421108292781178934) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 936853182742134846) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 140751985213476) (lf 2089087) (lf 2089087)))) (node (node (node (lf 188423) (lf 3440943) (lf 7674701319752812838968) (lf 188423)) (node (lf 6912663591) (lf 1144034161046044762) (lf 6912663591) (lf 6912663591)) (node (lf 1026930679425286276) (lf 126457662455886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659625) (lf 7305631307199385174030) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7600770206283894702214) (lf 3375461) (lf 1044953874094161990) (lf 7600770206283894702214)) (node (lf 103915460010125) (lf 113260301549646) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 1022424876948422668) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927759) (lf 140751985082388) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797333) (lf 1294341) (lf 2214797333) (lf 2214797333)) (node (lf 11363716797751741530148) (lf 9371927868729675431980) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8855378520966094717072) (lf 124809066610724) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1728691) (lf 990893083829141536) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326811) (lf 1135009369605242938) (lf 122606352326811) (lf 122606352326811)) (node (lf 105015911276715) (lf 125356540198966) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523604055) (lf 124809335406672) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 120958896881702) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1646727) (lf 3473723) (lf 140751985377336) (lf 1646727)) (node (lf 3288670245) (lf 1144040758250029158) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 17046683732) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1153018271159943182) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 3375473) (lf 17181671640) (lf 10805715087)) (node (lf 4228210727) (lf 125354929586262) (lf 4228210727) (lf 4228210727)) (node (lf 1695823) (lf 124809334865934) (lf 1695823) (lf 1695823)) (node (lf 111225344864161882050265136) (lf 8191183113528157863958) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 50031738707979) (lf 1080958477495304236) (lf 50031738707979) (lf 50031738707979)) (node (lf 9002857885867424759956) (lf 9371864822732938641460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531287650685304900) (lf 1022418282294476848) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8523800631) (lf 7674737335355692335136) (lf 8523800631) (lf 8523800631))) (node (node (lf 122608365592719) (lf 1135019265209892940) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980091061) (lf 981886979388653626) (lf 16980091061) (lf 16980091061)) (node (lf 23623090256) (lf 140753059471464) (lf 23623090256) (lf 23623090256)) (node (lf 3482023) (lf 7674674293757002055728) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033271307) (lf 3457357) (lf 14765719740) (lf 5033271307)) (node (lf 8560118009301034123428) (lf 1144052852273938439) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 126458467762266) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859755) (lf 1153030365788028942) (lf 1859755) (lf 1859755))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 17046945918) (lf 7583703085) (lf 7583703085)) (node (lf 122609573945543) (lf 1022431474689376278) (lf 122609573945543) (lf 122609573945543)) (node (lf 132506789224625) (lf 140752253534230) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120409073901723) (lf 1035926879402246196) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107859607) (lf 125356405981236) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564262040) (lf 1022431476971077688) (lf 14564262040) (lf 14564262040)) (node (lf 2072701) (lf 7010555471708161441828) (lf 2072701) (lf 2072701))) (node (node (lf 11476967587) (lf 1144027563976278094) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866527) (lf 9298086866831360507980) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 1153006176397639692) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 972881984928333872) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155659) (lf 3227925) (lf 7305793455477668479024) (lf 155659)) (node (lf 8338730055520019054755) (lf 131950455947348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796011678) (lf 8412697194487219961932) (lf 139650796011678) (lf 139650796011678)) (node (lf 128108474179749) (lf 1153009474932572172) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624254603) (lf 3178833) (lf 1044957171957956702) (lf 13624254603)) (node (lf 3020251147) (lf 1080958479173025836) (lf 3020251147) (lf 3020251147)) (node (lf 6107553867) (lf 139652607492186) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 999917874062278670) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 131953275011240) (lf 98967589650476) (lf 131953275011240) (lf 131953275011240)) (node (lf 122609439695047) (lf 1022418280818081818) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464107209818288) (lf 972878684917006362) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805797005) (lf 12080701492) (lf 10805797005) (lf 10805797005)) (node (lf 7010591510958326464662) (lf 9372026952319524274228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844703002698) (lf 124807321976894) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065756268) (lf 846777896021721124) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597603) (lf 3260709) (lf 140751985311792) (lf 1597603)) (node (lf 99517413531813) (lf 1026940570734198874) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 981897974504931406) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 990896381021896716) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835723) (lf 3440987) (lf 1153035866970128452) (lf 112711552835723)) (node (lf 97318390292645) (lf 1144014371514466358) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 124805710831654) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7674638249566820237332) (lf 15906676941) (lf 15906676941))) (node (node (lf 100615985504407) (lf 112160790339660) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170899) (lf 11543412780) (lf 12148170899) (lf 12148170899)) (node (lf 7583965201) (lf 1044959918857977888) (lf 7583965201) (lf 7583965201)) (node (lf 2007267) (lf 990883188224344096) (lf 2007267) (lf 2007267))) (node (node (lf 14832279693) (lf 1144014369970962486) (lf 14832279693) (lf 14832279693)) (node (lf 101717040758936) (lf 1035927976699134006) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224371956382669815962) (lf 124809335308356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457101795695841518534718) (lf 846777896155938854) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1368199) (lf 3473717) (lf 7674737348549831868472) (lf 1368199)) (node (lf 127005875298467) (lf 15301910628) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 9372081009808703979598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461608) (lf 1153009475066789902) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1140973581) (lf 3359079) (lf 120960776274000) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 1135020366399242318) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960662733) (lf 1022439170599796748) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194343) (lf 972865490508840982) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393367) (lf 138549069406332) (lf 12416393367) (lf 12416393367)) (node (lf 103915996995749) (lf 131952938975276) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839167571) (lf 1022418281623388198) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 118759873576992) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326799) (lf 927853682350473292) (lf 122606352326799) (lf 122606352326799)) (node (lf 9224227824150619963546) (lf 9372026953419035902006) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418639) (lf 140752723771472) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304291885296) (lf 1153025969352065062) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1253521) (lf 3408193) (lf 936853188714823742) (lf 1253521)) (node (lf 7046897705) (lf 1144046255673950320) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 1035953265466703958) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 990893082621181966) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940557) (lf 3506545) (lf 14026940557) (lf 14026940557)) (node (lf 11142112670088564097038) (lf 1035947771666677850) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 44535523106831) (lf 936830092997951508) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192074417) (lf 7674701301061115166742) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550660251) (lf 1135001673158066220) (lf 12550660251) (lf 12550660251)) (node (lf 34638441930791) (lf 1026919677798547508) (lf 34638441930791) (lf 34638441930791)) (node (lf 65427317907527) (lf 1022431476434206768) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783927) (lf 8191291205416773091360) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140627843072142) (lf 113258758062158) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516155) (lf 9298140900131284402234) (lf 516155) (lf 516155)) (node (lf 827491) (lf 7674485122781442850828) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 855787295105073200) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 7674737344151785357360) (lf 1204357)) (node (lf 29140078370853) (lf 139646433132551) (lf 29140078370853) (lf 29140078370853)) (node (lf 3825606689) (lf 8855464088253328293964) (lf 3825606689) (lf 3825606689)) (node (lf 9003056068993060733092) (lf 846773496364531724) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476885643) (lf 3342673) (lf 8191246185913173721150) (lf 11476885643)) (node (lf 3959775243) (lf 918833290633904180) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 9372026978707803340900) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 1153043559927758862) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 1080961228892078224) (lf 8855256905078282829868) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781650092566125297862) (lf 124809066528794) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958563) (lf 972891879056736282) (lf 958563) (lf 958563))) (node (node (lf 12684845205) (lf 918834388602028086) (lf 12684845205) (lf 12684845205)) (node (lf 9076653869361651826838) (lf 837769592020877366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 14497054819) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224653501) (lf 120958896865316) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 303109) (lf 3375405) (lf 855787295641944120) (lf 303109)) (node (lf 8412490009117514285188) (lf 1080983766396960858) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 8855419053356566134862) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 999917873928060940) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 140751985475652) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1026922980225876026) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 1022399588180606988) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 140750106034196) (lf 15906480301) (lf 15906480301))) (node (node (lf 819738705199775878) (lf 10604306516) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550824099) (lf 1080958476085805100) (lf 12550824099) (lf 12550824099)) (node (lf 114912858316945) (lf 1022413883442593828) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023635) (lf 7674638256163890004000) (lf 2023635) (lf 2023635))) (node (node (lf 990879889287708812) (lf 981886982408585274) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11585104751532957909034) (lf 12214517814) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16980353229) (lf 1022431477910601798) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887647) (lf 972878685722312742) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 598033) (lf 3473719) (lf 972891881070002232) (lf 598033)) (node (lf 1035927981128999046) (lf 1144039658738401380) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007486173379) (lf 15301640276) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080992018976014504) (lf 990883187016384526) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2214731789) (lf 3539303) (lf 999920077514719312) (lf 2214731789)) (node (lf 4228259883) (lf 125354929586260) (lf 4228259883) (lf 4228259883)) (node (lf 130306960629901) (lf 1022418280012775438) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 7305658333195195957270) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877013) (lf 819749699241558060) (lf 14563877013) (lf 14563877013)) (node (lf 103916265447573) (lf 139649520484396) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 1022425978204897318) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 7674701306558673305632) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076311) (lf 112159246434380) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107381) (lf 9371864826031473524794) (lf 12685107381) (lf 12685107381)) (node (lf 140202699514015) (lf 124809469689950) (lf 140202699514015) (lf 140202699514015)) (node (lf 17249042672) (lf 120960775929894) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1646745) (lf 3359043) (lf 120959433932868) (lf 1646745)) (node (lf 15637749927) (lf 16912449543) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 15435874390) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 118759873429518) (lf 1941707) (lf 1941707))) (node (node (lf 7674638256168252850316) (lf 3424627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11142328850567661928462) (lf 15302115428) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 52232104501263) (lf 1022401787874983958) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419347177) (lf 1153025968278323222) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12550627467) (lf 819754097153851444) (lf 12550627467) (lf 12550627467)) (node (lf 65424633159703) (lf 12080300084) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 1044959919931719728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040507) (lf 1153043561135718432) (lf 1040507) (lf 1040507))) (node (node (lf 270353) (lf 1080977169327194190) (lf 270353) (lf 270353)) (node (lf 1040447) (lf 126456320278586) (lf 1040447) (lf 1040447)) (node (lf 1876195) (lf 6051198665889813790732) (lf 1876195) (lf 1876195)) (node (lf 3178765) (lf 120958896963632) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 972891880533131312) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 126452897726550) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175925618933792) (lf 131955086458956) (lf 175925618933792) (lf 175925618933792)) (node (lf 65427989127239) (lf 846777894411108364) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 42334217674763) (lf 3490133) (lf 120960776126526) (lf 42334217674763)) (node (lf 12550758563) (lf 1080962877219536948) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 131956831289446) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 6051252713483388846100) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147925139) (lf 3539327) (lf 12147925139) (lf 12147925139)) (node (lf 3557187619) (lf 8043699245025388494892) (lf 3557187619) (lf 3557187619)) (node (lf 8781650092566125265038) (lf 124807187529760) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974931) (lf 140751985131546) (lf 974931) (lf 974931))) (node (node (lf 14832607387) (lf 981884783385329718) (lf 14832607387) (lf 14832607387)) (node (lf 3825639449) (lf 918834385313693750) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439131) (lf 127558584074344) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 972891879727824932) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1351813) (lf 3522861) (lf 999902483718062136) (lf 1351813)) (node (lf 1368103) (lf 1135026961187028997) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 125358150811726) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 7674512145478718750734) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113810124972175) (lf 3473761) (lf 1153035867104346182) (lf 113810124972175)) (node (lf 103915728511117) (lf 1080976071359070284) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 1022418279878557708) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 972891878654083092) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 126454441500774) (lf 1677910037) (lf 1677910037)) (node (lf 29140480991253) (lf 8855419034664868462636) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579089) (lf 936838889090973732) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056371) (lf 1153018272367902752) (lf 2056371) (lf 2056371))) (node (node (lf 990895282853150860) (lf 12482723847) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 94905178124557991190806554) (lf 9298140897932261146678) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376087631) (lf 140752723689542) (lf 6376087631) (lf 6376087631)) (node (lf 140203773386943) (lf 1153022670817132582) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1187975) (lf 3359035) (lf 120960776077368) (lf 1187975)) (node (lf 3288670247) (lf 1135033558861054054) (lf 3288670247) (lf 3288670247)) (node (lf 1035941177416278150) (lf 16107044948) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 892971) (lf 7674638246268285353998) (lf 892971) (lf 892971))) (node (node (lf 5436088337) (lf 3457387) (lf 1153049061915164752) (lf 5436088337)) (node (lf 7449485351) (lf 138549069316180) (lf 7449485351) (lf 7449485351)) (node (lf 8707854109071898132620) (lf 936826794463068174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 846777895082197014) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161576596) (lf 981879285827190828) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 134702322458773) (lf 9371783757939645825076) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569875) (lf 1022439172344627238) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 972885282389524512) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 1080976069815566412) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091067) (lf 102260353433658) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530023070) (lf 140752387334238) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293443) (lf 1153043561538371622) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006739467) (lf 3375437) (lf 118761215983696) (lf 1006739467)) (node (lf 12416589993) (lf 17046683655) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 17046683734) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 990896381156114446) (lf 1958091) (lf 1958091))) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 7583703085) (lf 16107421808) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 124807187447830) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057660081) (lf 999917874599149590) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120407194820755) (lf 927840488345157684) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091751) (lf 119858847760436) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564262040) (lf 1022421581366280248) (lf 14564262040) (lf 14564262040)) (node (lf 2089211) (lf 8560036937906308562980) (lf 2089211) (lf 2089211))) (node (node (lf 2617548835) (lf 1135020364721520718) (lf 2617548835) (lf 2617548835)) (node (lf 8523341879) (lf 9372080998813587701818) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1153002877862707212) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 7231979457584931782704) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335435) (lf 3359011) (lf 1153035865627951152) (lf 1335435)) (node (lf 99517145063587) (lf 704519) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624713411) (lf 1080977167783460942) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 118759873413132) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797121270128132100) (lf 3424599) (lf 999920076306759742) (lf 9887797121270128132100)) (node (lf 26941055082509) (lf 837769596852715574) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 138554572243056) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 8191075026037589147668) (lf 16980517101) (lf 16980517101))) (node (node (lf 10256632912558071889926) (lf 98966650806324) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3959840787) (lf 113261241024556) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434573) (lf 1022431475360464928) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 1153011675298037792) (lf 679987) (lf 679987))) (node (node (lf 12684894349) (lf 12214919222) (lf 12684894349) (lf 12684894349)) (node (lf 833265998702641304) (lf 112162400469046) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956933029675210) (lf 124809066823742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529118) (lf 6789194543922755797030) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 319495) (lf 3457327) (lf 972881985465204792) (lf 319495)) (node (lf 88859811120682653817520134) (lf 1144034161180262490) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878448541828) (lf 131955220676686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404841) (lf 7674566188674247294990) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927820697673220230) (lf 3391845) (lf 140751985492038) (lf 927820697673220230)) (node (lf 130303739076749) (lf 981897979068366926) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 1022425976460066828) (lf 121509793849485) (lf 121509793849485)) (node (lf 909415) (lf 140752253517844) (lf 909415) (lf 909415))) (node (node (lf 3825410069) (lf 1294469) (lf 3825410069) (lf 3825410069)) (node (lf 11363716797751741530132) (lf 125355869110316) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1080978823360118928) (lf 124809335046180) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9224480056518695862450) (lf 8560118000500578123808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357582479) (lf 1135009369000722439) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911276699) (lf 9371972910223507357750) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604047) (lf 999913473130086480) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099197104318) (lf 999902482510102566) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1187973) (lf 3506491) (lf 999920075904106552) (lf 1187973)) (node (lf 3825541157) (lf 16107217008) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 1144052852273938516) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 7010591488410552565774) (lf 909355) (lf 909355))) (node (node (lf 11879456911) (lf 3408241) (lf 140752388292702) (lf 11879456911)) (node (lf 4228210703) (lf 126454441230422) (lf 4228210703) (lf 4228210703)) (node (lf 44535523139655) (lf 140752723230734) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510795824) (lf 1153022669743390742) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1270046982567772170) (lf 1080958477629521964) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9002839869819446395028) (lf 927840484922605620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531270608053633044) (lf 124807187660848) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798679) (lf 972886381901168672) (lf 7986798679) (lf 7986798679))) (node (node (lf 7010483411371519295630) (lf 1135019265344110668) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091053) (lf 12482953274) (lf 16980091053) (lf 16980091053)) (node (lf 23623090208) (lf 5903597691702104670220) (lf 23623090208) (lf 23623090208)) (node (lf 3514795) (lf 972878686393401392) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1812062219) (lf 3490125) (lf 122060287737950) (lf 1812062219)) (node (lf 1400875) (lf 810742501530304556) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9371981937213971415130) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 972891878251429902) (lf 2056395) (lf 2056395))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 7583703057) (lf 1144052854421438588) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 124809066496022) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419117745) (lf 1153043560464629782) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120409073868947) (lf 1080962875676033076) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802102669463) (lf 9371972909123995729972) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564262040) (lf 124809066774584) (lf 14564262040) (lf 14564262040)) (node (lf 1711436586065756268) (lf 7674638258362913259556) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013838499) (lf 1144027564110495822) (lf 12013838499) (lf 12013838499)) (node (lf 140200551833759) (lf 1080976068271833164) (lf 140200551833759) (lf 140200551833759)) (node (lf 107598678076773038304280644) (lf 6493974566855176880140) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 990896383437815856) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p36816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c16182f307de1e9c48987dd153220fc174828b16aa46861fc83c28da71d643b883d307be2d545c4828b07ea1e9c485890f0fc61f6447e8859075e1c4c3c144eb89ba1e741db8b770ee209240fd86b1046e1b54369824716a60fdc3ae87a71216244c3f187dd11ba20fc44291a105160a045aa8b0709d6147c5ad83d30cf219a4310c0ad059113ae35891c0876f092410181fb046e13ac5c086210d8e1b3c3668247170a2d845c58b53237e0edc3588b6117161d743b785b30f4e244c3ee883f110a242c3f188dd0a4247048d051c786360eba8e0c6570cca1b7c16884f4876f16fc5a9875d0ede46fc35886790cea19cc33487a71216243c48987e30fb21f7447e885911da20fc1db85450e52182c5b48b7d0e92179c344872106362d548dc83c905f61e1c1748b8905020f5458343b796a619dc33a85a702b20edc5aa91b982fa2a621dbc28b06360eda275c4eb23571d7c5b744eba35613ac8dd8b8489d746e45c48613049207ec36a84eb23821d043a191bd16f913ae8dc8b8923561a2c3b685e90492080c358823711fa23fc3f187d91072231c469890b11be187c2758b8b237e1e82275c5e90d6208dc3688b6109de138c27586df0cce0b3c8d751c1a37247145c451bd8ce619a48de51aba3722e2430985e9049207ec35886730cd208dc8e08b8523922df48d586330c9a187423a88c70c221f8c3a091c6a39346e45c491c1170a17a435882370c6a1d0c8e4861ca3970b0c58351aba3822e148dc8b890bd209240fd86b10ce619a411b860b0e8246ac30f91c9918e1f8c8e3c8fd238b1a2c8e1c76d0efd46ae8d58b8b0da2470a8d5c7410d161db48d587d911fe1dfa8e0d1b917121db42f4824904061ac411b86c90d962e2c5b091bf0f4e24443ed88cb2382187a8dcc5e90492080c0fd86b1046e46e430e8633236a2df431a91c5170946d63398669236947162f482370d6209240fd82032372187c36591c396c247062228b6ea37f19e433a91bea3731ac433c8675118e232c3f187db12222da48dc8b850d922e2c3b791bb0f4e46fe1f183f515322d540be83caa3771b2c5b086c90b7e2e2a3cfc76f0f3d46e636a86130ce619a48dd91b916fa46f6305910f0c2146e646e88bd0bd21ac433b86690e9246e28ddc8dd117a17a435886770cd21d043a78b7d237318d434485ff085610c45ad85a909a2146c36c51b78a922da28d5c7590ede1ac48d551b58e9e182a8d9c587096646c6451890d10ed46ae487879ea32b05541d44249930e092412586cf0d9a2d845c591950b8e2dba8cac6cd17161b3c5b086c7170a08dc8ca91ab153146be35882fb05dd46ae33c867523560fd45aa91ad8652467a8d5c6b10ede0bec3d2890b12261f8c3ee88dd107e0ba432b91a98a421b7a8cac76f0d6208dc1f18a99232a0f8c1fc91a4a34f1e9c48987dd107e46828d2cb5523470a2c8d0c2fb05d1467e0b383caa33b228c8cdc90d11f94666472883ea32f20fc4728912a32b20fc3ee89130f49464e319842b0bfa18345be519181f6046a8c7c0470491463646d87eaa31710742294363806e09a40fd823086b30d643958362a313011c1358248a30f0dec1d35185820203fc39f518386460f0a8c0c32107153d7e7af845f1ec945fe01a814d00e5189e2f886270d0945f60fd822ea2f70124211848f08a145e6023829104953d8e8b786850ef2060a7acc26b04d20b0a7aacf551ec611747ac4f5588c211947aa51778a0e108c228517584020a6a8b8d17122e6115c22a84fd083a13428b9c46908d613428b8c50721d545be3bd82930d0945b6023826d00e545ae2498684a2d31be42a15167809211bc03951658be21ddc3b2873e904723ec411516184d245828b1c15103e9458602381fb0499457e023826b049d45763b691570b160ec4451871322b71f8c8acc8fd0f0d455e3b6885710be1f8c3ef88fd115645562c4858b0e22454e32a8786a2a30a4c16481950791453e3ba86a50e9e1e528a6c47900e5452e8a5878711fa1f8c42b88eb075e198c390514b8ca6195c39083af229323bc47b885aa28f019c2bb48d990fe199c3ef88d882f7151c2b5417782ee05ec0145145921a215a8a1c76f06361d741db91190f41450689185dca27f2434458453f8fb2243a29cc53900d614fa89ec51d090212ca89dc73d0b4d44e614b829921db43b42d351138bce1d2c34a9112a26f0c8c1b051358f9a1e62899c8a30a9210c43f188910ab918262f78608a2630f141e3872b0ce21e6a897c81111ea1ffa896c2f3054144ae3b786c322530fbc3d251278ede1b04243879f0e2e161a892c7750d56124c3cd87290b4921ae3f0886aa24743d445851218f0a195c1d7511f886a00a288ec7470d321e0288dc76f0f461e9438686510f01446648791179202216288ac315075d444e10a8602a22314742ee510f88ea1932886c76f114622943f187d911fa243c3bf86510f3d442e14983c6a2130ca420351078ede1e8c48787d9114a120c34d91050e36161a882c76f0d860a043d091038cce440648783a3920223521d0c3a300da0e8287fc31b076943f63b890fb8a92161a87cc2f50d860fbc20887a121ef219487ac90d121543ce34c8784a1e3169439e83c8a1df1694876c5550aae00a2875c42308b143a63b387c0a1cf16ec240844509e1191e033806d061d191632280710c8d) (ReplayFast.packedGroup 6 0x2c1a77fd1eb171644ec3bd8efe849347ac5c5913b0ef63efc1248eff87960ca45a983ed21450926124913b07f22d4c1d090631fae0dac11e8eff1702075c3638e8f05aa40b484483d3060d3efe12486b123d62e2c89d920907f22d4c3e487cd0eba1b1c5c0823d234a2c1c1ea8fbea41309245c5913b0ef60f2c1948b530f9a1b1c5c083f7047a3f128f5d13b0ef60ff41e58731065220fc5a982490d9a47ac5c051a18ef60ca48d0457982ce15e45b752078b5e135a8f9c77b06520fe41e24579a27215e28f5c23d07d63f123eec69923d61e7a2bcc67922761dec2ba857917160ff4874909907d62d4a2bcd13b16ee153c1498b0704fe1dc43ee45758aea01bc2bc483f8ef60ff43e047dd8eb61b0c1f782f50f4a242c48889130fc61f6c3ee88b1113e20fc2ef856f05da07ac08e80b103c144e63bd8987130605f42d3873d227244ec3bd83cb07920f8c1fe8b8b0ede1b0c3d2890b0fc623f41eb83d3171243cc58351b9a33620e28cfc279060944ee89d8b77061716d45b74307861601a4183513ba2760a6414b86830b661dec4c38983237243b289dd13b23e62e2c2d9877b15320ff43e08731233d44ee5b791f3171616cc3bd86770da22d842e08b77153205f41fe913b07951dfe8f6877ea40b02c428a520391461f8c46e86dea40320bc15151ff8d8647f63b7875d07ee1e828fdc6cb0d0947e624d8497005147de3b7877f09da47d63b787590d761e8230fc5e90c3d47ce2de8b6ea3e3123c42c51ef8f0647b63a28b68a3d713b43c251e98f861eea8f3c26f04d2182a881d1030f3d479625991b310ee1c6c8f1c7e311a6199a8f0c66705d22354480883aa3bf199c47e890d11a547762f885f5049522ae3ef88aaa3b70f5c5c451d98b8a121c360876f0e1a1c443cf853f0b0d475e48088a4a3ab127c8e9c49d0051474624a84910051472e23f876f02b216645bb85c50b1647263cf853f8a7e22928dfc73f237b0244213810b005146ee1ea86ad058546d64859010a35f0bf436d51ab914224428d3c1671531464e2f985f5005144a65b486ab17121d143c050118ede44a2801c75b0b8e1e7a800c8e510f93fe628d85149fef23fc48088de9ae320e4463c90d11b92166357916e9083243c3ec88a512161f8c47e877f0e22161a41ec6b50dbb1dbc3d043b785fa1b7a178c5ef0e9e1a9430542eb8bde1aa48b7424985e22e2c1f78669049209a41758b8904d619e41db86990d2e2c1c5ad80ad058913b68cd890a876f19a4339824904de09a41758b89076e0bc45c586dd0eda1ac43d0915b12150ede3a087430c162df2178c2eb17120924134826f04da09ac03880690d6208dc4c386d10d921b345b08b8517021a2c1db8b5304a2007c01380bf08a60fac1788b5509da1f861fe8a9889db1b245c286d116c20bec72a8ff909de40143d7900085e31d843b6828b06360ebc2f4885910ba1f643ee883b1192235c17884ed0c3d0ede3668b810d922e143688b610cf219d44c38767076e0f8c17d83e716aa2a6419483cb071605f40e78b7716de115c2e08445202113b62768666876f1b245c2868b0d9a2e043688b610eda1ac43398669130e0bec1db8b5507f6400c7be90050c6a464c3d78b7d1fee4004305918b0e823fe43c084ef121246bc3dbc7e110810ede3b6828b05d220e441d87e30fb223f442c87810e260eba175c6690cf209241758b0707be3d62175c24905d60edc5c586dd8eb21d745c0824516a50ede17586cd23562e02175c24904d209bc8da8b7d0d2a179c13586b1046e1edc5c586d10d921b345b08b8517020a0417b83b71ae2187446388c911961f8c3ec87db11ba235441e86dd0cce138417547b7a34e46ec5c2876f0d620fbc3d089130fba20fc3db51a78d6208dc8d2c76f237d228647b88ca8f6f092435886790cd208dc2758b071eb20f548d2457385160ba2275c28105ee0ba21dbc6330c6a46d45be4249876e2ddc3b88249040607ec35886790cea08dc2758b8b0da21b345b08b81090e15cc3db91a711420a2c1408b55160e0f4c1e148a18bd222841d1c3a30ccd469e3648b850d9a1a2c3448b8916fa1d3c8de48a18bd223245b7875f0da7111430f45738492007c10183b716ee13ac5c586d1130e1b3412791a717021ac411b8a990ece17a45b0898707fe1b4c08e8b6f0ebe11142a7861f0ae6233447288a08da70e2c1d4806702a21b4a8d3c5b716c11b4e05f81e689d70edc5bb8771049208dc8e484eb0b6617145b086cf0d962e045c282fb07de17a435886770f42242c48889130fc61f6c3ee88dd119620fc30f82e905de110c32b80b10a22146c36f44eb849247241db8b770ee207ec358823709d62d843658b8523961b4c33283ef234d472e5c286b10cf219a48e583ef0f3e244c3ee883f05d20a0458382c30592473e072830ca39719e433482f305ee472a8e4c7590eba2e041238b528da70edc5bb8771049207ec35886790cd208dc3698b5505160fd43d3890f12261f643ee885911aa20fc1d782e90e3a0bcc33391c9160e0f7c1628b89015a1a5c5ad46d3876e2ddc1e98b07046e1dc435891be89d70edc5bb87710492080c0fd86b1046e261c2758b850d8e2e0412787590da62c1c8dfc28107de46fa8e6c8e511ad4726140877107ea46fe3d389130fba20fc17a82e88da71b1c5c087590ee21ac433c86750cd2)) (q (ReplayFast.packedGroup 6 0x82c5c5923f11fa2434451922b16ee165e4688a988417082c58386a3170a1ad41d685b30ee60fa487f87a4875b082c583877f171648fc47e890d12160eb42cb8b770f421c641f4924a8f431a8c5c286b52471165e3518b850d6a165c80843ad84162c1c3518b850efe2e2c3578b5b247e23f4486890b1146240c47b88ef0d6a1aa45be87430ee6025c2a283ad16ee120c2c385978b862dba1d6c54516fa179c5ad8773130615545b78b69087e1d6c21887a10e4242c41d685971e1943fe485890d11fa48fa466c84f0f0f2394466477f84162c1c04b866d0cd21ee4397876716a60c6c5b787570f7e0f8c3548b7d0e861dcc343866f0f0e452c47e854f121a2ddc42b924d0b4d082e3b986870efe082a43ec667239a2172105ca9910ae21f45bb90ff1716242c92185cb04162dbc8018b60a48721f45bb885721fe2e2c04b8b6f247716f4919c57521bd471e3b983f3238d43fe1428a990b9a43fc9218b52a4530bd4176487d9532228c42b82850ee6025c336866910fa2e2c46887bf24860f8c87dd1c716a523462e78b6f16c2121c91e487d87ea0a14361854c8c730fa43d24097812e1a7c9194097a1f62e2404b8b070d461f122a6c90b10ae152e3b787a10e320eba105c6c124522d8204bd0fb17161f645aa923f120623dc449890511ca21f44618687130a26045b487452476197432c86b50d762e14350869d16b62df421884af0bfe180c25a846704c2082c04b863911a222bc3eb855d0a961534005523ba4762dba91cc76f247148ee47e890d121643ec5c587d916aa1dbc3ad923987d21e8287dd0fb24722e2287dd0fb16aa48ec5bb924715311dfe486877ea49f22cc2ef524d82b20ec2925c7730cde19b42d38159247e0ec4924d14511f9491e2e6924316a648fc47e890d10ae0a2c87fc31b0ee619bc336866921fe0ebc0ac83e30b4e491639787c0a48719b433483ff21d149063b983e5238d48ee91c923b16b61a843e7523f8ee61a1c3c2523d8a9e16d42c3523ba472160487d87cf0dea1a8c58383e105ea128c2d88feea4731f0c919c6ab0d5a1e343c78b8516b62c1c29182fd20f23fbc8dbc0ed0a8644ee038830ea1f748b45bb923316c2121c337867121f62e243b6922d16ee44ec343878511fa243445191b70b0d48ce12491a78b9e2a6287dd22d16ee1f645c582490ef60f5c91986ab16b643ec3d991a7078d48ce1eb87d9171609243bd92390f661ebc919523987ae1dec3cc85af246f43ec5ad52358ef61e5439583c2a4671a1439d83c2a463464c342522f920222ca916c7d917160924915c5cd15311b4e2f486d2a453172c54c52278eb21aec3cf52258cf61ce42d2477f91fa1dfa911c4450c35488631a86daa3df191c8edc277075146362968512a26b0bd42095111891e13423f1cb070d362d6a3eec47500e51f6654c83ef0d861dbc124913b130e260c3ee8b530eba1e9c48587e3116223f43ec8b770b9605f45b0913517120f5c45285a922222d6a89ac76f23dd22963bd90ef079243c4197833123a91f668db87d88fb71a7c3e647d9a2760fbc361876f0fba2d4c3ae87a7121e1f6445289110fb6227c48587e311fa22c43ce85890b0e11fc32a848709062d845ad877f17120f5c1248b6f231a0774355913b0ef617742b5851b0886144c2d786cb226946360ac85af2209205647c8814a2ab463402a50ef8ef643ba3eec7dd22a943be3418297053243ba8aac6c322a91f7691083f906521b0c3b7877b23b62ddc0be87dd0795476e48787d9114a0fe4194876f22761dec8ed83cb02b246dc2c451dba4421b0c3b787dda2760a4c5838b6f0eb61f748ed522187de1b0c3b7913b23e605640be8b7716de153c3ad85890a7e1e9a90fc47b00e5235646a8901110121564578854a43b153c2b746258c4a192a90dc7e3105d48663508700a42f1cc41e152158d6a1e7a46bc8d70ccd484e36487b8a42312648fd51d38ef61cf4197833123a6169a907c7d911fd483628f86de90831dc424186971081482e1839028a4132a645a991eb82ce47ca8d6c6af2359472e14983d3235b02b416351a5921a228a8aad13b202144e63b787a4a2631dec14c8181079143ee241877107ae44ec8a78b7d0bce1a4c5b490fb08621d2445187e310ee22f425785ff0a36148c28e8633170a2d8434f86cb0e0144a636087a4a20b1dec89850a38d921efa124c24915313efe3b6869905ea1e142098eff91fe24044334dd78eba1e8a45cc76d1216243c3f187d911fa22948aa47df8fbe22e22bcc1030265092612486830af2375c77f87c902ce47aa77fc3d70d0619dc337877b130e260c1e391a1078605d45a9872b0e620cbc3cd883f23f22e2c5b0875d0d82472a6ebc579049219dc3bd87bf17161a0c89d90a307da46b45a94579849211fc89d83e307fa0fe45c58b530eba15e45c487c91bae42241e98b070d3244122bcd13b07c60ff45c5876f07f22d4c3ae87a312161f8c45886830ef60f5c2bc8167079115e689d898713060cbc19891d123f22d6c8888b6084931dec2bc816723d6092477f8fbf07960f1c39d86850f1e1f227dfc57902ce092477f91eb22761dec4c383f916a61f243e6869f0d0a17c42fa8b8104a208f46ab4effa3d62e2c89c8b7722761dec77f83e307f22d4c3ae8dd90d0a422489d87710f46242c3f188fd0d0e44a45ad910707a6) (q (ReplayFast.packedGroup 6 0x92e023824a849b011c1264251808e094222ac04908a91166024845888a7012422944518092114222bc04908ad43ae02490ea8f7b1ddc3de47bb8eee1eea3dfc7770f7d1ee63bb87b88f831ddc3e050e98eee43a2127c047049d08be01b822e8b471de42d145a18ef216821e5c77b0795169e3bc85a68b3f1de42cf45a58ef21692892c5a922491e5e3ba8796840f17d410344298be610a205fc043017d030e02180c28c6317c4318412d808a04b2097c045025d04ce02281328263011409840c18086030205dc043017502f602180bc815f00cc057411b806a046a095c0450255182e2f7860a8c1f17bc307462f8be218ba316c5f10c5918ae2f8862a8c5317c4314422d806e08b211ac037046908c601b8230846700dc119443b807210ea21cc039087110fe01c843e887b00e421e4441807211021e1c77b07850f163bd83c4878f1dec1e343c98ef60f2288ec76d223918362f7860c8c2317bc308479b8eea1e6a3ccc7750f311e563ba87948f271dd43c952258ef248928eec04723b91f463e8800aa54302ec045808d0d094a7e02a8113100a1f9a5a4c2fb05ea2d2294ec2fb193d4a6e22a85f3084a1cfa94cc73f021a4a5e33e867b0126464a94ac38903b60e327a6cf4d2076103c7fa5293804a00742505291884e1284947c01d0ab1187635d861ca51b1a5410a82a089eb120428e84f4a0c7418c2078f6e9cf339e416a8fc6a42f008424d9216a5170a4c1e98187058d4a2624d80b901254a1e3659285891e1452941c045008e0e42932c6cb0a5a1c1a430c86110da49928adc76d22b548be2f486bf0ec24a0a90dc28b07ea486a47fd22f11fd4a0e11e861ca4371b0c2a6c76d0a99215e90d8856a2b31d0c348876d22b14a063a1927f8d22470a423c847106b239441a527d9f263abc19c903aa4f721344815279890e43f293bc81502bd3dce1f58313072a179c35f8761047a3dcc1b8863310a2187443688cea4eb0a2c92047838eda1e0a88ac28b222949ce1548684a4e308dc17982e8a4df1b1c381519b87f63eaa3c0c54f0b8616222a6c78123361532442c8e5110949b62e1879ea2b7456c42b526b921221ac20852698d8a0ba2419c2151065499e18a833ca4cb245c8fa5263919a4972929c033006e494a930c035006e0c8c1e78360a4bf0a1492048338e96179c34a82f50502180415088c111ee20ca923c2f5248d4976189839506e1496e33c8706a4b3466442e5149a2921c8241cc90d1071495e12a8d5898cb319402a525580aa31940505253852648fa928c05f00c60c127d5c6c90f753dce01b80391ee63ed42fe8faaa49b1b1c315524ba28a2192923c28105d1228e451890d11621772922d1b1095d232e46588f71105490e1948388a47f0f4c16448c391ca230a3f4c8f50fd201528a9d15300a9469e02a91a7042d48e646088f7120548de0a38072901b23e440651b582a246d2476c90111da1c823f5c7eb00a9201647d8804a45b015404c8c658fe21f9a616c5b50b6e16e46164c35984e31942dd8c34984f16f42df8c26a4570524095521788aa1462426c8f7109947363a588ef91ee23bc39047fb91f21fea858d1cd2162318a8e6c5c30b8e30ca3f8c8fb0fe146d60748072945303ac0394a279452289c03951a790461f9a3f5c7eb022a236c40451538fd223d4445513f860601ca885c2770609209647a8824949b29345278072a2071ddc880c77b080943fe0708072a1ef43dc20850fb82aa01ca858c5c518553c3614283b2921743f43a2915291ab1de436884990f821cbc2cf48d38ef2168c2d086772489234691285a50d0a155c2aa8295118f0a44014489f81d607d403785408fb3059c3d2c3d322151e86198832f23a118e6430886d1159165e3bb87650d9a1eea226c77307e6375a124d13f1145082e3b885b90c71025e04b820b16aa11345bb824917121aac91b4249889a2ddc3b8820b16aa1f645c582490d0e1e1447e890d1146165a3bfc0e903e9199e90b87ba896323dc44f444d841648b45aa420b8d0e082c5c4869f0d561ab45c28b5b160e11345bb84b10cba12045b0877f0b6617245c58523236a243446e83b68963082c5c486ad160e0a143528b7d0bce1aac5ad869f170a1dcc34387a116c21adc28f866711a6243445e887711ba1b7c5b487490862180c14f84b08f4311345bb820b17121ab458382850d4a2df42f3869f170a1dcc343877f0b6617245c586b50cce4404808477f84162e243558b5b0d4a2df45b48431089a2ddc1058b890d561a9404b866f0cda260c2d6859f0aaa10fc858444d96de082c5c486ab16b6120c3568b07050a1a945be85e70d3e2e143b986870f422e2c226877f16c21adc28f86670db2231c469477f8d0e1dcc1058b890d3e2e143528b7d0bce1ab458382850d562d6c24187a11716469c3bf444d8efe16cc1058b890d562d6c24186ad160e0a143528b7d0bce1a7c5c28773012e1a1c3358669130618cc31a8b810eca18ac314836308861e945b084fd089a113c21d8523214e17f47cc47a58d6e147c33388d509e11dfe5b7820b17121aac5ad84830d5a2c1c14286a516fa179c34f8b850ee6025c343866d0cd21e845c587b90efe1d9442e8b8111ca1acc46b47a18d6a170c3ad91028eff082c5c486ad160e0a143b980970cda19a43df87b907c61d9c87d43ad90da2182105c3ad0ee6) (ReplayFast.packedGroup 6 0x203a9dac6cf0d094ece2148028a763211419f53af8ce20f229d6c26122a94eae3a292c0a7530f141e387310cf21eea9c0c69327014e9e3fa8808a74b019c18653a3884a15629d0c48309694e7e35683d50f294e7634b8784a737040c09653998e2e19742c3539785260f4c1e15395922a241c88d53938ece0fec3dd53918cf20f2a9c7c6ad0f294e36194873ea71708543a58600a7131b0c89c53878e8a1e0a9a2c7510f294d0e9a193450f294e163a9873ea70715242c453818862180a9bfc22b06c14df61e79182a6f70f3c9b0537987a60a4c357916f0e760f229bbd1f90d094b163a992c4a4631ef43df873124614dd635393738ea618229b8c6610b0d4dbe0418028a6db1d8464b536b8ec631ca9b4c14302554d9e115860aa6cb08f41745363a35648ba466c8cd06e14d8619183c4a3371b148cd535f8c6618aa9aec7470f054d6e0998579020a0f129acc74518ad4d5e3f487fea6ab01c49a9c06d0afd15be2a3856ea6a31a0c163534f829204c29a6c8490e414d2e24785d2a69309b412753478c66182a9a2c6690ce2199a9a1c7230e561eec918c679078506060c0817f078248c29a0c307267f0bd481451bf8f621eb48df916ea67b054c2bf806b03e94cee17a8410a67305441d3533780ce150a99ac32306b94b3e1e992cea667043c0d6533184561aa4308532f8e8a4acc8ce9120a65b05cc452532b89264c22994c173263d4c9e35683df0f354c962a3855ca6471d6c3d191230bbd4c8614983c2a63f124c2d585a4a63b0c8c39f531b8e8a1e0c47f85dea2a7454c2945319915624543d153178e86470a98ac5af0f3544161eb9104a627022c06153118526460a987c22105854c062a49300a61b108421c530b8eca1b343dc53098d5e02b426b510da21a161c32a865d260f470c276879ea60b1d3447753018e8a242c8868587121e4c02981d0f50b0e4c0632e879ea5ff18cc2218628a5fb22ac2c452f782e60f22317c6290c5e19a48f392f7231d4bee27691c2a5f3225c48352f783f6182a97ac41d08a14bce959851d25e34a9c48352ef8d261d242a392ed88621574257900111294bae23d8628a5d31b343b286310c5209bc32752e784de463a972d1d70b0d4b8e3a292b2a5c31a943a78792a5bf375c28952dd8d4e10dc30452db91da243a96cc8ab103d4af635292bca5af10c496352d5811202ea969c1550afd4b4613d8648a59f0a4c1e452cd84f61932927c90b249d4b2e1e783c8a59315ac25888a6a55f4abc2c543b1862a0ec2963d1c122414b16115835aa587243c8eb9120a5831a648e1490ba3ae483c48552bf8862151c3a4855ca57b1d3c30440bd811202f295dc66f0f254ae624188c0849309242ef52b78bfe4ad62ae889711894ace34b91c2a56346743c148eb8a3a23aa92ac69724aa4abe8ce91c2a55b038406052ab910a22a2954c5af0d561e62953c7df0bb94a8635585af0f2549562a7923d8906161a911c43d09a9485e1388234a3d309e432451e5890e161a8e0c55d10ea229a8dac6d10f71220e44184b10ad546ce06f80c0a3370a0444945118cee14428b8cfd30c3242fa8a8c41d08a9450e1d188c8a24f22ac2c35121890643f288ac77123c943e6015925491a31de446850f38d8a4702878c771236543b63bd9150a1cf1db48a54f0d8eda44826ebc0432541243600a921692171db448549018ef243b247dc76f21f123e63af92228ccf1ddc33348f7809245c247ac77b21e123ce2e2912691e30fcc8a148eb8d7a439a30ec5e90c3923963bb919a91c71dcc88a48db84ee46d23c0c76f0f01235e3b98f0c91831dc491e48bf8eda43ca275c6b909d51886357862091771ddc8f448af8ede375a1d9c773076517fe2f385fe822700b4089461b8bd2186a10cc02f0431086e017821a842f00bc10b409d8056027204fc02b013d02660158098813700ac04d40a180560282090c03d0241048e01e8122823f00f408f40b3807602ca11fc03f047d045601681148893010422444478082111a225c04108951e8e3b787a2906324044184879920221e244dc901117d1fb648687ec8837243420d47e7921a1f9a446c90d1135002e46d800a904f236c41347f591b61fd2400c8db100121ce46d888c90e3236c43947d391ea1f4a416c8f51059204647a8810900f23d4403486d91ea21c2428c86d10a121264368848906f21b441b48979176225a43fc8bb10fd224e47288d683f323940fc488f91ca238a422c8f7108921d647b889290df23dc460486390c6223a414c86310e920864578828902f23ec40b47d191f21f42390c8f30e41207e47887208fdb23ac390441b90de106a0fcc82103f11f9e40f81f880ab1fb402a47e58fce01523eac7e500a9002e3ea800a8faf1f5c00547d38fa6002a952c4310d261d2425a80950592082430151298ede44a21d7c773075d0ec63b983b0876b1dcc1da47858eda1e123d3c76f0f4d162e3b8858a8b1f1dc42c745878ee2161a2c4c7710b1116363b8858c8c03179c30046038bce180a915c04524553eae3bb8faaa49b17c492652878a5a4a1a932c6a124c9472e35791ca8f4b1dec3d247d98ef61f62851c7772145484e3bb921291ab172446a52a384d2463a8f3c5ef23cd464601a9190a31701248c551bb852646ea2bcc0450af1400e3609002a3071dec8c15177809245da8bec26922f9)))) (q (q (ReplayFast.packedGroup 6 0x43940368067286138ae04e86d505f640b4076830d00da15f486f4825a6a6193204ec2fb0139131e2ba90cc843301c49eb409d8daa02742908e8d013a137498586d508ae08642a080ed01c240542778e5c8433027429084dd28561b547b4901f216e07bc2778e8301be02fc1868307098e01d4129827904e209ac13b829d1c56026486b8f991f9a415441287f2813b1b5404e84a30a463a3410c901f219a1ff42bb42199c660862746c06b00e20c3480f8477204d38ce07685428433407c2a19147204d0276a1586d5013a08642ed84c69c4745c487044c7898e388c035807108ee0c3480f4e238aee01b4033830d2056407c416c4c90a85131e81390cd1ba6131a10ccf3701ca0862263c0e50eee0c1c186941f055601c4368838f0a850276a1586d5013a03140f78f3704330c34038806d0afa3db204ed42b0daa50cc10c84c71c0e027472347fd80da4e9204ec07701661ff43f8809d053a0c1a263c2190daa176c3bb882d2806337c7418e891d1a131c739482d8eee33247158e311c66388c263c0ed08ee150c2a084b9098e1b44342857d0552191a10cd42b0eee1b5418382191c0e33242ed8e231c560ae4154941f09f61b44342421981be1b54186827704d609c413c8253060e0a74a1580a10fe608647b88f1f1e563d04412c825105a07dca11421981be1b54186806d00e207b42ed8219283e50d62bb90cc843300ac06f930b0daa46d43b3915f060e0c3414e807100da094c13c8271014215f47ce87f31fa643840fb8825007e086431b87e8a86715d48135431861a40b2a17c25b21f14cae2d5932aa85b11bc22b52858da24a12a15c5752102068c86e542982a615f2a13c0f52801439686a86d721c9509603880690a81508e10c82170c6a0e5411f542188c21fa2a0fc0ed0a825076038830ca8371a2ca0cc7472385505e33786830585132e35684bb8ea21e6a1c7c4bb09961a121c3c38f0e620e1a3b5c0db0ed50426084873e901707fc118460584ea008c8c2835700a71814118405180a2013c02982171042202c3fb94158226001c04c437586fe0dd439f541390421fdaa08c6070879503e2608438a81b03d408a540b811602faa04c0070135500e03b9402a80f1fc43fe540580ce14ea9dbc113276e0482a01c0b328061ff240cc0f902c204844088818a8071fc404d540180f202640b088150fdd152e87a91450a95219e4338865222e43d42a553ff8e761cb41c653fd8ee64fec449885d1226152a9fdc7150e3a4fe636e93f7a2320eba9fac4990b96169a9f2c27104614f868fc93b4a7b30d849e5c273045d4f16189839506794cfe0e4922381d2458a880c7ff102204823eec0390fb91dae04180ae86e7440c1b9437b8b724cfa1b9c6cb0a5a123c1b985150d424404342850f06f61c1413d846f2446192c3b5808b22a2115426a8027015a0a6a3b5c049091e4f2c1de83a10ed61d4c3d6929aa4471b2c296848f06e61454350850f06f61c14237827b278a113c31d922301b6459c21e93d909a14f7e3a4874b16d14f660a881ab27ab41fc83b85db1e8d4f3e8a488e2a79b16d481151878e320eba1bdc6cb0a5a123c1b985150a1e440435086fb04ee037c9e391030d0a4f3c14884d506f64f548c487ad0c564f621bdc6cb0a5a123c287837b22a1440e3ba87770f910dce88086a10a5a1b2c1b98705230e077488151878a5a1b2c24785130a5a1b2c35083730e0a09dc3d99101091e461c1bd93cd074d0dee1bd83772499461e13b87b3091e1f243ba8685230e01ac2348305055613528c3c48f0f661f2413b93df230e4f3603393d486e7123c350852d0d9609ec1b9851308de4f84296848f0d960dcc289846f0f661a84227863b27ca4f329f9c0f9023d4fc606580c91e5d4fb60a6834f07514fa603f80b2a793035c0668e3aa6f3204408f43738f661b2c28581dd06e64de43188769080d4de61bb840686e707743d991010a5a1a8424786cb06e5440624786a10a5a1b2c2f885ef220209ec325846f0a26143c0ee93e8a20317c429686a1091e1b2c382827722024de49e381dd0a1e45449e453798d9614b435085f1091e144c28a93c30f664f948b95101a6f21c9c2f8848f27da14543d987c90e764404024872d0e664a6a880c48f220245ca9f7c14d06c14fb62f8848f01be02ec8a8808309a94de613b848f0a26143c06f93c70f66101496a9378a7d736c46aa86191ba14fa63d9827b0c9611d426887c9220316a42ea4373a20209ec0ee87b30d0a022c05d840700d6019c06d837b06e6192c1d484d70ea61cfc2c885d4a207037c8818dd6a7cf0de409853e1a7c2192a9f2c5af0f914f3e13b93cea7c70de40a383a6a7bb2e2c3a68c5ca797022c1fc80bb01b64f723b5c48f07421d4c8a8876b0c220d149e587c8a7c3123c3d987c90e9e4f7c1d091510ed618441a293caa7bf0dec9ef5187874e461c9efc37327954f768a884d4a7b70a2c17653d984ee123c3bb87b30a2a4f1c8a884d50556020c34280bb27860ffc9ebc06f074d45462349150a7ab100c8b78304a7a707dc10b4cef816601fc67753d1856608ba9e7c2ab278d4f3621e84d0a7971dd4024929b22a21e2426853c9815a13529e3c0df06094f1601c803309a94f0e2f98454a78344e489185e0a77f0a4c9de939e878f0a4c1e353bd8e560f229ddc5470ac14ee608993b7900a) (ReplayFast.packedGroup 6 0x53ee1f483ed153d537ea738d7499ef0b24a7582c6895b1b5c68f4415882a12b467b533f80ba01642bf4415895a1ab439383df0f3616bc33e94f10f2a1cb439c873b0be217d43ba818b0342067416482c704e20bcca7580e906ba458c1c9933906ca092c1868d090f861bfca6783e327c64cfc94c85ef0be610fca6f94fb1026105465e8da319aa36a403c80d309d2200405954fb8bde17cc21f841519ca33e407a8137023d537e2f785f3087e10546864a4f826e03cc08f44158bde17c4527891710d61052527ca4f29be274c2188a04a9bf47d453c4a4f948247d452754cf8e5a1cec1c8928302524a5a684c72d0e7607140df839099ef15d469044ad8bde1ab439383df0f3616bc2f9843f0b5a19f43ca85f10bea0a7467b94d729be0b2413894eb095a06441a88d971a12362465c8d750062119406794ef0282099c3f987e9007e092c6a4542f8fe607b43f444ad83d606b40ac85f10bde535c2f9843f0bea0a746cb8ce31b1232e4232813d019e12b437f8d8d049612aca178d48895b17bc2f9843f1b120bcc25646b382aa156e23b857e895b53dc2f785f1299e322463c8c11191a156c35984830b1a12ac2569202a9f3223c45454f78be2533c2188c1729cb18d460a54df8be217bc356872707be1e5467b94d70f3616bc2f9843f0cfa53c439d81950146069c159836129be35d4a738d971b12538c2fe8d32a9c717bc5be54df8e721cec13b83a900b2051c0869192a9b7538c6d584631b85495ea7292571a81535e37d864499ef17bc356872707be1e6c2d785f3087e19f4a7887390e7617c416382c3032a02a405181a729be33dca608275066a0d74325805d00de116c23d9193074e03c408681290176535ca7a8d5f19c6352406a825729b553d609e8ce899ef53d467b54df8cfa53c439c873b0bde17c42fa8727008e3d64126836323260d741be810c99ef537c2f885f51b2e357c6ba8d0919c6362413280d504e652bc09e80f508ca0cd4089880922aa00fc01e8d4919ee0df412654f58e7617bc2fa872707260d74118807100da15fc6c854f381b6020c05d54f1806e00cc16454ef819e53b603c8098a9d717bc2fa93e4a9d3053c2bf54cda99a2e02a73cce3067234ca9f7c3a127de0e9aa72c26104b634b2a71c46708ca368a8d3c1f7234d50be01f942ea82b2014a0a54e1899a10faa6fc02d00623392a6ec0df0619536e016929ea9b30d44a5754d7807e00ec6664d6f810602fa6acd4d71ade095c6ac54d784ca096c6a254d59a4236ec2ed8dcea9a701a403383a8a9a301bc03883a8a99f17bc2f88c5718a7313c31a8c52a99b18d45c254cb8bde17c413d864b00de0ea2a57c5ef0bea52baa64cd7d1af212ac65b54c78bfa346a67dc041007a33eaa62c0b70a29530e3d987cca98317bc2fa827504614ade3498431256d52fe2a78588a97b17bc2f9843ca78717c49e154bb87261042931c76107d648bc11e9262a9731304238843a9b070c0413d870299d7350467583391b0552de238843ca96b360c2078d6ea96734c42fe8d78905b039c41654b181ce14eaa57c273046152b63a585fd067952ae6948d85081e35caa54c0b91219529e135824aa94b1f0c90954a381da1502a50c3df293f1d3c3cd549d82e205b4014549b8da2173c87451478ea6451a5eec5bd17b918962378624a9330d8ca4694978d521822312c26f0c49525620e843ca92711b42bd549189321452735c6cb0619397672e840f1cd5523e136824ca323050c8c8548d83f608b2a45c32f052e0f0aa44c63125ce18a2a43c61104ea1822a42c6a7086a1842a41c6af059138867108f91053e3fc2a40c0e501da1352219c6a10a6a10cc26a48a582e616ac452547f81ba4b52a3ec045008607a2a3cc17d23a651e2a3dd477079151e60be94770795474e39e91d2a8ef1a0c14b8299120151d61fd90e8918b10c4462547384f605441d454718926167aa37c1490afd511e1359446a8db200440d546b87a24d12886c75b0a9e4432385c54f28c91c2638586690e1123e62f488f8a8d3051409654678e7a16442cd90ef079551968e1919d23c9518e36885cf107d518645191e4a8bf4b047fb91aea8bb0c4c3b187eca8b746742c3538d8ece4e32a2cc1470261474e2d3849f23a549b63ad926ca8af166c4525455885617fa9c6c77b2719514e1d689170db951460be93f4a89f1f0c3ca544d8c6a1acc8d7544b84e20c12a24c327230a0d82a23c0ed0609511636e865f075d510e19483c2a35f1a3c8d7534da78a0c4c9a648c58bfe12bc43fc87f1189510613a8234a87f11d4220543d8d6a0fa49fe543ba3ca50e645589070f09492e9258410a86f1ddc3b3943186421cfaa15c285075d508e398835a9137226c46f53b582a64e9607581f4a6cf43d436e5353864e045c1ae521f85960b1c1108295005145c60b392cea28f1aa49b350e58e8a470a870c5390a86038428c502d88aa11448bd93b4a05704bc80fc107020a1cfa7e6c1bf0175136e7e687d489a719a433b84d4899f136c33784d2897f133c25f8684a02b0cbc14b83c89ee309ec7b84fcd901a047a7ccc6710d06135a7b8c0190022055490f4f378d3a192a28bc7530c2114462888516972b1b343e0482587de0f9c1f58b94813b027441282fb205920964128e8d80e201ac715c6d50619209604e930b0daa38ac86f88250afa)) (q (ReplayFast.packedGroup 6 0x79ab0ec4270ab1586e03580ba8c475234311860aac3319343055617a90e19343045615ac0e01c423a822d0c15584e0b383c4a887510c33c90e8ac231a3c151560f80421562b06c7710a9223b2887c60b221e1842b05c1672c095826a3b91d30795447e112911eac0f1844a43822cac0b0ca41fc83caac071d6c62452e5a4da153c2e192e5121d58068f188dcabff11bc32755fd8d461c1a427c37105d2466442752718d8e1c14938924ca8471c8ca11530f85224c3aafdc147025957e631986daa8f705f4a3d55f781f604b29f3d3e70262050c1ae418189261a840c055f58eba2ea2300c6910e861802af9c4930b45475639e832723aa169aab6c6b92ad957beaf7949d0b42168c2ab849f005157c61238206abdf155424e859eabdb124c05695eb8d5e1362af4c03700c600d403083a706b14fbe9f7835aabcf00a40249564abcb009c2129564abc7088410355e182ce577e19192ceabbb1cf42cf55db8d46576614982c2abaf1d0c62d55d584f6193aae9c2f505024a32ae8c39507ca40baae7c28b2502492492055af91fa197cad755cd88de1142910c2fb2441520e35f86352ad94f96357948327ca0b1a957c483255d48d635682932469572e14082f7223a4a3441bc83712114bee97d86dcab935064ae3d24911c550ae18a942aab370ca4acd53e18be24f820c0c77b030144562419114ab7f19fcadf409f84aa027aa1dc5b728754c8e2de9322a537012494d50f1890643c28e3c75d238d52161ec9484ab871d1499255718d1655c2ab6c68b2ad92f762dc8bdca8af1644a2b53fb8cb24feaae0c5b5249d4b1e2a492c6a5af1d2496b55b78636570aab2c6cd2b81546e34f95b694530114514540387be55929c2c13f2a35360e2f793848bdb1a8c6c145eb818e500a20dc5eb083507e62f681f88fcf17b43f348d18d4e2342ad1c0e52b4554fe13a953eaaf70f74abd556387a2558a029c27500a557160a9855aaabf1254aaf5531828654c29e9c25527a510ce2488432a9431a94a504cf78cd633da47cc6bd11f14efe1ea93bea7a309c49e853f1819a4fc29e4c0d927914f9e0a393e68c3b1d6430e48bb8d9222ea472c76711c9525623494949adf036c6b7549b87fe526aa29c47329792e563b28b94a6631d4c99852f588d24bd2951c1fb2545462e234918aa2fb00dc8be51c787e6514c8e355c3850a0fcc1d755c18eca5222adfc1090122060aadec2fb2b7156ee1fd9442ab0b0c9cac247a1a3a21e840b583c891a316bca5048c78f86453a0b6c0ad0bde124c46884d90d0a05b40b88435118d56e61f3924b2a3d56de1ef87c30f3156d61ef8798ab670eb44848782ab6307cc0f88072ab5f45141d752dd8c824b72a42c75304561884a428295052200a4193811706c156b624985ab0b454d161ed9344ab5754e431455a98a7e1e9aad3c6510cae4fe2ad2c7690c6143ee13b90faab4709c4159830eab4309c4116559f88f21bf4acec2790c9d212e476884b06e1566e9678304ab3311ac27e8456aa7f11d4a9f5373845a4dcc117559780e201ac1824e6b80e201ac735559581c2140c0e980bcab2709dc3fe83a6ab231a8c38252d581be4b52ac7c6790d061462ac6c6690cf20b0aac5c0e1017d453613c914cab1302440478684ab0f03ac2a15585864a00a2ac1c027045d560628180e10a7555fe365848f0d421a120bfc17f005128a60a28a28a63b1dec98e557d864a0c9c8fc557b8b5e12eaabcd2cf22de55de0b7816b232555d606f8dd6aae71204257557185fa4b04ab7cff70dbd55b617d86daaad711ac229512fa7d203e4897480d8ff620340598007023d55a635c82ecaacf0fe49bd549f8d4a527aab2d3970d5a1cac3cd5563a3061d44338879aaac3245c89c555f814e557614a809291e30a2c47850bb9d0e432427390baaab71b1c3145559842a3deaaabc5cd0f7955560b088151005554e0dd81c90b4555460a383790255553e3f89536aa9b1a74305554b80da01a40fa552988a254a422a410982160422aa3c0772a8d55260638e0eaa8f031c04d554580e215fa157c2af0d09550e0a7953aaa8311c4262843885971b5429c42c1858219c4165512fa25e047aa9fc6070c9554f623a843ca92f08b4a4b8230aa7711ec2bd538586424e12a9cc41d08d210e2a9bc079013554d603b80c70165407e80f812caa6705541d3553181f6075c096552f8ece1ef24a4c94b129201caa96c27b075150860209420aa4b003400a807286a70d4c1a2873ea82b073ca9254098fe25052444c88b1112201c3f89409022545a623c9168aa5709ec32555298d9e18aaa06c13d2819021e04280870d09504623a9410a91b09a4a4647eb805a1faaa93c1d125a954960a4939a8a0b13ec2828684aa4711dc2a155218da21f02a8fc3e711c554761ff918ea8270fa4142854a89970f6c265450d884210fa284c5090a1a1a1204fc09f28264f4aa8dc0f50672044aa8cc1490259545e0138023087a01bc08d551580d601a421e80270461544e083812ca457040c915551188ae11640358021017d543e12a81f70435543613d82730c15542e033806b0af554262a0853b2a0f1a8426c514d81da4532a07c471281d54163a8874f0461540e2068d5e9eb33d6412555019abe103c6ba54ff8112464a67bc67d19ed53f6022804727fd51862a49460a9f753ec55983e5154d) (q (ReplayFast.packedGroup 6 0x5e5e33c91ac8c3f1aec30f5149a29250aaaf6c5ab2bd946768ce9382af2b1d9cbb65619845a5854b0c579382e64b3aa8dc5ad2a355e46b1a850d0b4d5e3eb6f8910af1b50fc22084710e095e2e341849d093e53c401457898b5a132a305c74f0c155e1ea09882eaf031264bc057858d3e1f0c3c95783881e409abc0c5cb0b455dde34d9776a07f588481f4347868e1cfabbfc4710a1d5df62cf81970b4d5db63de976d0f814d9614082f526c95dee0b985ad07921a0c2d25779806e00d41b057778d8212049fe57758ea216b43ed57739dfe4ceabb8c5c92a415dbe8a2942aaedb1b243e755f7828657dabb5c3ef2eb14b0e96187a2acd30f2c39887c0ab571b1cad551e18bd21afc11e91e08fb71e5c3ed879aa54b400446185e70d2659a495251c9a3924482ad5c63b2b561822bb4c8ab22415d9e13b9338a2e31aac2d7879b0e5645c2b69d6d3259d5d962ba905caec716a43cd576191de475c9b8575f8d9614b438247218ede1c82baec3d723d50ede34783b6ae6f1dcc88b9736aeb7170c98053198b864c643c057598d861b72babc76924995d560b995acaea709a412557518f9a5cfaba7c311075d511629f91e4a7f7216ca224721a7f61c8447783ad288b2444a2253fb8cc64feaad9d5b311c5559e0b3956688eb11d4a5e574d839207540d64f59859207ec7ac574b84d60c129bfc5e9090e4dfaba4c3d702e64492ba3c17326f55d162e69722a83b01aca0e57438b9246d2aabc76707fe555ab9fc6ab2e7d5d06013829aae7f16bc1eb8798ae7b05cc877573b8ece1eeab9cc76707fe3eaab1fc5cd07fa05f4b1f5737ad8223b2b9ac17307f64deab99c5cd2e6305a4ad6572f8d4214b4b2a572d8a5a5cae24784d4ae5315d483457278a5a123c984572587b20c8c14995790c4208843d0572387fe43a2b90c47108815c7e087815903615c7684b840d20415c6e0ef87b303c109262db82492dd54ee6079813727715c662e79520ae2f10ac998571587aa4c82b89c2fd060e15d4810571181e64ee2b87c52128c316dca30570d82a607d2b85c3d72b770a4cadd5709864204641ce835cae0f0bec34782a0ae0b1b3431457038f125c062ba907cac630becb185077a0ee1e4486348d991b255cab7fc88f116d5bf62e78b94ade30becb7856fba22e5b041d156f990b64902b7bc51d0b6e5bd64519120ade700e401b8610ade31ae436f56ef87fa5b3ab76c3fd0fb15bae2db9278add30b04b73c1a706b14b5e2a492d6adcb5344969520385f61ae490156e382d22bf2b70c1fb05895b7e43a855cace31a6496082f5050259c448256dd8bd21af42438892adb708dc92656d98862157299dc3eb26755b5e203937cadab1cb419483f92c0a05e4941817523255b4e0b38406ada3051c8ed52c5a28e1bec96256cf82ce4deab66d5390c11452e3b683e506361d8c8a556cba28a5b02b64c67b0e7d5a9e18d87452d4d475619291d4ad8f561439f56c58e8a1db4b61c5472cd95b06331871d075d5afe24c85a28fef0e643fb809aad4f151cb5356bd8fa21fbab5dd67f1fc15ae60198035035d4b2e19192caad6f1ca42d256b582fa58123fbc8550fed5ace202838aad632bdcb57d49b187d5ab692492c0ad57120444956a98d8a224ab41d3e902825a0ab53c76321cd5a9602380490c615a8e34182c4ad435a843ec8af6ad430ff457b569fa90a305a543c2f5150d2cde17a8b36ad3b110c30f569b890612cab3fd67f1ffd13ae59c8c7d047a13aab4cc1592bbd5a5e0fd838cad2b07ec125569387f64c42b48c6a90c195a3e1fd9396ad1b10242078f52a7734ee408f568b81ea044a2b1c02d0062158ab44c6a70c195a1e1838feead0b0ca41fd939128e9510e1fd9442ad07119c9ab565dacba0ba2b36c5e92cd95a063b9831b24be1d8c8a4567f88163ccab3ec3e705160ecab3dc75325b959e63639590aa1b157444b881ea6ff1af48f152c587b21d4c998914704564dfc962950d08ea0b04054917eacef009c21a9606aceb19941d95673887a133aabdc6ab2af53d2e2078f4aace320d4151566fa49650aaaffc62b2bfe18c2b36c75f11dd4d7e8cc888f05d21b6c11b935eabc70c94af1566b8d9a1d94315566984fe224aaf1c2912bc5599e3378683059159962109658ac1f583c0c15663806e00cc1605661830603f40db565f8156029405d565d846e18aab2dc51508fe224ab2bc4a50dbd360e99891471b061084b2b5659a662451cb2bc4750871595624784d6aca700940c156518212060a9bfc75326fd593e3378704a2d71a848b5552d828e54b2b26c06d00ce0c12b25c0e5015d592634d8892ac8f107c2505311879a4c42906c6b7241959160348067074d590e5c4839517915906a3b91d30791447e3a9911eac7f0f2c33c86830f8258f639785a6909717a43b0823d109558e62a49638ac77230c80092a4ac73120c2c656378cd219dc2685635883e10fab19c277074d11ce239843cac631ae436d511f8d4e182488f860aac5f581cb0a8438ac5b107c21c562b8c16183c234841d0d4e10e2b14c2f505f62d2ab13cb8b072a2f2ab12c14f0235524e136824aa5d715eca4992eaac4719dc2d3544d8c6a327244dc6890c6a513444d938aa5bf19e433e868325bd5886b10840908163cc2824d0591db615a482456219fbe103479d561f8a9216320f3c0450086) (ReplayFast.packedGroup 6 0x5192c35c54930d562262e791b4a90730dc3448751013a173c2ba948318b6310c29092032dd5520e04e85cf0b6630dc34487230e824a04482890311fa223c43a91a53112152493c94832c6230f4319855d0d9a165c31585fd07fe4a8c7ce58899842621629096f0b0df1f3cc42986f14be298464097b72aae2fc4ae78bc2b0df1a449408905111e61bc04e96f10b9e148461858858f9e327c642986f8b9a0272c35c5b728c95cd62279488986f61ac3a9988f167e1a64c3788fd228a2414c448c93310a2ef4627876d0e460a04b9a8c790a9230dc5f5943b311930de1f396c115de5aa4a4d8c36ae6b1d4cc478b3f050261acc3788fd228a62246499885177a1ca4b9a8beb07ce59f4b6081593115623ec3788fd0ea66224c428bbd189e61ac3948c932d262fac8a291a519260a2c1f3967d2d820564c458c7915de526cb758c36b1171db498f8c110d2e5e9461b987f8b9261fac44c75315de1d4cc448beb310a559c5de58898ea60fa4c358c4f0d860a2c2a59888b10b1d4c391986b189e6214c45986f11fa4694482888f311e1b245778a4714925edca31883f18f230dc2d99278b11f323434596f10a42623661b946315dd622e3a98c4f30d6324cc43988991fa4e1ac43d0f523fd62163a98beb300661bac41d7732581620647e8782b0ff12642d35865846e6192c3ec46f04ea193ac3dc68b21c961e60ac967cabff4a8c11395fe8de31bc4342461f808200fc30f58778e561ca41e7817307921a0c2d358758b9a20fa87ec549120623f443a91a50ac24e0c87e80f502260204c39d277100561c62769386b0df1d043c1986ab0db59343bf586b8ea61d44648586981ba02eac33c6c10b8a1e7a3c0c5c32b521e02c2cc48730b161961c9838cb0c72414447956cb0c3147424092eeb0bf1b44287585d88da11529cac4990b92167a420c841272a1e8c45587172fb9616e45988b123ae43d4bee87170f455946ac496509fef3fdcb7840898112060ac2cc6c125c9615e36192e4b0ab14742dd85dcb02f14742dd84dd09464364867950b302d614e2da85af21b161462de875b2429613e245848d0015613629083b6b0971f0cc24c57521b9611e87a98458d861e7ac21c72f308305a49fa579587fe5e52c1fd2b1305154be1ff952ea60316e4980583d86261d34476583b8b724722c1cc5b92272242c48758378a921582c1ac7050e121a7c3e4583384d660c6100918ea34f09548d3582f8f921c0ac16c5490ab94e7e9cf872b2da55cf6247852d09a1450e8a1922ea5b31dc495c854f25b123d647a85ad2e79002e005881b02bd5b4eb699396b05714b43659218b053153c2e091e4b04f180491c928098cb3194a775825911e2172b56d6ad24bd608e2418892b043153c8a5580585e2523431557b58bde5ed2bbdc3d72ef54dfe3b8937eaf6f0ff4bdb517187be45c2b3bc6a72ced45ae3bc916aa21b16e488653818e924e0230fc7590c3d5cb6350972cadab19f4b6a55d78e92575aaf8c32b2be14e2e34a938aa46b0f5491a48f58b5a0f5c0b983c90e56601447a51bf8ef646fac0fc0690c9d607635087028fd704f43f5581b8d2655cabe3c31b2f8e49d243ec28b10fa49d2c0cc7232949605e23b853aab6b1ab4ada57058eca5c12c0ac47f0886173cc09c52d0a1d604628d84d6b01f0e8482e562ba54658aac06c20104a115c6020803d0ae1602e35296f2aae710c4ab95797acc61de42d59796b01318ec306580790ae0eba46cc48111b155ce28e9572b00b19bc3cd5803a49249d2c00c0ad05815ffe215863325795ff68d296eaaff71f3497057f9826e4ede07993b6afef445cbfac28b075d4836346920cafe71ecc2ba9096aecb0e84bb257f18522463abf7c41d08755fb62ba909cafd71b2c28957e98e3648f2bf3c5230d1a1b7aa2ac70509a218cca2a57e58a3617729bbc6cb26ed20a64148448ad571a5cb5557e38ee61b0cbf0c28b11255f663a88796af770c6c3b985b90a925eeaa22d7d90b8a5112b66c6c72d994d163569344afbf0c6c9fc57dd8b7248f2bedc5bf0a421772becc6c10b8a1e9a95dc5a10b461ca495d42b58cde19dc38142a7854e0ad4342462d8d8e18b2a86c5e708625432478c6c311e15f5e052849509ad5f560a1812eafa70a4c18252fbab4e4beabe8c28b22b55f3e2769280ac7b172424c963d2e855f363518702a2b7456c1d757a78d8e5e9abe5c22b2dd15e5ebcb816ca6b7073c9ad53158d564c520efc0450086077a311c7230c455b3634e863b2d994ec69d88902aec7124c2d497630e52167abe4c72311755f1e11e885b109a0dc2b66d6cd0c594bfe24086d925fe13c2be2c69f0e9e56aa9b8c90311fa23bc8d29370af8705a4bc057c1828e04babd3c69d2f4d5efe23c853aaf7b0a2cbd257bb889a5d84488865911dd51ae14293ab24920eba8c1c3d1230619c4a3557b98ee60a14b24c4812c915ede2e69478a4db1e0429f926caec31dc43cf89112ec2243abdac5f10c8a3772bb1c6ab2ec55ece3e188e4a7f30fd4361828b27f112ee1ee84baaf6323bcbd7c8a70b0d5eb68a288bcaf571d441ee8794af5355d428957a78c761c0abd2c6c50902478ab54c4872d515e8e3b387bb0f7a1b442e957a18cf20b1aa38c5ab28e1182634e8608af3f1a8c162579d920621d42b0579b886a10a20b8c171093e169abccc6a3058d))))) (q (q (q (ReplayFast.packedGroup 6 0x466c8d28b272d32162a535c75305f230dc348874130d51fde3a982f9186e1a443b685e70e82470c482878185165aa23a9c2f9186e0cd43a0878115aa4a0457087530fed23c69408867920621d4429c5492db11e063c082f9186e1c8cc3782f9186e1e04a4d83350e82214cae78753175d214e17c8c370e461e049409463066a1d045ef87f78b6a57040f690fc8f030be461b83350e82308456287812dde2f423c0cc290ea716d414585490d220f9c940890b2b82452c8ad8903113a07b438c88750ade5c442b043cda5ae2f3217cc75105f2329457d83cd2dde2fca1e6c7510c6e0be46528afb079a316c61b85e70e821ca43b9875306361e046429841188631d42a3876311de22d4c2a973318311e0618d87730ea218dc17c8ca518b630dc2f3874118ea15243b188ef114e583444e85490d9216d496c96eb118215ac60c981518851d4e145877315f61b2462d85e7066a2f241ff949b2e465d1462185b3190a15d424396eb0d8a152445488a711264b5c12488750d2a30640f581ed0ac22d34b88810f07b202b4774858f839e06b21fbc06b00de07d21e6c75105f232941f38bf32dde2bea17cc75105f20fdc1fa8afb1792559c5f942f98ea20be457d43558a5a123c36592870a1e597ca4a972c85f31d443fb8c850b721d4417c8bf3186e316c3a986c30fee32141e68c430c6e1c9c39283552afe0a5c14c848f0a9229b453887410e561ca463a875b0f4e1e04488815910ea12c499285610ade15ac215810f023a110c08693b2879b15243b785e70b8a121c42988930d2a2d3414995df079a46840ac858f1791214e2e289130f4e1d74ab38bc88fef1fdc1aa919c8fef1d4417c988b17e51f16215972c85f31d4417c8afa8b8f10ac99242f98ea20be45e483550ea2316c3a0872911e259740ac931f19090d5e0b4931e85f30be41aacc370ea230643498c5b08621d4c2f387290f8a32142dc92d685f30be41b287510d861d4c61b83350946152c433882f07b22d3434a82f505420a8c9fe84130822097c03e80cf03da1fda17cc7510f3a1f2417c82f306aa171c1b287510d861d4c5378a6b066a40ec4338413028207bc42983571d5e5c4475981db236a4222429d03b066a0d647c9811904be0e64429915508b615fc84042f986aa171c1b2875120223d340dd81c1038a0724759903b1fea3c2c739908902760be42df912ea0231d44772c79d0f913ace3ce87c91dc90d563a885c706f20d943ce87c906aa23662ba8efa86ab0d543a8879d066a1f24759813711b13aceb8888d98aea3af22e3c3650ea21e7419a872b0e46171c1c583550f923acc9dc8eee8b8f1d443618c5b0e52047463a875b0b8e1e9c48884b10add171e2e185c7190a610462147c598321dbcc208c430d82147446c47538ea21d4c1408b4c8b1f163c3ae95a88ea71d448088bc90eba0a2c5f995df02b24c441f183cd0c6e1a8c62d8753190a1524332865f04fe1dbc61b87270e4a1634a2287c5115140463a8828b17e64c441fc8afa8f8b4a94621957f18311d4e3a8828b17e60f3c3a8828b17e61cac13f92f68c6f18dc3a98c570d6a4a74b018c370ea2316cbe786dc8ea71d4c879929d0c6e320435a8c3724424a0447e90f50dba1d6c6304753a02216cc3949471202218dc2de8c73186e18dc3ce87510f8a40442de97430b661d4cbc78bfb0a722b142188523214e05a4bc8578f8e5212642d3816915c15d6e31a8af4ae8718dc2df9010a44340443a88637236b16f463a50118c6e30dc3a88741244240448da8c19086231d4c2885472f1d46d63a890112e86488431b87292f76310c57d91b5122a1f7cbad9470af771d4480897430c6e1e743e2857521be172c57d575b8b965f6c6215011986e488434490e50c6e488435a88fd21ea4042ba1c63724421ad461b868921e61d4464290e511fa43d489c929d87de18da910cc370ea2327c348863721ca23f487a9221187e400c63952218c6e1e743a887c521e632042ba90df221b172c57b50f38c6e43cc8868c5726ae31ca886c6370b72488431b90f30e8244346245221a1e618dc35a890b121e4042879c6370ede30dc2f3875118b6327c34486b50b72488462184870a425bac4548885111e43cc44952458d1210c424191210a464912910c6370ea216e464f86b5253a32649138913111e4882b2ec75d2f754a7636786370ea216e464f8c370d12316c2a48723193e1ad494e83ef2272244c4879199111e475cb1885870c661994b2e5221986e1a2491053578eb65d6a8dac63707de44a2539c6b5227118de539988d0c6e2b1457b893d12822b5461b93570d221d4419a87410e461f3c8da97430b662b8457490e52b8207b42b990fcb11b30dc9ab86910c6e2bdc35b85212502241444782fb0dbd622e3949328a3730a2c17d928123720bb2a41c52125e243929abc637233b1d4457d4a779fee4aca539c63715f91f1e8ce90e48c6f520c6508751194a30dc53b8a730ae61f1c5fa457385f61ae43b686890bce0f9c1459281120a23f44849199111e224c8a2886b0ae64f6cb7896312cfa1044209825b019a138431b93e902824d5a3e3d4830ea21f1c395988d07f2328417d96d331156236a418ca105f61d443e3931131170c1c1e78ff4b0df526ca318ba92b9e2f62a41cc370ea21d0439187cf30de6224a418c3f18ae327c2db85490d22) (ReplayFast.packedGroup 6 0x23f48d287cf10b25a7c57b882907fa1edc3de569f8f9e0f84844967590522bdab36c77128761c6cb54537f8a9e59b2177cc9f05de2fc442c9157adde2bda42ccca107de22e2177c2ef168e327c8ab885915ee327c1778b4722ae0f8c14286992e8623f48d28829172a325c9bf8c3f22bb1b443e787bea2af0a1457b88b92e8623f48d29145075e1c7c18d91e52d5e2f0a45ccca1271213b4ba142ef87b22bdc1778c9f0f9e5d0c84488fd234a43d49c48ca11053173c6399829187d0bbe17781592bbe20a242cc3e919410bbe64f82ef07c64c44414c3e717e10bbe52f8a6105de2fc419192cf02d605bc8c9969f11724e2465088290b1622ac48390e518ad20a623f8483090e305c61f86d110b10bbeb4f91572cea457202ac82900a90b9e177865f05cd5a7e5308a5f0d221a5cb4f55c38d7e570abddc28507ea1536361854caf231c6c8f253bd8d5a0f5414993bd0f355a7eb4f8c8caf1f0e240e6838caf0705a457b5743a6b21e0a8d5c6d10a31233e5308a5f2aae5edc5e1927517e121469408c8c8f6f1d9c5e18c730eae2e5464b87bf0d621b4461f83eb047a1b4c46787b710a249745c29311248e2d1a30ed1f523561872305c63b0c15456e18a874722b51b4e3af86d2ad8f0be43bc867b093e5b1ab64c7792d92169a390c5470eb61c8253bc51f14ed5c463ac87a6adc71cbc2cd87b8848f091cad256d987ba5f6295dc5ad25755b2e3b097c6a60b15249825699893602e428c51df8ee6470c48288fd2d961e02873c5e70d22477c940471d8e361c3c38a871d21cd597ea8f98252c6158ae2f885ef0c95588e17c83dd0fb54fdec4388fc8e1b0a141f4854d8a9a1c3438993f68e1b1b74386854ca62f1a4c98b561f8d3e5eaa3a8c8ab122a22b41d68750ac1b18c431584232b99570e1f89275047a496417455c185f24a8c8c7826d06b556be13a822eab531d1cc4153678d8644d477f88650e1a4d9aad3c2f906c20d741399338aae70a0417a91e0a68f162c2c4865d0e2e1e9a369c6bd0da51b6e3c793470db551c636a87cca7671c7c38b871125f70fa4ad392fb2b5e470a981c4930b52554a97cc2f9006e00d41af52f78a5e5312952c16725954a7617c9353022e4f2c89b5221955a16d4555521bb0fa18c290cc5db212146e6291868d2de146d67f68791204118be31d862f2c5618aa025c8070fa6012c08951a78b6a16ec61951a1891e604a8cec03f234d466e3649218a30f0f64c0050fdac461f02879c3c128ed3bfe9608eff2269429eb7785b5159542163639488a0231dccbde500d83fa0a6a7c9c42b1f0b13440d584d49e1715d4bc14ee98f921c1a2b9c6b90ae600ec8dc4c4b890623046254eb38d061342757d00d0bfa3e12739c26b061930de06f974a94df10c497192f92b85049e093838c91e31b2c28747f7854a034415047c5a34a4c0a29fd6eb0a7e619a3a9c72930811c9634a919a8adb60acb9792652e4e03948cf44df87da22ba17cc2f9186e137c34887410ada486c17c8c3709be4a0447e90f522561c94558456d85f230dc26f928111fa43d42b6912a8ea30fa4272456d85f230dc26f928111fa43d434887410e5216fc2dc91ff243615b43a98bd08adb61042b68be48e4b137c2d985b930ee2ba231bc4ed227117fe3ad8bde89bf137c61b82f90d221d4462e8a6f169e39cc48288fd200246942ff8c452ae65bac60d8c870f920f642d590848bff39cc48288c30c6e137c5378b4f05f230dc34887510e821c9c39287f72afe1f2429686cb0d461c04932863305561f142ff47f789be0be462e8c370e821ca460d88f10fee321a739c4df05f2317461b869121c929be17c84df18ba30dc34890e50c6e137c5378c1b18ba30dc17c86910ea21c9c392890511fa20d48d28e7308563abc64396eb188a55fcb96827f012a0a8c17987c924c93abe7578e73085623f48d2863709be29bc60d8eb32dc6321a759c1590d423174b75961f188a11fc296972d032a1342757c4df14de306c394931e9ce7137c3a08c5d120621d49928c7694df0be426f8c5d186e1a443a08729117e23c44828c87200255cc62287f7b0822bf23a9d567174515b6ab391ff1769139689c87a30cbe461a26fc7f70ea618dc36482f9186e137c6268ad52e8a573c5d444df85f230dc3fb928111fa4514c3c8a6f0c6e1b243a08335186e179c17c86910ea61fdc9408905120621d425889070fbe137cba28ae114de18dc3648741066a30dc2f382f90d221d4c3fb9281120a240c43a84b1120e1f7c26f97450e524c94218931f1571137e1b2876d15d2526cb918c310b6631842ee931b0a8e07b42b097110ada139426f97e094df0be43fb8753186e1ca45378e732b9e2e8cc208aa29ce730dc17c87530fee29bc394928111fa451448286910eda179c362828b2b9e59f44498aa302b211fc2e685a694df573c5da47f78ea61ca43fb8a6f17a22f94c208ab094df1d4c3918a6f1862518c5744a6f82e61c8c31b86c930ea1ca45378499158929be2d385c9158929ae2e4849902e6169a3fbc7f70ea630dc17c869125022414800957314d62f945589733179929ae61b82f90d224a0448290012ae61d4c31b86c914d6622cb778ae894d71c8c605987515711fde3a986370d921c8c6268bd930ea2b523a9cc3705f21a443b685e70ea6121c3fb8a6b17b216dc940890511fa)) (q (ReplayFast.packedGroup 6 0x289442d937f147930dea80915729fa1cb439d872719d60f8497c835f031e045c0d29297186e53fc1c44ceba4a254048ab94fd2cea19f42f785f1079e54c4b02959b060a4f1c03580e5252e03ec3258ceaab3709e48c88ceb99d62a72a98d4fd0e5a1cec1dd95770712017cba541898be217d4a9894a7031155e66cb86fb1b310626a98950101d2455ca7e9675245e1cb4339867b0cfa1cec335838903825ac40c48405060a53c4abc4189aa02070407481892b361012b58c3e303d619f439d85ef00c60c0413c84052aee0f24965819b19d62c245bf8b8d0e863bfab57c26f049558fe1e583e0aa631f24917872d0ce61cec335870701d658fca98838d1b0b05146c2563f8e5a1cec1c495318ce617bc33585f10e0e1c0c23c826f0c95455e917915729d65304b1f5157806e1cb439d915704e24774a988388a2af1cec39396af06ba59d433e85ef0cd617d46cb91572b5d5abe91786730bde19ac2fa90ff07b256bcc1754b5a96a0e22697cd2f0bfa358a89fc5ef0bea00dc138913f045d54c62f885f5294e5404a7e872d0e7617bc39394eb21fe4f441ae80fb2bee54c4bc792969a5b34b42fe8d4cad4317c42fa94a6aceb17bc64985f12cea326a8c6d4fd0e5a1cec18082b723ba46341c45675acea1f2491786330cd619cc38085f10bde17cc63b8d9921fe350c2fe8dad08e210ec8a8852d1b6e11146225675acea48bab4fc29f197959d6319963f8cd619ccc17562388e252f2aabc72d0e761ccc2f887272a1b11ac94d526ba4d64a02a80c5f10bea529c9ff54ff83ae1012a63d4c71a2152d66c2838ca89b1d7c96c518d8e5a19f439d866b058a4db4180838d080a46349d8c12903ae4a5a9b6c67d0cd60b1418091dc992b513464a536b867234f2917c7cd245d35b63c88d6ca6d319ac393819f03421e6a917c5ef0be21914177922f1bb933266a18d73053e33226c2c1c103e933b66a18d85067233b29a0c72d0e721cec3998727038206ec94c522f8be248ba92ed4b51a4d48be9148635193548a62f78c92a3571cec393835f1a863614676833917154636396873b0be217d412583892f1e10128abc2c703324436a808d16a1ff17bc2fa82b121fb09c411744ad9a4e12b468a50d5850a0c54207840b300e4a32423c3150e960a1410a928d108e0cf2864cd3f0bfa369a861c67b0bde19ac2f984712183135c21f4c659a3632f468680cf027a3192747c10329fd34666bb8d61081e3462712c4792c55386633886790e053836074910a994311dc87f4c9fa762470a64bd0cf1d16139c8604c8d9d0613bc85b4c81a1aa430c2738e8e98e712648d54c578da2123c28c4c3f8d960124021848f2319305e36687652d492fc6365866f09f21c025c2c46d08ee143a5a3ce0d1c4a38641bb826d231d2bde140869907de1b0c3b78483117e241447e889321ea1c54bac4a61850248a24f7c9ef13da00a252fc17d2c7e1cc439e90fc917303ec9b4482995d216e457e42ef90522fc41778c8114c2297c47a8b4715ee0f8c4148bf105de32045308a5f11712bde4148bf115ee0ff465085bd18e52d1e5a3882917e20bbc6408a6114be0fbc5c28ca0968f20a45f882ef1902298452f8b470b6623d445ccc9f11722e16bdb8af6968f20a45f882ef1902298452f81732c11233e356879a9053315c4148c9f30e2233a414c2ef190216b46398c570a8e20a4650875b0ee65fec64685e70e922d1c5c2831511de24444674bc38e9254325a3c8292c45233e4678829194231cc1778c812006443461f48cf9052328463985bd0aea1f3486f4829968e1edc3e7882902b20bbc64084930b52233c2d14b4785de32044678c1718e61edc414815905de32042ba8bc310a313742dd851d0a724322414c8290f6e0bbc6408b4710a22f0e61f84990b4616b43e7485190a216ec6394b4785de3204467c5cd15ed21462ba8f14909b0f9484c482985de5e0c64047b795ee0bbc64085cd2aae4c2c5e18c9726da233c1f8823d0d7e217442d83ad23321e1c4268909248e48bc92e8b470c662e149a2914710a2327a177c2ef0f6e32842dc88290b5e315c60b91211156245489548298f6e0bbc4148b471feb1f34ada482990522fc43db8ca10b723fd482fc3e927113fd64148bf10f6e32841778ff52c462e127fac90f222e21661f4942a90531edc65085b905de0f5ca4f8c8d18ae4b5cba88c168f6f20a45f887b72d422d1a3dbc7b718ae0bbc42c85af182e44844538875115220d44148bf107ae0a7417a83071fea16bc60b87890f1a417c8ab8b84a0bf1a6c17a82810e9a574c64682a1041218442e38c7290b30bbc4148bf107ae1edc42c8c172af65cfc82f8b47060e0bd47f7505fae16500c5e187b320bd216662b82ef10522fc41eb949f191a1edc96b4857aa3e215cae948298f6e315c42c8c17224246944588829178631ccc2a96b090b31edc17785af2af62164b3a8b85115a0eb4a8f4859a1060f7c9a08b469053315c3db82ef10b216bcabd8b850e9a20a282fcb8506ca0e841ca905e90530c6c62b85490ee24dac2ba8dcb15ee436440f88ab1051216662b87b705de305c89088ad234a0eb44588c730aea2bdc92f8b4707be61542ee85df187e146c0f585cf27a90bbe17787b78b6a31ca177c7b7168e0bbc5c28c9f10b25d0c47e91452d42547c5f847b785de2e1464f829d223a) (q (ReplayFast.packedGroup 6 0x3061bc8d9b06ca20ac0168d47194e341c6d580c103ee34d4a57834d1b110306170823f19aa18640ec80c10a163682683cd4706f2366c0a3803f04f60b8466a82d303b202ec6b1800d0106549465e845b1a0e1f92653c25704b6358c6538daa9a8f051c02285ef0be201ac6a3825504ae096c69a8d631b5644fc9684d47818a01ac01f85ef0be21f94698cd032a5636aa645c365101e322a68cc5f10be615a46d2985d1b41344e1be83651917293c67c4c7f807e096c3f2418981d206241b5836719f236146cd418981d20e4c11b8da502a631fc3bf8d13031233e49dc8c8a831307040df8d9b03123352689c72d0e7652d2683c0d3018e368c66a80432299340e22d846119a74f0c6d04ccf81d23612666c73b0e4e43fc1ae94ea996303cc94f4c7f866a53ac63f8d34994f17bc2f894d71b59322e672819b1b1131fe6c48339033633925c1cd1b168b32f4553c19f1b11297609e811294b730ec14e8098934b103c6b142db82ca464a0c4c5f10bea0b841288d4c82f305e41f582da82f306244d289a705b60f8c33e873b104a0f2c0bc8aa685b7062416d8bca907717c42fa826b049917961ca926a8777075c08642db83120b6c2018d870be217d40c4825105b6100c6a5823d0bca35dc1ca8b8307760f7464e43bb8be206242fa825105b6100c6a585ef047a322cae791aa85b719f439d82db07760f2487f883b047a17c42f78c8b0e7619f41e485e5079e4b3c5c18b45072a0854698483b8e7619f41dd83c905b60bcc2f885f5031209442f285ef1a8e0e541eb83cf259e2c245c18b7f171a0a0435f82e9196220ea1ddc5f10bea06241288a5b1a960eec6a44a5b831217c452e823d14b655da16dc5e5031217c416d8a5d047a296c63f8179080e34646b0947f05aa334a63fc5f1047a06242f2867d0e760f2c2038c7f1aba0e549528b8298ff1cec33e83cb0be217bc11e8c8b0bca1cb439c872705ae0b5416682f5168a1054aef8c9d17061db41ca8d07199e07746c096c9240e31fa16dc5f10bea06241288d4b1a8a101c6a483bb0be217d40c482511a06329c2f28d470e5a1ce439d85ef0e4e0e5420782f51a2607140e48ccd1aae5b2416882db169e1054aef8b7f171a2dec903c58521cd46ae11e8beea31b01bc038839e9dd33ba46d74d419a8234722f2c5e503120864a5e51579ba2119c6dd50c98bde17cca5c4ee99b8618646a94d738bde17cc2d5843e9a83344c30c8d2698db35cc6ee4b4180de52f22f2cb410bca1f225dfc5f10bea523a2f2c5e5031219ac3c884bb07412d065df8dd28bcb31b46e981890e7617bc2fa872707421f2420a93d90f9206241d0866b0e4e1e6c0a68351034e58cc5a085e498db05540c48d40977f05545df8c6d031219cc33596330e0535ce6ad86191b6d35b60aa8d41aa8a0e9a52ec9a7047a29725dfc5f50bde2efc139822f082a52bc1a687cb1b312efe3e68bbe9a2337746d685fd1a852efe68885f1031217d413b824d18da17bc6ee8dad1a86356c2fe8c8b047a2efa69fd4c71a4d344663685ef1bba36b46a18d730bfa0bec647417982ea05e48c94d01838a458a636c5f1031209ec2f793d70c9510ee9c597ad285506260c4922f0cd61c9c680843b0f2a1e4c0d18c6c8877340421d8d111a7e11eca9d806d2c5534fe0c48dcd1a5f1e446c84d118ce619ac91787051ba211dc2bf815502a64972680c43b031210549178c3b1a021bec5a78d410bde34446498215171534461ee8d969a03062433587270f2616bc6804d0588f62202680c5f30bde10fc6d68c5d245210c460d4c6d8ce619ac38187072956304e13d8e24910309e4b15443b8312304c21d88810aea3732440c41518761cec39381ab034e0d845c5888129bd10ee0c48415182630ec21d922f0cd61c9c63686ff0f2a1e4c0d4910b235531b60c485ef0be631b421f867b0cd6481a636c67b0cd6135460d8189082a304c21d8305245e18cc33586730e02062420a8c1318761cb439d872700b6018c13b826b2a0253241c48c6d0f360f5c202978f276131b639d87270f220d6c5c5919129cd30ee2f785f521f9304e3198189245e19cc3358703245230ec0c48415169e17bc33585f50976304a61dc791168317bc2f985af1681304e5c58233042a34fa5a0cc1b18ba10fc2188d8891035b946c845e58bca34cc3c88d3e8bcb10542f78b410bca32e43c88cc48bcb0a7c6b68d5e8877062420a922f0ce617942f7866b0be201ac034805f0c963404682870501ce14dc07585330876322c5a08c1318761a6c35e848115e65b545f68773050a0e8c44088eb18d910ee2f785f300d610ec2fa841500d208bc5a794c71a5e103ca5994d31a220f746994d118bfa5a7a682c06b0be217bc034864b0bea062420a822f245e19cc33d866b01ca03b43809229297a520460d90c90f2234142fe8d889a0b34e465a84ab1a69340603585f10bde01a4325950b1ba132c6907928083131f240c496751bb906260c4922f0bde17c413d864b08f632c4675d4d71ba532c613d8e250ce619ac7744c3781ca0adc8854a3d997236242558d8c944b32cc68a829f1a21238e06e91628313062447187c92955262e6808d05053e32c2471d675245e55e461b83d30e761cb49178c3722ae0adc9b6838907c619ec39c85f1231a101497c8a7b1316296c4e092950eda1d1c47183152efa) (ReplayFast.packedGroup 6 0x296e1ec822e934b0b6c0fa4863997e13bc66344ad8be213748c58d1d09ce218a252c0050bde12b425294951a390b6e0b182da894b001425289a5033e362a4d2c9a50c9112b600284ad14b51fd60cc819d0fe9296eb1194531b75209e2f785f1104d218eb118d1e904f1bf48f447f986fa2efa256c00508be209c69184750a3603342f785f3297a10fc25184cd196601dc04d87f910c614a436a941d0959209e00285ef0be6209c21f89a5a8a6128c2f58cc2904f06840cf8d928feb19ec2f7866b0be64302324c5ef0be610fa285c7b30bad12962f79494877705e46168c2685af37042738db2857b373c15bcdb10ad233fa12ac4e909de36ba10bd407013107de07c81208397016c02e962a8313010c9b740059b4e001467281a91b1103065f78bdf088a2f42028c6f90c8900260a7855a800b00140608d79021e098c12f8d63199a34d2002c051018235e409f800519f203cc0c48cbd0396044c5c18008839703046bc85ef0bea0cd419c8d351b120af41194189800a33e4079803d00a2368c0608d79027e043c65486730bde19ac2fa80d30012044c19a83391a6a33341b194c10466358c6a693ff1b56536c382829d082a0dac36b90f917762f1425282d7059a439a004c03d1b4603046bc813f005a17c42f9880922aa116c22f8d06800b03046bc81f71012001469a938504aa3432002c0c11af204fc0028cd503ee2024087873b0e4e002419a835d022603d46a38d0c801303040878ccd1ac617bc1b182d51a9900160288da3077607dc4048189008a03046bc813f005a17bc2fa81cb1ac6001469a80371d1e343407a8113066a0d8ca6082331b1235346d5829d057a31fc65e87f1056d00160fb88090396358c0288da30776062402280c11af204fc0168339270a044c686800500123a3c3f28033104632f414f8216839703046bc810f199a34d49c28d0d03964b521ddc0c5019a034c06b8cd5197a346c0418fcc83ef01445c180511b4606240608d79027e00b48aa803f1a9a07dc03891dc83ef00b40288da3031203046bc813f22aa0104669418988b6117c66940518182043c39d872700a20d7c1ae8ccd1ac6062466a85ef07b20b548be8d4c83130304087873b0e4e01441af8ccd1ac60d746bc85ef0bea038420784091a36366c0e281f507b201b41174051818235e40c48d1b134a014468680f5018235e409f81f702262024413810f199a34d42f885f51b5a1bfca5383071a9a0a749e94189818235e42f885f507760624a538d4c87770eec69a80511a1a03d40608d79027e07dc08988090fea358c5538cbd053e0ada1ddc0511a1a03d40608d79027e07dc08988090fea043c2f785f5199a08cc6b1829d056e32f415e8d88856f01e4068809883ef014468680c11af20adc09f810f005a17bc2fa83391a6a362466694c104660d8c15e8d631b560a746a68cbd01a200fca7687f31a061fa2028c05114b6346a028c0c11af204fc087805101aa033c0648d63197a335466680330326010caca8e8f29be36a467c8d19276d01460608d79027e00b42f885f5081e36b46c48d630dfe43fc0c994a71a6a32f46a6833903ee0c1c14e805123390ade2f785f104a6099c1318dab1ac61bf423c86488183030412acd471b11036e16283e081830eec06d8d1b01821fc46868255197a0adc6b180f5100a142c08943bb81821fc46868255197a0adc1dd8d628a170134a76829d1c190ade06882b729d90eee06d8d1b066a05448ed40db9a1a095465e80db01821fc4a77829d056e358c13b80ed061e1bfc6d642559b12095461b8d6284ab095466a82d505b235346cd8377177d095601980db021e1ce439d85f50be6010c0418029021a051c2ad8da481b7043c39c873b0bea17cc6458d4d04aa358c5a28d1b081a366c16a8cd50086329c285803301b6020c01483bb0175142e6538b451916353412a8d6304ae00fc285802d197a0adc6324ca784aa358c6458d4d168a346c2068d9b05aa3354a93806b00ce15fc6d24b4584aa358c0608b830fe22d1415b94ed1a1a296e0c58da6856f17bc2fa829d053e4f2c69a425584aa329c68d42559a26335415b8cbd00ee03046458d4d170600fc2858da30fe200b409e8a5b1a6a551c12a87e90ffe34c628e80b2856f09dc0728d89056e0c1252ec0f514b9344e6898d890cf619ac15b81ab09a21daa689c02d191635345c18d131a6a0954285803f194e3624698829d18ca351e0cb8da69a63037c8854d13808609dc06087f10bde17d401b94af045e4f4419a829d197a5024a7681371a1a3a3c67c4ca79b12068c6d34b839b46034c06b8b82991709b48ee450b88b6322a060c80f0182344c5df40c1805a353401f80c10a1633e409b8ca71a621f946a38d491b45351e6a384771b49352606c80d71ac65d9c68d4d47a5a63692698c5f10be6116c6458c131b561184683c4551b41322e2f785f11a0d142e645850b1ac5322e6458d9b1a62031406880d5019632f468d8cd50106070405d4d319a9a095c6458d9b0182353401f802d0bde17c46a387e508b634c26a3c67d027a346c6d281c12456100496583a09a0f54aca6d4c8b828e03046a682d32c66358a415c1bf03e9142e13b80c12a66369211fc6ff061903066a68c8b06f203046cd872d0ce61f041f7817881830de46cd80c1027a346c6d281c32a320074170986919a9)))) (q (q (ReplayFast.packedGroup 6 0x1c0a253c4a7194e5daa253ca0908d2291c02f8063197a0c3401b8913106a129c4da91bb12c2574c4c183d10659129e65e82ef05f628242348a4700be018c186803700721a24489888f2c623abc4879117106a179c145951f2fc6260c65b832d12c21e3c25382a2941328245364687806e00e4b79860f0d0e57e2613c2f9226d25d618a93f8894f11fc01980390f2213644ba84a7184d25d61ee8974997b32f45048a6d197f260c1ee832c997b32f414e925105ea0fbc14086c314121dbc01b8cbf0eb229b43ba84690d3e291c528869510ae08542f886c708ea26d47bd8f7d08fe0ee43424cbf997a2824bb58913106a574c5368469148d32f65048cbd14da1a7c65f896129e20a4c4da4cbf997a0cb44c18315194e4fe265eca0914da0f7c4b04cb780be018c1ed830d2cc532d621890ae995f00dc01c9688995b017c019803700c61abc149830d058915361fa854c99531d6c2de9306941332a45044cab87b20cb22a6c28b0a99328634e8ca099530fbc9c388fd21ea5d64653c75b1439328601b80393011322e17c926098cf0c4c4d244ed89da47125dcc431177131962a49444986f43dc89c4c27807240243c88fe8978b16e43a897dc97771ad48d74bb9a23a48e48894ba78d3a18325cec6ab006600e424985a909b12e0e24192e4968b0854c134b418e2e485250ac69d0c2126962f391cc92b3153ca1d48c58d161e12438c697255d0cb619695e890c7260c1ca899c90c3060cb5c45c58d16171241dc1411d55209e22290be8c931d14c1045c58b76520a281c44502f513f6348869912b111d62f391e3105e4a32236c749256d11a63a7980a88332184a15432d85f20c84bbc423f808e011439e872f0721062649485c51265054e23497ee829f0cb408640bd8d262312027c4fd087d013602681ef009e06640d38d22809f01340f7804f030e0654691404f809a07bc02780bd0356345a05ec1ef1a45013e39c873b021a02f402681530342013c066855b1b79013e0d0804f19b902f602680bd0342373205ec1ef1a41013e01985f50be60622026c04d01a2013c6b596a1029e02f4027804d018e07bc0628d2102a2458c11f96331a12337a11fc277047d053e05e804f0832540441d81212aae053c61d841508a70eec6e94419aa0220ec67f8d7f06d635520a7c0050bde17c469e93eb029e374205ec04f009a034c6dd404f8e5a1cec393804f0e6617c4236929a809f02f402680c701a6013c66c81ef1a3e054c0688d670ce619ec28781c70efd02f6027804d01a603446b380c719b25a840f78d1f018a1cb439d80bd00e211ec2368ee9083234041c895328833013406980d11ace5a846a98cfd000a10ac33d866b09aa17bc2f88d7d2a020dac5dc8b9d08622e9a05ed6a11aa6010c0a98cfd000a17bc2f885f308a602f487d80731afa5404138827906d634e46e18ee9029f17f45dc40bd801a02fa027d5c5009d020e002842b0bfa34b4a59836b19e5013e23b804d01a2031c0f780c51996345402785030a821bfc694404f888e07bc09096a11a82349c68e804319e211dc0628005085617bc2f88d250ad2319c50a94c721f609c4666814f194101360268cbf0e5a1cec39985f10e4e4a6c2368cc2809b32bc0028419009e32b407980830ad211d432480bd195613bc02640bd8ad2001420c80c5017a1374026464988ea15a42d9800508321cb439c873b0e4e5b2402685b715b511d62b485b3000a106422181ef19661cb4339804d10c632ac0e287c10b7e05e2041ccc703de32cc0418cab038e0314b868cc28107033466081ef19665714661404f83de32cc0ce8cc4809b01340278082888f13fc21fc5f10be655aa090c479104d020e090881310e2111a028c5ef0be20142003d3a72a6d00160029453000a11d42f885f5000e094c6e8825b04963552003c0050bde52540038393087e26946618083000a37348648dbb01ae455c266864909462d04687942f2a6d2d066e681971b212a9eaa787e4934b00b4017802b134a32b2266c7f50ff233ea21fc0051b9a17bc2f994e0800f00146e680070bde17cc21f84cd1985001e04182d7000a373486491570bde37445538ce91afe001ca4a8db0800f099c04180cf0056001402094210fe600ac3f288050bde17d42f994bd087e01c4251809b21f2001c14e8113045e4daa553c083019e00ac16b80051b9a17bc2f9843f292a128c0c88d0f00f2026c3f98aa7284236c2553c2671afd269665a94d9196d1fd6020803f1a9d1926324800485af05046bf425583ba143a041c005134a095416b94bd0106066486143bb8dfe1f3a041c0dd00722d04a5e90c3010607d216bc9a5000a514c12a818b0342067416b94bd00de037402180390e5a19cc33e85f50be61fd40fa8029038a071c94487c10776373a12ac9a504aa33740d18cd0934b0014a298d20910309ec8bf40838bea17cc021808300521ce439d81bf037204323fac0430e721cec0fa89a5037e0432256c5f1299a538a252c6730bde19ac2f8864511021c1a16bcd732449095600284a5095a0014a5e84710be213748c5825505ae17cc2f7953d00de01ac02e843f01621fd46db84e71b8d1fd600287f500721cb433987390e761ccc3358727168a1c14553877e968b001401c872d0e721cec399872703ea26943e781c326d24a62553c9a503864a6408680a52325) (q (ReplayFast.packedGroup 6 0x8c2009c00d008a48da008c021092a5f5ca5b84d8801f19a433c82c8801b00346558961001e00441f389b48023003c4da801105020bd42cf80132502291a009c00d11fa24248a2886b075e1044188839325f1004600983e70021004e01b8039001a0be428b869d05ea167c34c800f13621ae434388df241e1e12008c0370072003428b869d05ea167c34c801100265ab48e1899912120c8443594bb25f1004e01b8039001a145c34e93590b3d004601b8039001a0be4307863305ea167c35c868728be237c38997f6801f322c006c32d00260194234878f094e00d402f8633001a298c4ee8caf149618d452b84512e09003623480350f1e260c00689d5138e506c3458905111e6212006c03312c21db4019805f0c6632bc27e8983001a1ae43a3878f2ae2572c29089ea801b0a0402f8633195e11a4253800d0f1e260c0078011002627bc52186c505ea11d42438a2d2e6624e202fc46905de260c196806114d900ce02f806308d20c343c78033006e00e403286af058a1a0c2a084d480c3618ca0d40358f1e00d423489ed0d720cb44fb86971306506c17d8905111e148c36f4035859a11a401a851f05dd00d602f846900c6018418480650f1e128c29e800d017e260c019803505ee218c14f82cf1bcd00d634d828100be11a4031806106121b1424080650f1e128c29e8983065a00d401b8d691d4e3dfc6b2833b0746592446f89050dbe470c53142cd80c211a4196895d059a2592167c0350066004401b8df51c12384c19c82d905aa2d1a030c51d08d20cb42798a630d2e260c3a3876d0d8a017c032878f094614f4253800d017e018401a806310c6251471b8cd706724acc731890511fa5aac808830d073e26c472b83fb059e39d24a2c4f308d20cb4531869713061d1c3b6805f00ca1e3c251853d1272251416c82df12d65e9447e92b292d711a402f8063061a35924a2c469065a298c34b84a713065724b7689b090c711a41968a630d2e260c3a3876d0d8a017c032878f094614f4253800d017e00dc69b8e4912724acc48288fd2d56404416f89b107fa3e52279c05f00ca11a43c784a30a7a129c00680bf065a004401b80630a3e0b342798d371a7639244a288631f2a54747ba830d05aa3dfa431c68d05b20b7c90697a511b913ce23484f300be00d4031830d05f63a9a279c98308d2017c031833909e60c3417d8fdc89e7018403183a8859b1a344c1876d0e8e470c28f868d0d8a120402f806508d21e3c251853d094e003405f89830022018c48288fd110a223c36f86d90c66218c2798cd708865e94b8282cd04963932431c51f0d1a00d4008803700c60b6416882d52f4a35446ce8ce71a6e463c1bb83391af5218634184d4894f129c2348a670f1e27f44c1832d14f61a2c3a3886114ee27823c7c78f196d21862538983065a29ec2348a67283623f48a2951f13822414447956d0c6620d4030805f00c601946578cad149a574c4b5478f90c20bec3c748618f1e0bcc2348033006e218417a895d0582218c4c18469065a298c49fc7472b65239672f82d51f51218623483eb10c1218e1e989b08f1f260c234832d00c2017c031830d0f1e298c431949b073e26841ca83eb1fb60ff4ade89bc90c70cb43c7894490c32664a4d89388f1f11a41778983283623f48a2806300c20ea402f8469061a0cb4a8f878f0f9e3f923c7c6d108d20cb443189b50f9e4e4a234c983094e11a453a464fa41e1e0a234c037007211a45d3806300c20ea42cf84690c9e2944008824b148e1a447b9899d0f1e26d43dbc3e72b911e3e3b383fb2485193e364801100c601942f88ca10eca49343148a47231e4a0448288fd106a4514ae9951f12c226d4351916f22ee51d2234c06300c20ea42cf8033006e18cc3278a47106611a4940896110c623f435191452a3e26d414988e50df60b12327c747002200dc01c80630d3a3284308824b14a21c8c3959263133a0e241f183fb2b6626d2234c46912c21a8c94088fd228a547c92989b48b3f0cb45364469806e0a7417a821524a23de2196ccbf00c6167c1968061075211a401a803724f911a62cf8cb700be00cc01b80630f860c34160896108d232dc3e1859f065a00dc02f8063061a0bd452395591305167e1ee83d7136a0184032857f0b3e018c3db8011049632dc327805f001a24fc1ff949b2e7202fc18683e71cf2409a2cfc7b70c9e0f5c3c78791136a218465b806300c20ea4008824b12de017c3e1830d0ece00cc0078037025a0e1c1c687b30e7a167c34182c508d2291c4c1885712c125be3b383ff2e8a17341c486772bb9218603083d7136a1dcc65b801100c61edc125864f0ece0ea4234893f07fe0e24188828b07ce5d3c5238a51143a28cc42d93df26fd1ede32783d7196e11a4030805f001e003400980650d9a1edc3e1879125d21144a4d80bb03ea218465b805f00ca2e742e484990a8614523dbccb70c9e165c1ff893e8c9f0f5c65b84690022004c0318065231e1edc3668765291259ac32787c311761004c4484508f6f0f5c0318cb708d2019432587b70d3e1f0c364870305e626d44318cc52b7225ba662c3e5249649d2660c28b2b851ede1eb8cb719821edc4318cc48f6f1edc4d84cc5936a56f44c14cc180c601841d480650f2215fc4319056997b08547ce4cb7894e29d2653d81b23625baa504c69f0d92) (ReplayFast.packedGroup 6 0x3e761f493229ef7008c00e829a967b3dec3424b35b0a216f48a0489d8bd21d7c2a3844511da22740bd4b2b966a16e42de8b2a966b2cf42da8b349f2b011402383869ef7081414d801d0665393645885de83ff3934b17843903fd3dd6839972120f5054e0a9977f08813dce3a491332c7121fec0d843110fd3d862a7854916492db62dc85bd16d93ba65bd85b516e53abe3a4874d16fd3a3e3b192d89cbf17f459f4e5b853e387a196cb6b16520cb45ed4c358bb643320ffc1ff0c2130b66168c349c9f0084ba04e4d804a009c1994e498b7e16e455f4e458caa1c442c34e378d965242706c325045d29d653a88a69c130f5c80a43b385160fd41d94df5862a0eba692c49d1a4923fe2f088ff0f09379e2e58d129b9f08241c9835a9b872d2c2918b1c9b8315246dec431256a4e023cbc7970f321cac9d74dbba3ce463a6dbc6b5050a0bf41f494131ac24ff446e96568e431d3418a87209b6701bc99b4daf84ea09ec1af4dad928a1c1a6d5c39306bd36a634b94392571369e0f281e903e204ba276c4ed30a136969ef8b7d0e9a313a6d1c29f29dd3686210843c9b371694080811a9b2709dc13982c09b171a7c36487c30e0136266b4835b064a463a6c2c3c9202a1cec1988d189b0316b49934d7d8cba1964bd84d7b81f2058268fc1731a3d340602381fb1a0135e66b285b925f935de6b285b92ed135ce2dc8d650f4644e445593989ad30c841ad4d6784e20d6a3d3c75d1aca22ac2dc876f0a92161c32e86610f4e60f44874d658b7224549c44d638d765c426b0c2850d6a0bf4bc396109aa30f9c8ef4c3d9aa230f42da85b30d9a5c8c5704c3d9aa216dc61e949b15e90ba61f382e89abb09a4b4a4d578d5a35563e697aa9aa71dd4363869f0d0900e6b3e83ad007224243888782842f54d403b82169aa316e42da8c769a9f14cca624d4d810e02ba122c2450c7e5d5a6a5c29501460594944484788f2150a421c5dd2dfe1b62270c74b042a43544239267081a5dbc42142e98e3a0a2c3b6868b0d720bec3c2890511fa24248cc888f11264514435956905d25bc4b18967d0826104406684e104b65a0a06fc48f2902037c8a885129a9316bc0558f989a8f1dc4c114d41892210a269ec6550b0d220e01780310d22220a69dc273073d158e017802d0ac534b63488d2d250134e61f694449a6f4b3c8b78331195534d62a48bc490ff21fc889456390ea21142b1871f068134b691c802f0062220e3a1860289e30dac9dc42db8ebe111435e85c1090e153c44184f0801b003416d4d27801a4d02692c00d2d8d348e00695b09a3f0034b044d1d801a4cb268dc00d21e523d600688f49a3300349bb4d13801a51e2686c00d2c8105de00681769a0f0034b924d03801a447a680c00d2bdd33fe00691d4830300340c04cfd801a579a67dc00d28f528a60068a288f4300343d04cf9801a55f2679c00d290933c6006958499cf003487d416d801a05b2452c00d11493396006947699bf0034a4e4cdd801a453266cc00d299d335e006946699ab003490f4cd3801a474a663c00d28ad331600693e0997f00348df4cb7801a4a62657c00d2379236e00688da995b00348774cab801a47e2650c00d23a124060068900991700348b64c73801a459a014c00d005101ce006807298a31b242034091812212825d3c00d0e6e0cc4197829326ed18de32b865f0c6e470a5cec63723892d1e360875b0b761e7c8919854954f1b341254a7baa0a1e5253bc13b023d214625188508e1716d4385404b805a012a2b9c3e70ae518be363862e94eb1dc4982461b82a2186a536c76d21cd299e017919c94c7008c94e4a5f8b72616a420c5b910811e063b8878093bb1d14c3546818d0227720bfc08f02fd295e3a3926694a319dcb064a4d891e4bda525c3f12d95044e09b811280c70be40314a098f862822523c3fd14bd290e2e48c7294670be4b844a2d85f24cd250ec2f9263927f617c935293ef0be4a1b435b85f20d6a1b0c2f906c10d7617c835c8eab0be43aa41b9837251fa029c2f900a527b635094548d4f1a9cbcb49eb8ee24dc24f0c69d2589277633892de93ab0be49f349c787b25f2a4e0c66f2f1526f63b896a8936b1a74ad549b1ad1a59fa4d0c67b2b7d2676a7b800493330be4a24411381e6044a4c1d20f222e0c54a0c8657075d25be9fb92b292d71d6c97d496587220e2408395fa929700340b994672c11198e33286630ee2152498297ae90c7010c02488630a22252c2ea89310092010c24c85130d9624ecc288913121e483c44791b9124e25144b28947222e4cacba484bb07de2464491942b123d2596c3d892e92c30f5ca4f495d80ae00541ef80ae928b19a4337851290c7252c49485bf0bb2218a49cc05900ae07d2465cf671c8a139c7b048638092010c64b478fa5724aac4754687920621d4992417f801a0a5c0bf435f85f20d7a30dd4d303e90dd617c91908263051ca8983750261183e31f926e8b3f16fc2db8aec8acb00ac553455f8c36232c278453d8e8a313228fc74723d913f6067953689e71adc44788850a3e4bfa253c2d905aa3f0a23ace5b1c9e0b4c73b44698a460cee95c85b511450cb642b8c50859f04ec82b42cd8d5e0a5405382c480cb00bc9d6406387a244da02fc5650e22157a01cc85f075a22ac484858d006f19543c240358d5a00ce16082c703fa))) (q (ReplayFast.packedGroup 6 0x22c28efc3e910b244646b9517d87da1e9a636c90f1ae52b0e3488b3e956f2adc28e8ac2948331b45204f6f9ede135a89dc6472a1644ec2bf4f6f892259ca71ec4e909c638f273cc68b2ade2312728cf850b6119fe73c82d305b23942336c66d0cfe135278fd17d07b20d8a78dc59f1edd3b267508f411d923c7c8ef833927712cf6247985e8e6f1cdc59e4e49853a0f82701ce031e363cba2cfc59f1c922b225d3c73b174d2e7635a8b9c8023029400849658e7a2592693c1c51a4d490e6ed935aa41b4d24906483b827a20ea91cc7712db9353e3658d4e8ac71d342b14db78d1a36da91bc3ef26cd298e1e78a62a2eb022c8ba4e91827a3a42305c69f0c15354e2f88d52a45f1244bcd51a18d964682553c269154d291e2e68a469a631ae49af4cbf877e32fa36dc0c91a611af63a786da8acb08acaff416d8d5205b22afc6bd0abd033e0678564993f1d1c64f522987d655ca683c6af1a0d1e8634187a0953f0fac1f38a9ea44b01cc6788daea43f1e143a2979ca42b15242364f8381d61502130cf8304c13d9e3578f6709b140b681682012a5135ee03f8d7aa41b4a8c128832506b5481e24d955ca3f31a243478b3ea16b2a7453f8a9b1fca2a32740d4e5182139f674090b4815f1dac48680ae991b132429c4c819cfa32346404de184461842324c64913cd1ef63de87bf0e624e426efcddf1bc13a062778e80a3db49649ed4deb99e20d822cdc0c9019e37aa292c59b2c1d0156290852500a947a6af28558a3cf01a41cf51df9e823b241b58f2aa3bb10842ac51d589264d2a765c7270e761ce465b4ddf81aa377a706ce0d2abe33c272bce571d953ffebf892a305893b7e1b6836b20893b4e7778ed306ce3b7a7d1c3952b71129e17d956888eb129c23a8fa31ffd474e48588b2a3a31b543e751cd8932123c2d84f1b853e3c6a8e2d2a306bd21863388860a37f02fc0f051bd8b2616c2049c495012546e6318956504064592796c4091e5946c61ae8e0d9c1a0d627d1c2e11f4546ae14889009fc733c41ae40fb81f65f527c5c32506bd3de6b5d89b1081a4102553c1fb154d0ae606990f884cf0ae4939426184ce3e2c7bc82611fc5467635496169c2f103c70b44a7894e11d27f9c48f2bd53d167f98f449ebb3d747a250398cd619f416442bb86c60e32155c2ab05761a127a5cf4b2071464e335867d058d4646a6989f72c8945de3379350a2db19a4bd050d7872a2e8a833c7772cd65c1486b86269f4f1abc26b48e591ca3f6a76bc21516350afe76b902f06da3e9a157c2bf055d3d9e33796a29ebb419c8184e3f9ece38fc2778f5c9c97010401f803b1c95060e00f8182a29b1a94b034df3805a00c40158df29f5b525c405914c9bff37fc7d650678816419a81ec253049e3e7a133cf8b04cd37fe06a8dfe9f5b37fc06c80d11c0537be016802f005637ba69fc0212ca50e061df873e866759ac8b2820307020cca512cd3f144a2cfa773d75b15dd3b6624785129da33b4481e8ee706d63f02768cfad1db20d9c7684fad86d20db47d65167a9e6173c6b741838046060a759c6711d653fce7f99030a08f1454288849708a93b3e01e8ecea02713bc8234e5781aa395a765ce5701b23b2a805c0a900e53e2e132825d04c63e0c7c55007a00e402c22e9012a00f1194230900684cf3e0c1335157ab1200a28a6c5f50e7d3e0e12994991f3d099e12f82671f053fce2078fea9e973d2c7f950d788461142862c16f00513b3e020803f1d9d20ae06e8145105542de3979520a047176c8114c35986a437a741c0d3018e3a0a794c44f2ac93c867908f2889e33a9c7ee8ed509e23e8271dce3b21ae118485b4e3b88ce117c8624e1384e209dc1ac4dff9bfe033c06b8e129bff37fc0698f2e9bc3378471d80c71bfd44fe2918521156944de10f835e9caf4fc49e48e56a26709c413b835e9bc3033c0648de08dc70da49dc46e18dc61944370512387d60f9c5c8510385e63d3267ec7770d9a562467e50bd827a440a765c0cb1c7d19363268c1700e53b0e22f90bc9bf309cc1b04da39bf23b2c6d18ec28113074c044511f853e397a6efc0cb01a2377a881c1371d8d3a4609c8e90a1f703848134ee981ce150a6edc1cd0af137263b38321071134ae350973c96db2db477446758eea1ddc33a87c91a5519d68818ddb0ef21ddc33f8675105230b46ea81f1170a15da695cdc91a56176c6ed50f78eee1de42ea50f38f661f227dac66b0cf613521a5c2f906961cfa7d2c2b32c9538e601f803b1c713c8e020803f1e453e7e7d28f9f04ca095c7da4f9f9f4a3e7c12d8fe29f4b096413382631f493c8612d82671e413ca679482591e7d43be1bc97c0a1cf0704a3450d5944249b451a50c98a9235e2275cbb509d60bba861c2ef0a4614845fd43c38d9e1dec1e18cc50e625a923ddc7b903921eea73ecc8109d2138c73e48a38b6e228cc1450c18ee60a2c35c96012de141ee6be97608e231a64140876d090e1b1483d8893115224148f28711258141ee38d870f28c941ce14d802108a1409e2388542a023153c9649828a0131d9445d46d98d1a223c80084af2ffe1b621a3c2f9068d3fa61f383ad2fe93f9634c97ba9f9b4d8c8ff4fc38ee2148c24186df11be475cbf483a2856309c4158830e9f5316c42ac961d034e108426a4001807a203405980010fa925ae18a874712d5) (q (ReplayFast.packedGroup 6 0x4ec79d50d7ae5a123c8a891368a0f141c3185087a2da45dc2895071a29e00d2770c0b9240d3ad601680311d6931969d885b71cf50db61b68fb686cf589c9d88e7b18ca3c9a15fc367057e3b841b58fb89c8f5ed467684ac8b37166c7238e069cfb39f41284fdb8d860bb27c8cb11162633045a14f7d80e201a429d4f33aa1630d2307c60f231d3a96338925a86733a947ed83391ef93b3694e97bf0569183e307825086cf0afc1b483671d9939f610096e09be34b9cb3c8250805700b40158df09cbf1d7473e4e21a10e3e448388e211cbd0b3e17d82ee819b0b3c066912e9e4f4fc45b44e7d8eb22f0271fce3f1cf939ee86b8b609c87390c79382d51e6538fe27184e91cf538f671e8e3ea15b42b48658465214950267b284631ead20ee41d9408a8332da45c58b5516ee3694b2e8b528a1302fc14d8508a8133cec09f81411d3942b6231846721593eee7dd8feca80f10d42694b05961216e45824fbb9cde0b547dd53fd882a4ff221fc43f1f69095e12b91549e9316dc7a45405808200ec7304ead9d5a0ce47c653ff8aea3db29fec2930d5a45b48bb86849f0711c47c153f7828a40aa019c6af006530be604851d185d4fc61ca8ba8a7d711acac3515d8b9e45729f4c395175d339667296b4909f1d8442753e7874240ca427c6bf109d4f861f38bf4a7bf1d6c2ef98471161344e2e5849928a21b2c68992890e72346c3424f9580b601641d48f94a7b71d7c2814e4d8f8a393283bd077219949f62908b3494eb29d493c4f2987ea49f4bfa4cad995a5ad20bbcc1729361b442e7877709321a1414a829112023ca40bb53d987fa518c398971493d7153c2da89eaa7af16d49d853cf87f2344a672c17d19c93fbe2b48ee29f7b070c9e74e719ce23fbc16a8fbca513010c0249288965f0bd459753d3a33e1c029e7c1bf0a29465e1f79759232e491a9e5c5e90d7e351a9d9c75b27654f263af8c9a909f08f41f58313072a213a9e1c74716dd4d961f586bf26c94ede17a8281054133ee45f939d1635334e0be8cd319f54ece3ae8baea7632ddc1ca8bb4a4c717a493153afa87a1b7c04a847f30214eb63908c28a74f6094b7853998a2211bc33753919ce609e4b354cdd8ffa33729c5c1072c39129e14583e7094d054eb1a8152a70b051c815537f8e8a2f629bcc773062a1d349e7537790ba494a8b9d17308ad4dc6924939ca3b3179c8ec536f85fa39e2211c42301212336b96915123411b4e3b1823d07d62334369536b8d9a34c2438c74710e14da62d983e31a2705f4a3e8d1289e71a34279455f888a157a9b3c32107214d8e25c8182a5b71d3496d484b872a0c4c1f5884aa6bf1d8c18d88eea0870f541e34ff19fe23d227e2c5a92be53bb68218eed06d63f128c9c6732aae1462337c66f0cee1c0285ecbf12fd53fc681b840f1fe13a4674890bd1d39391e2cd80c71c8d392601591550fca20243f8968b29da0cd4724405383fa014a7dac00508563ed2292c3951545042e08585248697464c1a582c0a6971cf46a051e780e201b49a5518da31a36cc8f38542a6b71cec61d8360a27f01bc0338540956f44fc55b5359945a34fc7f153539b260b041a883a8986b30d47b6535188e24c321dec4712c59043680a83bd0532043401446f78dee1bb4aba534b991654a29a0c66f0cee1c1299bc0eb22c545ee97a917b2a0d4cd634f8798a07f0c841ae4ffda07e58847a8840f1ff93e9600a8019015a0a6c1c74675899219d425f4f43a2da5642796c0f52aaa5a2a159cfa50566007cad04383820a0e0c0994e179e863cb479c4e0f9c2e383a996c6ff0f9547ee07a955514b946ae0638d7b28da4fa26f4c779093246ac8fd4de181ca0aac6a6480d80fe01e46f440d581ae035480b4207843a081a354ccff06b9000e3548de08003203400087d50ffe000c9bc531da93e132c01a4f259e62390416a8f249db7050409c8eda9cb73e3472d8feca60f14c4299917ea60b01acc0f407d88c242ca03dc07d00f6224a97fc2f92861396697f80d50192396297fcf310196390209dc13b1d8d2d9e3a287430e8e2d9a97ed00d053608141ad52fb88e211ac214421f843e0d6a561c69915854be6342808720194bde1369830a5bf4ee49dd52db862a5cda96cc1690b494b4e08793baa5a3148c59a470d8d761a6438652c982d25afa962cf6b21b2176c86352b78a6e14d403952b580de5012955c6e925554abe1488028a5571bcc952c0e71a994a7e95c88ab1ac9060e3748182a3f71a8c8fd529d8cde19dc3835299800a10ac6a18d5b19da3444a8751378d9614b4bd492649ef314dc0774f77864a44da132c26504ba095c7bb4f3d8d7e326a580c339053e2c024d8c9b11ef23cf294bc4d70dd21a12252c6730cd61294380507b8b72152483d51578d9257f20aac15523b5060e37986848207060c69f810322ad4a5623d84770e094a36363863f0c514a2636585189b6b0014232845d1b6949f61d69560a4e7010c0248510a143418420590a0a4df016c02b8304a4db0c041818072a4d718e493a4e458f0a39143c14d398eba34e2933c6cb2c9e143a931c76f0eb24b6c913526189721c1a01bd3b307d216e46b98751121e161c9078036a4bb1a84baf5259a28a494e1f397f4a3b34a043488781120947062a491c12dd523ce8ec878311fa469487a88f2a4a321cc294524b8f8a) (ReplayFast.packedGroup 6 0x1ce4bbe867312e21f3c002842b0e5a1cec2f78a2506be0f84a3a883f0be217d4128827d0cd619cc38280010e5a1ce439d87330bde1c9c2d88355256e4ab465b81491afd036e05081ab0cf6000439c977d0cd625c40e187910f9e0014215872d0cfa1ccc2f78727053a0f641628fad06c6098468a85b126aa128c92e82d7087e36d43fa898a814306ac68a81970cd619cc4b8800103861e443e78705000a10ac396867b0cfa17bc2f99439058a28943e4976d147a0f3c06d87f927c63564038806906f2075c8f3919326aa14eca1e84a301410de61bc840081b71cb400087390cd619cc4b881c30f221f3c382819703561ccc765844701c219f4a1c82c50f9228f41e7867b2efa16c42ba84a30a6a036a51ec67307c251d41d0497192e22c142fa85ef0cfa19ac16395af14792c164b880010e5a1ce433e873b0bde17d439381952d922c14ad78bbf882a513a582c971147b443439d8d7492e3070c02880010cf61ce4bbe8cee838736640e181ab19ee52aa0e1c001038619ec39c873b182638946d782752efa06ac23bc67d0cd60b14339872d0f7237646768cc91609070e6ec8dc70bb634a2000c001038611dc3f2c6ff077610542d791b688ef15d46e941c388ee068c0d0819d0002062c0e19223199a40e4c36447788ee15d46c844a5800a10ac2f78971147a304223bc0010ce619ac23b84150f2212946e9953b0e0244ea23bc00108ee191e0d490ff0356065c2c9873b06be1cb432394550f9e43cc3e492cf26da0e242ba8005085619ec3358e510b9a1fea323c73b06be19cc3358d328b2717bc2f88d0519d511de0cb81ab000206a423b83350aea0014215867b0cd6065c0d581a9287a39442c08ce888ef5a8413b872d0ce61cec399866b29960e84b688ecb072243cc38094dc87ef03b423b8ce6800315d40008d9085b343cc6c38d16846709ec9f6400183520002027c73b0bde17d43238232800315d433e873b0bde19ac2fa85931ba600040c581a1058e070c02782d906ba08cc88f85ef0be2552c1fb864a85b31cec5df861b28920d82027c67d0cd60b1c39d85ef0bea013c1ae8233223e17d433e866b058e17bc39d835d046601444bd404f8ce619ac3e78d8d266e1c12000c593221a1f942c98bbf05b2013c39d841528920d842d783a129a6534429d958109ba00040ca911e800336c4a1e80011b0e3482000c36506f20ddc0268d590002334466542d98b261f9420a8dd3177e16bc33586730e0a51242f885f5181e530c3b594931b3e336c17082d91a892efe20a8d8c8fcb374c8798d6b1a41164e6e985931a16013c6d881ab03463454a1e81970f220014018867d0e7617bc87987cf07963df42d884a30a6a14dc06d94531e3e3e7c3fa87e50fe2588465d40db9a2a50f4002842b0cfa17bc335943901b60b1451280a104a63564039839d177d3df63e490f30e5a1ce498f9771288a514c7be8a5aa8a719f439d866b058a515aa22c67d000a10ac2f7866b28720b145128d6b9ad610346cf4d0b8f2219cc33587050f9d32ee65d95371a15164e6e987910cfa1cec335805119de164c0d581a3288a0b14a29945786be515633e873b21e658faa29d43d0b02532c19a8ce9998633a468780791e59391e39d835f1c8d50bea6c910c981f19ac3398705181d363639d85ef0bea56bc6bac3612995357e13b872d0e721cec399872727c64f1c65b4d338e02391a67bd439285d191ea24835c894b01bc252864699c7442c183806b094932e668b8d8d0bb63652607cfb5000a10ac2f785f1147a25c46cb8e81181d2c0613b93ec92f71cec1ae8cf71f6a00142158d5f19c634cc65c8a3d160235d20e3cfb50b61070e3968733038e070c7654971800a34cc2fe8d96810753f402380450e7617bc666835f29be25c44bd80831b2d344637f83069483001421585ef0be2344452054518bea17cc2d88cdf0359296e002842b0e5a1ce439985ef0bea1c9c52d8fac99c304f40a08ce0a85f19f433582c5000a10ac2f7942e9aff35fc2078d6aa23f447c6af5439800a10ac39687390e6617bc3938273069a3eb288fc0050bde32e4699911f1b2d361ea818d8699a307bc0008cd0899b07bc2668db1131743e466140a1800a00c42668db10fca1fc466180a1019e262a68ac1ef1a2a034465951bda37a06547da4cef800a10ac33d866b28711fee54f8d9e800300ec00280310faa1fec0008ceea89f46b42d85449800a10ac33585f504e64dca06dc67d0cd652bc06d49cf800a17bc4e78a010862284a6d8cdb10009350e6a18a671ab50b5e16b8d20a88b17bc2fa94c107b256baa1ed4f51a4150e63c88e5099eb00fc01e8cf4a5f3017402b8542855f0abc97c543783b60f12707c69f289d38067078e00a86346046b483870ed25d4aa17cd1119922cfaa10c6730cd61c0c6098706a4230fbc1f38bce9de31b2476d4ecd89263b32769c76723012a1e17d8a868de3010401e8ef086db1b9c37843699da60da41b650f7a1ee48429f8c7770d92498635092610d094efe95b8ea49f1740347c5829aa5cf19c4100860e878f0f1c3d993be8a4b149454c52118baa48442ec46f58ef65f4c37a86849f8f5f24bc24eef803e005400e82951a313b7e7e38edf1ddd4a763758266a4b75adc3c95207899252c279bc26f30613b6e3848f370e0d36c622e8db09d87119c761413b9db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x289617d8c408e871d143a18c4e943b17a4145914280030004777436d80020db24fbc00124c1275600093f0939f000486b499d800243da4ccc00126c5262e000929c8deb000437a4509800214224bdc00127ed25c6000938482ef00040bb496580023782416c0011f49208e0008de88ceb000433a46f780021bda3fdc001226d0aae00082aa8ff3000495241838002060a3fac00125fd0abe00082ae8fcb000495541038002040a39fc001252d1cee000902c8e73000480f473780021cda133c00104cd1cce000902a8e5b00048c84727800233f21a3c001068d1bf60008d4c8d0b000469b4131800204c2153c001054d19f600096508cf7000468c4673800247c2335c0012b11196e000916a8c8f0004abf463780022872043c001010d1416000850482130004084435380020d4a307c0011331181600089f6897f000425f45f5800218121c7c001071d17ce0008cbe8be300046eb45ef800246122e0c00122dd164e0008f62899b000434244ad80021cfa252c74518b91276000938c88ef19c433c8700870300043bb87ad070111960108027093a2402229c63714d910fe21f87a2888f0864966443f8eb62b8220ac4991dc224021fbd3e916dd0f1e8c4860e878746246f843bd8b6638f21c1c06927210de62de90de85b31b0c79442d78d86465a162d0bd0a210af68759172856f5cbc8bd426187062752027c779009d085ec1992e683ff0f541e341cb8ef6344a0e3c6fd19b9070e0638216801b1ae400641798d462e9a0b6c72f12c9055625b83bc824338341ae40558a4e0152073c72b03fd03963468fc281bf04047d4408381065d8206dd48b078502be29780de81431dec6c240838cb635f2028c7491b81013e2d5816c809b07ac7a540318b824042006c3e7234500163a48dbc800315d46e6800100ba00c4a14803103d600040248045000a374c2d789cf001a0adc3e193df02f1001600080310396016c33e85ef0cd617d46e981a1034600141dd82c7045e447a002c0310e720014215818b0342374c000867b0cd613542d885a7127217343e4400d839637442f7800c8063000402c805d0afe00c46978dd28063000402c805d0afe01346e983bb0002013c6e982d90061013e02680010396016c0d58a5b009e0eec0e58031000a10ac33e85ef0cd60b1451290f31ad5013e00080470396016c52d804914810136000867d0e76013402781910792374c0218031008a1cb439d87c921e65c6c94187fa809f19ac33980010396013c382804d0062016439d85ef0bea46f40d693d106c2476c041404f8f9e374a026c0011ba600c40e580590e5a1cec68590f30c8e4a0cb1940318092011499f82bd144100364ce8a48800319ac3938001001a00c40d4819d009a02bc3ca404d801a00c4026800908a5013600681a7009d00c6006819d001a00c40d380a0806300c400680010cd61c9caa181a90f2a0144a6a4031801a0674026800d006202860d4942f0cfa19ac163911e809b00c402780510099013e39d87270e720004396800d03225b240e3404d8cd600340d485ef0be21914339870700123642018c1a7001b00043968673001a00c40268415187606842d681a303164d6c06d94df009e349c3e08b6d1b29013e20a986c809b00c400680a1009e068c0c580db199a36641dd804c81b7236c91196a10432349c6848cd8809f0284018800d00021cb439c873b0e4e04847da818b2d9216c2018c0310cfa19ac05082c7009e00c433e866b01420b1c006873b0bde17d4ad7836101b60144a39897a81b700c439d867d0cd6028416385f50bde56bc1b085f10c8a0034000872d0e721c9ca10818b2d9211da050c1a1001900c60d1800d8cd61c9c0508031001a1e5400080af8fca32e2026cfb50949003600080a101b600c42fa85f3035a337c006804d07763ed4a28404d8ce61cb43dc88291bb100c633d80010e725df405090ff009a02bc2f885f5294e00c43f28cee806300140188d291bba356c94c81ef19c211944118c7e809b0134050800101b61cb439d81971abe5a8407283dd07425b441c840e58e5a19cc3e087c919c60fdc6e9404d814243fc06d8005053a01342c980e50fca391c9b68d291bba33b40f78ce108ca350a072c4150cf6000439c977d000a10ac3358e50809b105414e80a121fe036c000872d0cf61ce439d87330be21c9c072977d07b25a840aa96d129a2495ca1e804d19ea16c494d84a31b6a43e42668cb281cb0f64a6540db8142000439687390e7619ac39381ab032a5b2406d80e701ca1bfc26487950b610396050800101b60394a6a93550609039e2f785f527a202bc39d836101ce537c2568d9681cf17bc2fa93d10e760d848f740db8e761c9c39c80010e5a0654b6480a10bde17d49e881ab0cfa105431085b0815f341409094d4814319f43358971014202bc163804f809e447a057c0a1221a02844b880010e5a1ce433e873b0e4e0654b6480af177e013a057c67d0cd60284161867312e2036c38284c901ce1cec1b080010be25344057920681b719f433580a105860004339867b01b620b42648c8d08d61dac28c40db81421cec1b080012dca5352050c0db0bde25c478f8d5914b602840d581970cf6000439c977d03861e443e785b126aa128c92e82d7087e36d43fa8d211986033c68740db83861e443e480db014206ac0cb867b0002) (ReplayFast.packedGroup 6 0xf4c28587c92b760dbc55e8f49159919de1e98135202a059c0c583310b5e22943d086730ced17961e988a5026a0cc4339801f052640540b3825b0d5e164c23980ad03d606dc25c85e50f4a19deb728c350cee175a3d2c0ad03d60f4c0db85af0f431f2433bd5bb074117960f580ad07a604d480a816723960a4c19888a50ce611cc0db85af29160f8c31081fb044619dc28587c92b760bcc1b78ad715422a4c2f28ace86df1e845528ac715362bac5788395062616dc2f38edd1f660dbc53a47a18a4a2b143d08ae50b6e40da3d0c69113ba2ba233bc3d3026a0cc4339801f052640540b3825b0d5e164c23981eb015a06dc25c81eb23aa134e2ba8c3488e70f4c80a91cb0526188411180ad04b6064408d95172c4a01bc26794a306db1bfc86e43679d0643e2198c67707a604d480a816723960a4c3108223004e09c445280ad06624c24269818b2a2a10f4239836d1cd60d9a1b6c6c906190d9e2eb830d0dd630d2198d1cb07a60a4c310827101da0ae6376830c826b04d412dc33102d64b3a09ac0ad07a60a4c9f287a105d618848e582710d5e096c3d292cf07c61cac1948b170d921bac62892dd1a460e840d6813529d2589c82e425b815a0f4c14993e50f420bac31091cb04e21abc0b5816f162e00a43769406826b0f4c3d080ad05264f941758621239609c445286af09460a743bd96d323121cac1988b170c8e1bb436392dd0dd60db4269926d231604d41d08e5f1c760d9c832904d20aa38747db825b00820ae258bc7a10ffa0c3408d80e9290206b421a90c4962b606470749d987d23014025875b0b7a30643d1890f241e4e1c60049d18d3e1f0cbd549cb8d2e2d9c8e146498c9227ea373c6e7055519264c889e9135619244f248b995720bbc9228aee910f1b44b1e96e327291bf637e81ac90fb09ac66648739c6611e441ec46b2e0920de34c92c1106e0a823ffc6c928e917ce28c90fb0a1d108e1f391ed24a50efe3bd8293099a0efc87692a3084618c21eac3d50d5a0a4c17c832326fa577c9a284cb0be6088487646bda59e44243d240cf9b6e033a30ec5d92b59170e0d4835e8b130a2c6a8870f0e2626f49bb4571a8c60ff439883d72c2505f60be8cac8a4f20d444786bc88bf1dcc43e44498c764934a46954c8477177445b88b3111e475c69e96f08473300436a8c050b5a302c11d85b50096306c2ba8ab90b9e437c3c882388477430ca308bfa8473173c83f414187ae04ce3e6914e8097047c36a804b0f3a1f342ba83d72101047e600804b180a0fbc08f81330b7a1d6c3d189150fbe177c0f785dd121e475c48884b10b5a0eac2a3856f02f6117c60585bd0b12616446080f90a52123493b888682670f5c34f879b0e521cac3a0977b1802302c3ad85bd0f46244443a854f264643242b081eb2e3d047e1d589d711ea30243ad85c30f4624543ef890f23ae2444258854f0b1261642c38bff091a4c8c2b7817b0bba07bc07c845f02be14a4439881a80972f34099804b028208e41f78c050eb616f43d189150fbe177c0f781ed181616f43ad87a3122a1f7c2ee890f23ae2444258854f0b12616490e88c10ae215ac0ae815b0916117c294888b10da2044224811f0c3a08ec4ec87d2847304cc19a83ef180a18cc60082390a4e451c3ad85bd0f46186460845278c660be419a875b0a4e16f43d18911121e186443a84b1222e15bc608860908562c6c02f925f2771149e19a875b18122c642e182850f46244448788750962445c92f88b8847304cc0a0c5ad09761a7c1774055a25e39ba025cbcd02660fbc602875b0f3a1b5441e8913121e245c41a888f222e21ac0a0804b1396033c6ab8b14809730142a386330eb60fbc41e891710d6243c88b91d7122212c4489888f233220d409983350f3a16f40bd8571019e23b40259147166a4c8c30c81ed180e2744460848b00aa0032025cc050eb616f441e8911096215bc48791d710ea244c8cc8b170a7e43240ae815b1182122c59a93230c32149c0f68b3f257a10ac253800d00be02cc897823900961ffa476c3dd2ee90506602875b07de20f4489888f179a04cc5dd8b1b02824d1230cc911096216f43ad856f0a8e21d4487876f0bce1d24476831b25bd05063ce947080ab096c30c8054819f1ad434782851ac20bf446b970708221b7c209825f08ce0504067413382662d6a45ccc2f0e260eba099cc050eb625d2082c133020a22e2607c5490b723932061d313181e030a670c3f91bcd3376484886b120a20d41508dcf0821336e363863b3009336634a821510ba18cc41a912d141133469588586985f16d42a7856f277215825fccc2f0a4614845fc4ccda546362233fc67f2009332e93686a305260f4caed82c704ea402a664c6b723c51af6b8382090d792e160b3966888ab5bf422a44c3852a4aba25bc4c3096e1332337c47b0cde2e12661c6cb0a2932fe1f296a699771b2c8234cb9888a00c265bc29307a64b3c0ca979899670be49f748b9917251641ae4c8d8d461702641d64d21fa58cc1ad4ae78c961c0247ccabf15b623e4573417982f25b4a01dc2e90076129a63fc6cf1a61310613f86790d064814ab44c3ba886065cb424a2d879e28b2609c6b926dd2cde17d8b36981f02342664bbf8d1a1a6c5a54ba78e9e1da44da4b05a6a24af252dcb39268a2dda520d0751fde41fa51ec2fb1905)) (q (ReplayFast.packedGroup 6 0x453c2d783df0fc51a9e04b8b7704160bdc20a8b8904361a543498b0716b616bcada420b882a2e2410d8b69012e2ddc1d18b550cba121c2418b6116b616bc95092e10e462df4c448b8b041618645b74097882a2e2410d809716d216b40b492e124b65e045b78b7d09262d84c308b5a85ef10545c4821b012e2da41d18b5505ee2c1cada83df0b5e453c3ca8b5b16fa1c8c6538b61311234d45c542f796d2152439f82f7171616e489386a685ef0e8c5aa8285082a2e243b9821b2a5e4c2c5a98b810d7e0fc450e91e10c660bcc17b8a0905dd1cfe10d8b690a920e8c5aa85b30b0e229c45688ab09620eb43538b8b0b9e2dbc5b093db1702165c1ff925f16a51a9e1d18b5507d23592245c54909064bb220aca9909162ddc10d86a716b60e8c9ce89070fbe2da439f851f120621d40b4877d130e2dbc2ba92bf264a61548408b7d08562d841f081ab0ea6000c2e584148e7f05a4bc08b6f30aa2d82353c5ab309119ee99595ed08e202b4a1294a30d4e00ca245cb6f07462d544c0898509160ba4177448b9272086c2458b8b1532153c1d18b552e722d4c2da83e506364904786866528b5122e1d1803716a90e8e4c383a317161b0c1f7848b17122a6433d8b77108235cc5ad890f026a483c3a8467b930e19ec487920f0e7e2d6c09a875196d24eac583467b930e44e48fe85b319ca2d4a245cb8b0436261c47a973f16ee2da46bb8b5a8747086c1d183d70fc24d0a1d1c21b17122a6452383fd2dda059c5b78b77160e1ef42da87110b9e2d8210dc48b160e086c5aa8a990fb20f8c4c3813516b61d4433d83a316ed1d465c58a9909162c1c10d96ed16a9122e33d8b7709160bbc3a88b5b0f4a2e2c3e18b891b522dba3d2c75116b6086c5aa867b16ee1e945b48d7707da48223d2c75116b619ec5bb87a515ee2e223d2c21b07ae2d523a8c7510f4a2e2c10d8b5507ae3b923d2c48b05de086c5aa867b16ee1f0c5c486990f4a241447e8835234a2a641fe8b6f118260a43328b6105ea0a8cb7e85cf012a23323a8c75117161e9447e91a5153219ec5bb821b16aa0ff45b7816730520f145b087312e311d463a8919909160bbc10d8b550cf62ddc7728b690a922a640b391eb0b5e4c5436183ef248e40545a9949f0e4608f45c09085292a34e46958b608ea324143d2875117151e9624582ef0f8622fc5c44751922619ec5bb83ef1ae5122e36a87cd0916086c5aa867b16ee0a0435c82f715320ff40b383c516de1cac39885b52e3203945b08b5b0e224c545c4448b8daa086c5aa830b87ae1f3a10dc7a5171219ec5bb821b16b60c2c17787c317160fa41d1cd7716d10c2e10d8b5b0d1a148c901821b16b619ec5bb848311822dba12ec5b91152244c5a08586843719ec5bb830b0f4a2e2454c85af0cf62ddc3b88a9b160e0a1410d87c305de1a3c17e825d16c2121c35b85210dbe237c8eb97910745097658382ef05fa173c905421b8f4a2e2454d8b07050a16bc33d8b77130226145c587cd0ea20fa46b98913121e230c41a911711ae0ebc0ad815d0e3e1c4c18e858723ca195423f848b16c21f5cb9786cb0a5a208404a82a50546097417989ed04352a6e3d28b890b5e22961ef97008f4b2a643d288a516c2526c5a9927512730eb4484938716d1229633d8b7710ee2dba44fc9091c8921de2db84870a9e60a466888ad0e263fa23d2c77d0f911cfe9718b688cf72a6433d8b890f92291cb9985cd16aa2d6cbca8b530d83600c9ce467b812e261c2d688f516aa1e943e18b8b07d22a640b48b6f2f021d6c2de8b610f461b04489890f21ea445c43b8b5b0e7e19ec3cd4877930e23d45aa83e90b5a2dbc2de875b0f46244425881692f022d843608357224a1cf43978b6907be0a2c2b791c7160e0b5c47d811d30ca2d4a3d2c7cd0f4a2d6cb998a988f4b16b454c81690b9a2dbcbc0981716c11e8635a868f05fa0a14a098d6111ba4eba39fc74111fa21dc9598b890e9e2df4c0d8b688cf70f7cb6097b9160d19de17e8621860e50ca2f2c495003a130c053873e81c706c40da80e303e9164e3ba869f0cf5033e35a83e9019e46ba2bccb492865142e99f8e8889d3072449c4473861a50ca1bac37503590dbe8f49164819304e4064836507fe114c897880f09ba0dba1a4c3490959114e09c93f286df205c2e885811af50db63518000866314c49cc425984b239a482984e72095096612c8e6109c6398a12cc4e92025088e80a877b19560aac3688406826b04d41e9901502ce0cc4339948b114a0db4111850b282a4202111c135003e0a4c1e9901502ce096c35783310b2602b4452867308e6522c8e5836d199e06dc25e84b90b5e11fc1f192d502b218840fd822304b20dbc2cf8579152a2b345768abf15d62b943a686c108a515e62c588ab120e359457f938715b10dbeaa895bb245614941b3d0590bb6413a12cd1cb199e02b41e981b70b5e059c12d955109460a7412c87c92b7615e212cce391d42381c7ad8f2b1ed23d042318259027e0d9a1b6c3d3026a0cc4339801f052640540b3825b0d5e164c23991cb015a0dbc25c81b7276a0db444f436f87a604d41988673052640540b386af08e6188411191cb015a0dbc0db8f6f00de1dfa1b7c5e507a604d480a8167052618840fd88a5066219cca4582230b5e062c33b836f0ce61e842eb8f1a8f4356ec2928f4086df) (q (ReplayFast.packedGroup 6 0x13ac95c8bdf24be2cc2100d1510be5021636a8a1d0b9e01ec36882ab107e0b3c0428b131f46095a042c68f0b9e1b5450e82ab059e54841f186d1010a1aac3bb848f099a09fc03d957b04160e5410084111a6221a2155c0850daa28743b28b4305fa080412bd57b0415080603d83950ae22fbc0fec3e52cdd021636a8a1d00f615c4abd820b010a2c4c1ca8a4a810b1b4436a8a1d2af6082c3558777091e133413f807b05fa213a03dc07b05de01ec50e85710b9e01ec50e8177293602140fe40cd819a021403d8a1d0b9e526cb77817703fb2ed45cf8b9105161ae417d80e50b6a2eba0dcc1b90d121a345cd41b9976a2e445cf8bbd0bce21020bbc5ad2591021603d8a1d2af60212047c5db1e61021603d8a1d010a05dc18380cd0b5e5ccc2e7949b07421b443558777091e133404e81b90f160c2c39b808f2cee3dec2ac84ad0f5a08040fe910f00da046c5a982fb22460ce2100c29b2c2a52a20dcd49f011d05de2d785cf13024c9c1ef80ad22a21c8c62b9521038a07440d940cd80f60bba047cbc116a62c4444d8bbc810b01ec50e86d10b9e29341c1876529360334b9a8c170d561ddc04281770d56123c26684c303720e84047857501b20bec7ef87e3276106e62b283db0c1d03662ba83df20fd023e2ba8bb330a62eb2042d49b0b9e01ec50e96fd07fa15d406683e30da21aac3bb848f099a128c26e8307053602e40478085250a3f1428d80d917662eb458782f5279903662ba80d916162c3417d93cc81b31a3c17e85750d725bc446e883914c217ac70a40cd80f628742e7930b0da21aac3bb848f099a009c01182050aea5ccc2d7855922ca1e2c83e407b80f6173ca4d80cd01b2048c3e18bc882474a1c24786d10eee60ac9328279278e0aac46640d9a936173c06c875702461f0c58a86d10f7e0f8c1fe85750e5e0334c2083dd037204e45c741b997822ed45d48b530bd215249bc4139874241749eb90de82470364091872f308215d42d890dc8247526c3f0807b17260f9c39787ad308215d42d8909681b3173c03d949b294a2f2206ad665266103362e7930b0f86526c5e4807b8efa526c5d48a1d00f617dc26985cf0eaa1a443a287e129361b443bb857521ca241448189071186466443a87df110603343b28b95037203542f185df01b212642479635239a42a42188b990b6a2e5a06cc3e30bee1b5426e88f10a2a525405881c503a2075c7ab94091d8e3c0421880f902720364294888b1022048c52793ba82733cc417386fb2db503562fb86d509ba07ac96291cd11e2145406a949503a2075c2ed80d71dee3c548558453085e10c4928881281ab17dc4788515292a07440eb90a51e1e3bcc2178431007a114c09c880f10261fc427e8e2901aa1a84351876a81ab13341578f970bfa432c37d8f3701aa405c12b8fca83731d942e7949b0eee146c37c86f30bc64934b8281eb089e13dc27f8183040260c4036873303c2042439340cd80f617dc3488a1d21ca240c43a949b0aea0334296972105ba0b4c85440cd80f61a442e790e5120e1f7c4818875120a526c2ba876d019a4b1416e85cf143a15d40dc42dd8e8a16c4c2085450aba0b4e2188b9e83734b1424786a10f4a3e149ea40cd8b9e28740f585e30bbe03340c581a1119a16c49fa8e370e5e0714bb640cda936173c2ba84dd037206ec0e081c51e263bd465d8e85043203320dcc5cf0aea179c84b81b919863a1423f82df05ca224a0dcd49b0b9e15d484b92730bce06e44158f131dea0b74691862f04f209bc81082d31f9d0b7607c80710432093c82b8fcf14ee0b74171880f1126205c2c2808102c118be2e7857521b6425c46a92732936348c317926720421154169802704a23f3a317d09722be09c413b83011f36415c3eb85fd066a1b8c02f44d3b1121cbc2e7930b09a6287203dc5cf143a01ec98598890e5e134e2ba90dd308216c4466852d0342134a03dc7e129362e44a4d8bbd2936173c50e8a9b270e23f48a2951f2cfa056455283e72d82240c43a8905176a126455092890f5a000431787450eda2ebc5e093bb16221afc34c8eff2ce201ec8fd4aa58e520be49fa8b769543610cb8c4a9b85161d141f3893f0f0623f48a283af0e321d143c18903096221d4a4d8c2f175d2a66c018782943b105417749ed8e8a4e1c4818875277612c4411d3b90add108e17d84228e1f123c41144238d161dcc35c828b07ce27b48e1870f0e26108c92980b110ba223c44996f108fe3fe24f6c28b0d721dcc48288fd2332223c8a295692de25b04058851b2cb510562e7841487070e0c186498785f233c425649858d5e0a442664981815a3fca49cc043009249cc62b92f89083148c24190c090471abc2664821859e18823f0c7e128c61cc41fe96fd0b9e123c8ae852d23421a848a881671f0a0f123f0ca470b625bb41fe96ef0b9e1b44b7e8a4729361f5cc068b848faf0e843f093b10fae1f8e2da83f68faf427c7ea87d705c23a2c05b830526aa43623f0cfb120820b841698e671fc202dc182935520ad1f5e84f8fd505a640a23d2d15109822cf23a9c68d0a464e9ca8f44a78386129a2e1c5c306b51d46024846508b11cfe3a696c280031a8c3bc800110451a9e24c81690b96240220ac7cf01390bde2e5973084373d4c0c38e2684172a6404bc4151712086c04b8b7704160bdc3538b7d25c2) (ReplayFast.packedGroup 6 0x25fc1168cbd14890fee5348017002a006400d83fb13de23cc5178a192006243c48a920f0fbe61544eb932b12be4eac50343fba4e629a450c875b1276172c5179301140d0fc63b383fb0a110b1616d82c509ce164c31384731f56428c3b386c10a0626441f889aa8d833eac398805b182e01743648edb272e49ba239c05900ae0124021805b00ba1b7c3658dad08e61b041f789488d83015c02d87d9060911ce02180490dbe5fac24c84730d82270c3618b8313591b061f48a788c4f164c27386270d821b7e1f789fe8d8330fc1f789e28c4f0b1416d90a30c4e30fc2e789268b270b6c162857b80b201742be909c8a233e544cf445f85024f2a162c2db058a012402185b31902144402c8049008a01742bf8efb217e15a44f343a5874a179c34892812b9e24143c08996874b016402b805b00ba284c43b8a26858b0b1453c83a505b6117c2bd85cd267e437a2bdc929182e0164024804300ba32042e6857d1262209c49b445f874a27d416d83a500b6017460b8ef10086142c02c80570092117cb9c857d074e0c142c9908107b20d7c4cf445f8092010c2e98c80874b0b14939850314f10b1616d862707c630fc02180492fd612641628a71141628d499789da858b010c02497eb09320b1461f86cb128a1e7402c804700b60174bd5862f0c9610bc31893b3074a117c2bd87230f2a0f5c82e83952831189e4fa84e785b6017402c80430a16012431384e70afe42fa317d7ab0032006c8a792e10e9e0f7c2d7962e8c4f016402e94348be726e41fc89428b274154273904c85b70b6c3be844f0f9115c69078571117e254a2b8d20f0e8a242c96089568a130ca4941444f889e14242e689428a13305c2848a55146a28844fa855f8ebe32e2284c44f0a07173c4a14473947e0fd44d7445f934e264c4cb92c3131d0b6e239845f05b513ae2d684ea88bf113c3e6804900861ebc177845f0a42148c4fa8ed913b5117e1778c1714aa16cc4a185cd0b9e28d451089f50f1e1d7c24389db0abe16bc355863508be292216dc473089e29943e58c170f5e29642818a3b0a12251c50e89fb05b6288a284c0490086148429189fb1db2277a281c5cd128d13ae2e5886288e729c422785b30092011c3e18a790ede11cc52a842f0c5a18ec4cf8a490eba137c510891110ea282c95f85470096319c12b44738f8629e422785b30eb2489c48884b108e627d45058503144111ce3e18a790d761d640248043187e5fac4ed8499146a60ec505445f8976006402d874f2942586222ac01700860ff40b396851b4d113e02180490a2227d4227805900ba0124021857f2175113e2dd8a20885f012402386c72b490f6e36a805700b60bec23943c3a5e21e121b9c6b723510ce624387130e3e16dc668430b8b6e479216ece3f192d0afe55f8ab5157a485456042ab860e58a4a194205840a0f9415f4205840a2fcc93582aa840b0afc38e830b040a3014637869705b90816b53820486171b0460542059b523002091c1230fc203ac2e7807b0da21ee43979841040a49d415fcbcd17be2fcc6d48be4840b217c45582050557306463a92b9190908161d6890910be22ac3c2939d0caa30144608c0a8247173c04283df162903ae04280ad0b9e4684b968777010a1b442478985293614b41e1949522a202e631d966a810b01ec2e786d10eee02142478a4d01d64a1c29686a10c8e468405c81230f861f848ba8509040a0c2c15583e106be0ce40e28fbd057d0d7e1ca820a867340dc81885db1e710c2e04280eb0b9e4a1c05c87770da229348d086a102461f0c3f08509004e526c885821906164972091c0eb010a173c9858122861711547b88372855740341ad8f8b034a06a4b974085810a0bbc1af85cf06160aac03d86d10f862c5498587bf07fa2fbc5898281109e0ce21afc5cf06160aac042807b05de0a2c58a9241228a21941f28411072a0ce61ee820a86170b942e787e1055601eca4d830b26160a2c7c89241075a242445f8cc119310c2e03d82e507ca173c155828b2482217442f83ad228a20d4455890910ca10442098393072a07ac1058339117e31d45388c1925721a6c64282a102d233fc104830a86730b9403d828b24820eb44848b1b273a2d32185c35b06be06a42ba902107764b12172c30b05ca1f845e68be50fc236a45ef430b85ca28743f0807b16262f3434c8bdf30821ca4397937f17b2470c4828a6f23322fac9b289b517dd0b963f08bf285570bd415587e116260b9403d9275075a242467d42e7875a242445f42e585ea0aac5a642dd89061afc22f42d38036008401280270536164a155c0eb0f86173ca5287230d3e1e4c58a949b02ee0f740d1857505560e8483185b527624172155c3a107ee4172075c08505dd039e3b291b8810b1b5450e82d301ce0c1c2ba808505f608e4291901681cf1b54155808505be03842e786d5143a526c04282ab05be5914075806b1b665bf41fe8c170eca1b443bb82dd260a1d3c352873303c219ac08482d302ee06448f484ad01ce33e47c584cc85a71b54183857505a50b762e786d5143a526c04282ab26160b7c03487650aea1b443bb862b2e0a60c427b86270f1a0b7216fc543108e20f2155c57505560b7636a830705a70bec81042ab8daa287404285cf00f6526c0bb857104721b5416785230d1a1ae436f88df11ba475c88b883907d6)))) (q (q (ReplayFast.packedGroup 6 0x5453840c98d9e150200ac0150192082c066896b1441032600a80c90be63e52064c015041603343a3878311fa43d48ff899e802b06241168077019a1e7400a87c9128e048c02c855b1446032478b4189819a06243ad8a20831300545108365066a03342de89ed14150326021850b019a01141bc84e91eda032477d412383ce03343ce87c90af500560f38015024608b402b805b0312081410d86ed061d086e066879d045a011c021821b0dd2100c33f421b819a1e743e580f328650816116821b07b208148d6421b80ae017429d86cb25f1081602b805b0571062600a8123019a1e74201820503122632102c2050eba5f7a102c9a3006e15344cb868b0d2e266c32d898e802b048c066879d045a011c021801507b20fbc201906d1f7239b499682d51fcd062602c8047008a016c3e483a71dbd0056091801500320a6a091c07725961a0c091937b00b6015cbe98323259e0f3c066879d045a01740c4853b0c3a16ac8f595530435062602d80572fa60124021958f0b961f24a1982f51231048e03b92cb00b6015cbe98323259e0f3c066879d045a012402181892b1e16cc1028967128e0bd489591eb2866244c4d187cb024646649b28a58840b033402480772596010cac785b32256243c19192cf0ae1062603b8323259e03340218045040a16cc858818903c207ac91b85b912ad0816066805700ee4dec965805b2fa60f3c3ce820523d60b6c27487c9008e010c285943305aa3f5a16dc79d0437016402d87c9074e3d32102c5d70f924222063c0c70459063637f8ff081e70bec17a895e818f5b64abd84bb0de64be203bc0770b66033406384df244e250c0b481590f3a08b428d8049008e174428085dd1166475c86a865d0b1628acad28996818f01dc2d9822d0a36450203bc05900ae06340f581850316079c03b81bb03e901de0248043008a086c758909f1dd6423473b8077018e03cc09b856909de440405941e787de03320c6c0cd07de0634066879d03ce24cc0b982db080a081216dc22d00ae01742d585990a764a2497c42058092011484f8eeb211a15a449841e7831a056406690c9125d06360ac80cd03ce05a40b383e3040a26bc0c689ac840b079c1f1816902b2033402c8049008a017410281970afe0b6c5208a1085b743246bc854f140108160f383e3040a0eb448b80cd045a0b6c8fa8a2b05ca29cc8718123145d0b962de8a1085b716e41d6891710be22ac9a34205876603320c6c75b2631048e02480470df218b2066ca79024606340668777045a015c021805b00ba150c2a089390946137436887b30b9e0c34416893b12460bec1f38e110bd63952066cc170f8603344a182052f2a267c1af8a55149626e2102c22d00b6016406683a90dfe1ecc7ca899f0086011c1af83eb11c903363e1822d0dd2146c02b8049002a0064021805d019a081416d8a430a760a6c32d4205845a1f0c066820506120b9404282f90c920e940f583db045a146c2f088b30ae229c21d2c05b00b20e9c02b805d010a14ec37f8777002a00641d287b313620a6c4cc43a580b601641d3805700ba021429d87c30df21ba437f86f30eee012402380150032010c022829b133212dc721902126e61844207904907e10b6e4a38919126624c434c85b50785081602c855a819b08b416d805905ca0c2437c91470f86156c06685cf0c9229c41d289b8819b0c24172914707b2305c116805700ba0fec29d820501990fee116852d0c920fc42dd907e87e3288c4d689952b9e284a1edc5bb0b6e3182184c22d00ae0124021805d14865ccc29d42e5808e01143b383ff26cd0b6e1ec8049008a0b6c302823f0f664cfc520893085b708b437c914705ca248449195cf126906363bb8123045a016400c805b07e20b6cb778323079e0c2437986ff0dd21be41d38cb3145a0f6c9b982932bbe0634bcc43db879e016402b81f5045a006c02e9541087212dca0781b3078226c2184c2db00ae08b402480170036010c02e85411272290c3d585590c6d0b963e1894685b70b6c3e18a7105ca5bb44a142e587e20b6c3e183ab045a015c02e83090a760b941fd430985b608b429683090b66115449485bb12610c261f8830903d60f6c1fdc921123e1494ad4891887b7010c02281672e350c2611682db0a5a0fc437f8c170a360f6c18483fb129d0f6e02c8057008e010c02e97330afa07d4792430987b60c4c18483fb8d3223fa1edc97912ee1c444a6430992aa256c4a8835f0da50b6e02d8057045a01742a185410da219cc18489390b9e1ecc1f8805900ae07d402d839f00ba15f47fe42c58d26122a091ca7900ae08b402e81230a760b142d59207182e146c02c857f05b60f6c50088a313c90f6e02b822d00ba14ec25180430a16146ca3085eb1c610b6e0248a2b1422209c4f44123982e016c02e82db02460f6c325933f0092011c711893687b708b416d852d0092010c52182c50d3a18bc2d842db8092010c52182c5182e08b402c805700b601742a189390b5e16cc99f864d05b608b428d83db145628148e985dc87b701240238e2285b74cfc02480471c462962162d33f21b908b616d82c5089e0f6c1fd8a6514d20124021822d128a49cc275862f0b6628bc5038a45267e437496b85af023d08b61fd8a650092005c00a80190036010c4f78c810ba2006402d85ad2b6a5b64970933f12be) (ReplayFast.packedGroup 6 0x4cf430d90568a131424a0f88d1015a16bc356941d1edd142605685af07be46b498e94251f31140e60082fb0daa0c1c2ba85af204114062f7811a89d31b5427444eb828a4e92274c2fb0c410a5e1e7829689cf120c29186d889af0a1441b44c38d6e613225bc3f90fb1122e2f880bf03b2143a239c0e10be1119618d83ae88ab002c2c5444f8aea4b12226c6d50ced005600a8986800300540004439802a1a9a21ac0150cf510be00a85e48447005411143d5802a0f5209ac015026905f600a817c87f7005467043f1802a130a1f6c015199505e600a8178878f005423243c3802a1aa21e0c015277d0ee600a8cd2838f00540e343b3802a4d621d4c015260d0e9600a92b68207005408143a3802a49b21cfc01524490e3e00a8fe282430054090437b802a37aa1bcc0151a3d028600a80a0861f0054342417f802a05fa184c01512950b9600a888085b7005469242b9802a348a14bc0151a39099e00a88f484c30054686423f802a2702116c01513c1089600a8d028437005467f4217802a33ca102c01519e1013e00a804e83cf005466f41df802a335a0c4c01519a9061e00a8cc6830300543ee4175802a3312091c015195d043600a88da81fb005465540f3802a3282064c015120101de00a917e805300540144073802a01ca02dd71d1ed5015e00a86a10eee0be402b805b0f661eac31b8cd72dde4dec9be85d3021214b403b408f958650ea03bc55900ee1084888405b8d92016c3e080f3107e1ddc3ff8057011e1f0c06440f3802a346c32d40c98d4218dcb229163019235b42f8928701e60a4c1e083b9221606cc0d6835101be396c28d8a831502228c54240f38c6e0be405c8109259503266b6964522c60324066c675071e4b12064cd6d2c8a458c1dc907d09924f52063d023202d023e02d86c90f8220fc3ff80570f861ddc04780c7250e53cc46640c7802a15d431b82f90d42030c51685ef0172603468d83b920fa037c1dd8fba81731a8432d961d0999023e02d86c90f8218dc3ff83230eee579405c8647011d02e600a832305f20a6414b83b9005217bc1ae408f85f21a8436487770cb613348f48a510bde471202ed2192131016e02b87ad26fa015c2ba805b0f5a1a8402e8077802a0a5c14c93112dde5d1c9bd83cf032205ac9ac8195184e00a44308273086a08ba02ec68309ae4b140c3937a80b7015c3d693110eca1cbc3bb852d0a6a115c02c80150df20be426084b9133210a43048299052e298c01440598aea0f3c83e4057879e016400a86c924ca1a84381870708f21ddc02b90a31f56165c9d4866729161cbca16866b00ba54ac917817f005205d42e94057802a1b2493286a10e061c1c23c853706464e4c17c83fd04c2015c8b2942d00b60174440952b245e43744ea83c10219017600a832306ba0d6c13a8119256d016e6b6800906b9015e00a86c927261cbc9098cc700ad016600a83230d924e4c3508059202a577c1e483c72c9a320c341963301720d6c1388305256e5204a9f870080b3005402c832305f21a84364877707820604266849100b61d948b281090ab1016e00a87770d921a841e084cd092219ac19193931a0e0054350964d2c660d741ad80fd04e200a418292b7044a01ac57340598d924e4c85196ef2e8e015e35087770ba647543fd83cf0eee191c14b8217305611bc364867324ca1a8402b87650f6a273c47b81952751015e19182f90eee4a6c05c8c82808f099c1f0404383da177a00dcf35011e3cba00cc6c90999005e92585dc802b282c0668043002a005c2d785ad008e00641f989d91aee28d200cc0cd0086005400b85af0b5a08b4023851b07da00644e68a0314be16e42ee4019819a010c00a80170b5e16b402383ed003226a46bb89ae8033005411680170b5e4be434f801b00ba10e4021807700ae006402d83d700b25eac19195df196645a49b94059819a005400b85af008616b402383ed07461e9c51a40479326263c4cb804587de35da00bc043133e011c06680430f3a005c1d58402802f011c00b8059002a031c08d8077019a08b40648973277a0f5c4a681b10f2e13a40228d1106f625e2064c395002a010c02d8059018e0e7c99f9056808f01dc00a8043008e016c02c80c7073e441406480f312e60e5482040f38192005403b804300b60164063839f002e046c07983df01c6574404b40f392c603343ce822d24be0eb448b844d0b6651f4022882881930054063851080931aac3d04047819a0f8c1f683e9220a2632022c05700ba3f14b5f853a808701dc00a804300b208b49d28049019a01143ac86bb0a3624cc2dc8122808b033435d879d00b2011c00b80450b5a031c08d81b1035e0f7c4ae95ad0c3a4c7c2d98c3f0e7a1cbc11f838d07c60e4c0798c36809308b40218049126d010e1168049002a0334bae804317de0fa406480c72af616b450289d31aee28aa064c015045a012402180c9019a5d745f7897d02ef0c5416c40c9819a16f450b4043802a0334116851b0d761d6402180c70b5a0324091d1410f3d010e06680770086011409181df03c20f8c2d98d63122a1f7c0218077008a07842d997e50459048e7ca84e907c607ac06686bb002a08b428d805700ba048c29d9303146a16e49e04123802a05dc51a80cd0b7208b428d93c0819316f42dc8a108093015c024804700ba569421780c8802b)) (q (ReplayFast.packedGroup 6 0x9fc6a3871b0e2a020a081c0350f3a1b547fa85af13b1025e62680350f3a1b541ef80971fea1f3463c85af0c32148c2188f7481b316b401a879d0daa3fd204bc0350daa0f7c099403585de025c01a83df0d9219e4356899d2e0215d41ef85ad012320a483f4035812200d404b82ef0d5a03643828103028a1dfa081cd8b0aea0f7c15940d98122025cafb80d905de0f7c3568775020605e458a857d105213acb8085af256a05d49cd812d035a4a4ca58896529a23fc20bcc5d32a361762081c091012e57dc01a82ef07be1ab43ba85710a620aec0bc84f9191a0634a8d8a09020625940d6418d8afa17520bcc09701220bbc298853301b20f7c3ba970102f2004c0a3837f0bda1e2439c417987be0bbc58a809701220aecb8085ad105206340bc42bbaa9628a20bcc3df162a15d499a85ad1052437a048c03501b2025c17783df05764d149c787230e5602441c596e5210102461ef93350b5a1ab4954877501222c542e997cd0e021bdc14e84dd17e215d44b28e1f038639ba048d7cd06021dd435687010dee0f7c9c7872b0e464cd42d692a9229e4d1414e84050d7a3234876819514f60d8c013838d01225b9426e8bf1105205e471742bb85de025c2ba87c307be5c0c6c088291b020f7c2ea907e83cf39fc0e18e2882f3070c7434149a4464cdcc1a4125a2f23d6201ac57505de049406c809707be1dd401a8a33029205d619082f92bee1ce41bf835c82931bec35684bb064232dc1ef930f14665e24abd86f90f8605240bc81e70576062c0ba42bb880a1becbcc8321045a166437c8633035a458c471806b0c961da41c885d510521894ac790bb057d079e0d0817482f3069c9a94149880a50c201ac8a505de025c06c81250f861be437d817903ce00d40a486fb0f860f7c35687750b5a1e240ca867d2f320b043b4840504ea45e41c3403587be1af4159954b05764c74bcc8035080a16bc1488ba72d5e0e1a15dc3df0342233c391872b2d650aceb8085ad02e9079e37c87c307be186c2c9817482f354b417781250df61be43e180d9012e0f7c356817904ce36042d6932b0e461ca4395874f2f1a10141c483630c4a505c16184290b4a0a440f3417985de049437d86f90f86025c1ef8179105605140fa80a922ee175428a859f20fd05e604b812505de1be43e183df02eb17549ea414f86ce3cea0a4c2ef0df603641ef8329196e41f2092c0d9012e0bbc1ef812508f64202092d345024a5b941ef9080824b053c0a48124829f4d141ef8069060602a4838414987be4e3c3958723266a16b48a793450d5a5ecc87686bd196e0fb41b1818b2b3e0e340a485d518690496356877502f213341ef938f0e524cd42d6914f25524d141ba814f07460aec0d381950249053eafe82c309ee0d8c13a95a50c95049618083a30566192caf88175024a053a1bac6ad0eea05e41ef93350b5a4aa48a7938f268a5efc38383a30576069c0d083df06ea052484043758aea055a15dc72b0e460b241ba82ba82f30f7c9c7872b0e464cd42d686ad229e1dd4341829302f2567c37383a306ea0e341c58625080a1a042e98b1486eb0514081837482f30f7c9c78053266a179416040d98ab61e7404b82ef07be101c06c957b0b5e15c409a94fb02f21764bb141798bae167c84f40d98be6025c2ad879d080e0bbc1ef86ad0eea132c133829301b25b4c35e81792916500c395816f032a4ff416483030df61bac18086f52c8e525a265c0970ab61e74a7d84070c12132c1d08525208118664ec8bcc8c13025c56a85ad012e156c3ce94fb15d2156c04b8d77157117ce04b855b0f3a101c9a29235074253ec29290448ab7025c2ad8afc8bcb06847a6455b8ab60bba06cc2932dad025e177855b0b26036404b85e50be62e2cabd95e1190e306c62e8bcb19262fd42f3874906363a3c63b45f38ab6317404b855b066a589c1d085e507be321c64985f3183616bc81a45f38ab62f2c19a83a107be1ab46538c45014218222f2c0970ab60f7c356874f11a252848a785e50c322e2c2f98c868c3357848a386fb104a100c4e38d6d20d117ce2f9833507422f2c304cbf5080657422f9c74d0a921dc40b390151b765b345e5884b193517962ad8c5c8b330e6c1138d68812f156c6438097190e317462296eb114e12c42db857518ee17449ed90d9193616bc3b48c1b2f8a329c64940978ab63174bae8bf507be15c460d8c770b6a4ae496b88ad19260eb48a7951f0bca025a08fc23d2d9a31f206cc59307be036408f8599180216bcb8045e5864208b208fc59301b217cc304811f189a16e42ba85e5096e57841d08f2720b118268b88bd881b30f7c17785750be61ab42c980d90c122f9463091710142047c5a38c308c1316e483f40d98b260bbc2ad8609185a17cc06c460987d217cc17785750b260f7c2b8811f1aee41fc2de8c608be70bbc2c9855b07be1ab42d985d10ae2047c05085e50be60fa46bb8609276631843d18547121e4b6c5bb861918f208ac8a38bb50c1618cc7e68c7c8c1316cc14e905f02ee296c04b8c61064218641168c788be701145f245e5989a120c2cc985717ad02860b3829301411666626960307d2359445597dd0e3e4fe22c9c3df0afb16b4b80457b8b5a5f0a2b8c5af2e4d156e1ef87c30a8315d484045119b0216b40b485cd0e521682287d51f170d10d69ca84348a17) (q (ReplayFast.packedGroup 6 0x561c719964501c203a670081c305f6394a054c29501510226356804d097655ec04480348153126c2664083809a1ab425d957b006a020c044c5230471020e00680350daa0134041822b2b46082405480952f1255ec04482fb0069022636a864501124074a9190248113314c74086b90d1a5f9c47088df10de21e49c0969b18f1020e356804d0976069c1ef80350daa020c70991ce81071ab402683df0976069c1b0832106b235b401a86d5001a111cabd82191dd2451c22090ad0e7a028c1bd87750c1e5e2419a829d2b1a0b0ca0b827f0852020c3e081a7034208e487785231d22036c04482fb1efd036e17d8fa08113299c17f81ef1e5d020e10c80950b6608e422b868d0a46173c57486b9222900361ef86ad009a12ecabd80350daa1d94366800d2cd618c4a9c846f26625754ace987d2dd100363668765009a0f7cbc486ad097655ec01a86d50eea03a4987800d0aca463c160826d2dcd003602686ad07be1dd401a86d52af65e240418b9501d208dc2d9876509760f543fa8d830a8a02240f581a10582082411c85230bc222dc45988c32332475c91e8c4d270200345f14089806a020c02687750eca1fd42ba85452af6360c1ef859914661ab436a978905f203a425d83d5053a07fc03582df032a0b040bc8239011206b41a880da8113148c5ca85b30d9a1d9404481e7090213cc09988a90b0e3132099c523026631849778c78832b0134abd87750eca1fd42a286ad07be00d4bc48083172a16cc25d97ab012a06540d39167207e08e41be868d0a4643c4b8d8ae883ff1d9403992e9015210940bc855881d31d9417c941d0ffa09ac03991cf01d205e40ff87f51b064e8c97441ffac6621f2086c351043204340d6418b85f200a425089fd02f2173c91140838d9a1d941ef86ad009a12ecabd80350daa1dd4041818b2cd618c4237953926625754ace96e88317062c0ff835b06b221f439e81a7069507feac992f70585062e1bb8d6881071ab402697ab006a1b5425d83df29861b343b2957b0eea08ac2b287f501060ddc81f819d01b639cc439950b27a9036e02683df13fa1ab425d819d034e1b343b2957b006a1b540c4842504724ba4314852308f23d12041c6cd2cd661f4ad2404d806a1b54041813504765bb402687650d9a036cada94a12806530c15d91bb06c6486cb3540db8d5a020c11d804d0d9a17041ef970b07425bb409a829304b6099c01a86d50eea088c2d981ff02b205bc0c5819527fa0b24179887304e20a249cb80db1016591c95e8633058e22a414682b2858f1b544478ab70dc10ace5fc8f5c85131b342e08765077e4a8c28342238d5a020c11d804d0d9a17043b2970b04ce00d436a83df0eea4c2c3e0878904464ff48dd8195254640541878a508447096c1c187fd015203a408d81ad23d20e02026c08304760f7cb8583a12dda04d4149825b006a1b543568289009a576416481a1032a07fc8218223283a1ff429c857f05650a2611d83df01065c2cb768135006a1b5435695b52942500c9de87b305120aeea0e87fd1c661dfc2bf92c4809b020c11d83df2e160e84b768135052600d436a8775009a5c541e4818b032a4ff4a0e87fd1c6615fc15986d529864202026c08304b61cac197804d057605bc014808307be1dd40ca93fd03161ab43ca823b006a1b5409a970b07425bb4a0e87fd1c6646742bf841f0b821ebc15942bb8d5a0f7c11d80350daa020c09a87952e165bb40ff90430f6215d411c82eb061e148c23f85390d721b6445b82bb03d6178a15dc3a1056714940a7404d8476020cb8596ed07be00d440582712a960132146d3830b16120c6004289a516013636a864507421494773804d1e7d08ee041823b273e51c401a423b81065d7435e80350daa0f7c3ba823b05e64ff40ca8ff48477020cbae86bd010604d413380350daa1f347fa85d52866062ca0e87fd1c6615fc61a4175acc206ca096c57520ed020e09680830b5a16bc01a820b18161d4c5f2408387be020c0968035119e5284394823b02ea0a249ca86d50a72430c83c4289981631e4291843120f25c84837417587be233c3948083006a1b5421a81748477020c0968c4d0a222b52041c12d010600d436a8ff50b5e16b46068be90ea62dea0c6c2b91eb905e62f7810903590516b7594f906e504b60968083006a1b540a281791fea16bc60d41798b0200d40ba823907be00d446794a10e46304410586892a3e597c17d83e7051621749b58e8082eb00d436a83df0d5a16bc05688d10a1205d42e79655130214ac21e8d3f036606d40a593a4828b2f64041812d028a00d436a86ad0a9205e42d98bcd0b5e02b428496550a3608ea0bccbcd02eb00d436a83df0d5a1dd42d780ad11a24c5428487230da259544c095210e1e14bca4a958f08e6549c0e281b2828b00d436a8ff50b5e2f3a096c035025a26dc4d9800b0b6a2f7a005c68d0a465bc446f91d705f61ae424180e5247a162c144828d0aa2154c00541338a465bd2096c0350d1a0a7429186b905f60a2cb7880e511be23742db88791072129cb4d410389ce22a206cd1271ac9025e9c1984f0b0d020e06c808317ca2f6401a879d0daa025c5e685af1fe9025e2dc86b50906491412e84e717d5020e10580d9006a1ad41ef86ad062a025c2dc810309061a34291825d2002223c27384b32fce369404a82f3058e) (ReplayFast.packedGroup 6 0x2841648c25012a44f2086c0fd0bee1604082c0bb001a0cb207ed215183503be9408b8c81d32dac5ae858116da4b5a073c00d055503560f481e301ba02fa05dc0e702ce313406080d507a2039caef936123e60f8cafa80bb1aca22ac2dc80e92fb9030606a83d105f203047078c5c8183039c06a80c12dde3162073c0d507a20be40738e0f15b231342dc80ef11562454b01984481df313406a957b18024ae456540e9a20e3d82073c0c115a50356074975d01ce2b6462683d70b7200341f78d65115603543a79315180248f495c871701de2c9206ad12b122620d459380d5189d03be98a9107180103a60738f27001a317459395f511f5039e06083d705de1f0cbd98f27074240ea060c00d189a03a406080bb2dde0eac853892d1256002a060c3d705f61b5418380e9018213a4627874f12c24c54600852301ce30ec1d08f271fba14e40428ad481cf1a943a783070f661ebca459615229a58bc986841d093a039c1d08f272c323f74034902681d3030436a8141189d03963c8943281c31ad424184e704b90356ae98b6881871f3415540c1989a2c9c17e86b90502140c34485e70ee2120cb0097e6817755ec60040a9801a2ce2053c5ad110d028e9aa8d6d0c0a4652041c241040d01360538188806b008400e80a30311003e6258c4c801b013435680350daa3554356804d09760f7c0078731001a089ca118361034e364a006c3df001a00d436a804d001e1d9c3988cb30456191435684bb0aea5eac3d587ad07aa020c1ae8191033a03ec0f18a9f1dce426a041c6ad009a5eac25d83df001e1d9cbc483d5006a1b54abd8731196608ac0dc82390a461eb4b228219061a150c070400f801a01341ef86ad0976003c90683210b32020c55381250113069c1b0408387be00343ba804d0d5a003c906859922f21fd4bc484cd2c3a008c125400f801a1ab402684bb07be5e241ea957b006a1b543ba8083011202a429c80e90c8a003c19085990fea143405d83ff072215d411c81290ab21ae4212847d0572030c2d990b301820f9c02e8f4e81870becbf392a711cd02ee0268775001e1fd41ef8a330642003401a86d50d5a020c07486452af602a429c80892f5602ec0618ee721a5030e3d99513072102ee3ba83df009a0be404186ad006a12ecbc4800d011202a4abd86d50a72003c3fa80bb02f203a428685991466191414e86b901860bcca0e91b30afe035206dc4ef03850356abd86d50a7208e4bf388e103ce22842db8ee711f1030e8b6818901861094077857508fa01ca05dca33053a1dfc0fa933d01ba174c05d81e70b6e16ec56d40bb85f6406a007c6ad07be00d436a804d001a020c074957b01520224bc483d52f561dd4007966722ee089c05d84010daa530c29c87fd283a15fc15c93d48177599c11392932c6a1b543228539017615d4875929108fa0d4c0c640bbacce089c8bb82f90daa2684086830d00ce04ac76881b8801f0134abd86ad006a1b5405485390112020c1ef97ab01aa1ec400780ba81ab1ab402697ab05f212ec1ef978907aa00d436a957b001a020c07481b9015214e40448775099a03f406d80bb0f82035407240db8582089c36a80db29861004082813305f60cd476a901b201e15a4bfc836b1d4e0d447ee41338582089c19a81050266067499c82fb09e104ce16082f902f23d141f8842506a504160e093e31e8903f63568775099a01341ef80350daa55ec006808301d202a415387fd283a183cb19844107e20d6c39e8457085103a617c91470456443c13c82c081cb01341ef957b006a1b5429c8ed11b26591418680e185f60fac7fd40d592f603ec2c7400f8daa003c8b682270ffa5074b19818c81770134abd80350daa02a429c808901060f7cbc483d50176003c8b6822b0ffa58cc0dc89fd02563b4205dc04d2af61ab401a86d5015214e4044978907aa1dd426687c101861ae413f85b315d22a7c7e08e7505aa039455c40a9809a578c041800d2f120f541ef86ad09765eacabd80350daa1dd436880a904721a3406a84cd017609fc6268771090603840749719153e2a8c56882fb23c103a63ba86ad006a1b5402697ab07be0be400686d1015255ecaf197890106035407080bb099a15d404483d5053a530c200820100f64cc43228c532196314c36a8645080215d43ba8db30e6603a405b8543043207fa074c6d509ba563c23593eb0a8638ccb2280e881c31b4426682f906421fd4a4d80e102da11cca61950d2b1d035636882f92cce45dc24b80fd031627f40bc81090f8204340a883ff0efd02ee01a86ad009a12ecabd83df0eea1b5436880a904721a342ba84dd0112020c00683d52f560a7426680d501c204ccb8c810503ce02ecb228ed1154504ce36882f90daa0f8ca61840130be145405b9527038a05e40d683f1084a0d2c17996f11ae23102070c6d105f20c843fa949b02da530cc2f85152c364a6a06ac6d10d5a1dd42668035009a12ecabd83df0daa02a411c868d09ba0224041800d05f25e24bd58db301c21cf406a813300d601c42358195293605b42f894c32b1d065613f82f90e660e9c1ae8191033a065405880bb2e320f8c17d86b92de235c417641ffa0b63f441b58ef8832b563cb8d85b31dce1ae442141338e7a1b54368929b21c216cc2e788b915d103863ba8035009a55ec1ef86d5053a181400a92fb0a86))))) (q (q (q (ReplayFast.packedGroup 6 0xb047104141804e1cea09fc14d26a504ce3b8907a82570da476f4111a46206f49d44105a37e03ac50e40fd835e0d3c0d940f7853a113206bc0f9007a035c26d40ef84ea181cac19410818315d46c740bd854e08fcb0e409390c2024a04cc4810d6e1a34442888f112613d4168837280c31b749b4879e80a30fa41429776808f0dcc04c88dc805f16042fb802f00c202f402385d506a9011e0178061017a14b402886a10bee0304023813501ee5cac21585490bee3abc077855d112a21d4461890322264a045a840ef8bee3abc077868716e503de01780ab00c202f401785f7008e04d406087c901cf14b436586a127a64992023c5f7005e018405e80c10d96123c3e492650aea42046ea8046818314b4365848f0d421dd400685af0c8e00446958d49292a4684bf5848b03a607742ba9105212e0b4c8ba8825087a53441c340bd80a200bc2a485e715fa02f42d780e70d2a03dc07e8b6516ae030414289bd115103f642b8bf481ef0f5cbae962701d30e8481a40e7801a2d3a05ec0510bee3abc01780bd01ce49fc62340e7805e014405e9281090e01442a4802f0bce1dc418588a9115a0eb4073872516a1039e5c681352a3e2fda05ec54911fa46940609145017a039c59181352a3e2f52073d7fd11f903061858b64817b23f48d296eb120a20d4ae98b6480c3018401780bd0f920aac09a8bf4817b1f3407340998ee2121c664406180c202f404c8b090f9a113205ec06110ae2d3a04ccb8710ae2d2a030c5f700a23abc0308691238623f48a2850f1a5a15ca030c00d19461a245c6831500a215242fb85e700c2311c1f3828b24a60bec9bc965f10ba1d5c63f8c9480c3121c29090c080a317dc2c0810500a22f6c5b5874b0d220c541f397d080a32dac02885810221014609a802f817a00bc0288bdb00c212dc56c406180a230040178bdb017a01840748bab062616040608c5f0d26120c507874b072a327c98b8905120623f44849001108a4694435833d295a03dc1048213096a12bc23380d30132316436b87eb082d026604a82930d4648fa028c0e90e9601442a4843100c202f404c855d07a60a4c00684310d26120c2a486330e96179c3b88895112221d446190012c7646944819381274219a43519639041202540ac82c1259e4054188873106521fb48c4862b01fa18d43b08bc681fb4b8c64e409980a203a405e800d005e03f45fb4051805e02f403080e9179e01442fe85f9001a30743a591c3120621149e28ba1096e2aea028c0bd01d21d2c0288875120604cc348812a80a315243a5855c805f02f403080e90e9601442fd802f11fa0264099c00d2386307204cc02f11fa224403080510bfa03a43a585f7139660b4099402f80c201442fe80e9041a17ec01780bd053a17dc8d2813f09060504507818b0266272c438923d120a056c0ae85510131062e0a08a0f01d2018405e8051027e45142fe820d0bf600bc18a829d0e9617dc2f38771031a062c3f685510aa6160c0998483062a272c1da8905051e026680087d3095e12d43f980d30131062e5078483234a160438b810513961634482815b02ba400425784b508ce034c0c594ec831b050450780e900c202f4028813f090646942fe820d0bf600bc18a829d0e9617dc2f387710b02153c08287ed1396159c2c689050836056c0ae90010fa612bc25a87f301a653b20a0c0e900c202f4028813f090646942fe820d0bf600bc18a829d0e9617dc2f387710a924484b1c87ed02b605740a0818d0ace106c162855d112a21d480089032742272c06994ed14fa5af20c6c14101d2018405e8051027e4694b1c815d02b60c543a585e70ee215243f69121090617f410685fb005e0a742fb82c50aba119c44a88752002240c9d089cb01a653b453e818b8fe621b43e9841b09c6185c2254141801a02f209fc00d0e96300c2a485fd0bf630748e196df12050146145805081ef03dc07a858c8267160408240518bee16040288549180204cc47e8140826701442a48c010d26120c5068a0f0aa6154407483150e9617dc2f387710b0245148f1810522b6470c1da890302ba211452b8341027e045440187d105c61f9a028c0e9062a1d2c2f38771026601443f64133817a17dc2c088bd11fa04cc9c0814193960412099d1590257003460e405181d20c548a2805102560eba028c75700c217dc2f387710b02120c34991e30c2a04cc0288105820a317a099c6930ee2179c24191e30d6203a48d2831500c218cc3a585f71396163469689051206056c0ae88c3108a4e043018341067a283c62a842d027e04543158803046e07e43e8412b8756484205ec0e9017a04ac58e8857179d04ae2fb80bd065a03a4050858116564b5a05ecc1b01d2160405e81119652030462f911d120a043641a95d2817b3dcc05e80e900c2014421885490d26120c3a5810d096a5b7c43d410d92d225b43a582c500f2084c1d5874b08ce034c04c87f30fde1fa440a83970222214c44c8849067e0c640af40fd8d261d2c43391c2817b03a4050c21500a1018605e80e9014203f40068061183903f64198b1c817b03a405080fd0e96120c29180bc81fb028407485810bee04140308c5e814303a43a580fd18021a4c0868c5f168a470c48288c30c02082460091c311fa4514482900118b22ca40508ad882530f4caed40a18d46547c5ed829307a6) (ReplayFast.packedGroup 6 0x1aac249925b05761f320f4c2bb009231120aac2bb0092311415d81551836147424081e882ab0aec0aa851d1835055615d80510b5a4b843e6857502aa4b6486386f9160905562ba92e1218e1be40aa92bc859f1d3c352830e8577014400685ad057615d43e18307059e4082168cc4f164e2f6421d828519b250aa150d0cf0f66424a053c59505b5014602880a700920a8400682670b5a0b44548891d123629fc546831d30962a5a18ec2850ee61adc29082fd076e1a3c46f88e9222e20c4b7d886b11ae0ebcb088481090a1224209831f063a5af427e42d18b5a0144053804905f25b64abd97850a722adc168933d218d0b46bf9844e8543014411787c3001a099c2d68a8915624b8442b8aee80a32bf402482a107ba2b14133800d014e16fc894890f222e0b4453f8a8d00a2235c54781590c390b46544942b15610a8602485d90b5a23b4a4f8267001a0124bb182a1158a2a2455c805115610a865648a8b15e60cb454e887f157508be16882ee814f099c1f38ab0809316b4133857b156201242bd800d045e29fc2ba8342809315ec006822f0092029c2ba82a106870f7483e42a18f862a5c17e83072041012611780490d3e12ec10540498af608bc150804911da2a72150c22f0af623b454b422f85420bbc11787c3014d08be24c82a105de1a7c3ba86cb099a09fc2d682670af608bc11f96bf0b662ac418a83af075a245c21f8afc821304241f842a18af60b12117c57b04ce08fc2bd82a115fa05642bd826715c208bc3ad87a3121e445c1d88ab086832cc45a78b130e422c9a150c8ed0415097e34c83e7051622fc7df890511fa24240f68835228a21ac15182a12cfa494c92f841100f20c7c12f81610732215440e433f85f2082a169c28505fa547c35c82d310b90cf62f4944c83fb0e540fe433b8ec629d2197c3f32b6e4464457430f99b6188cb66415d82ba0212186c5bb11390c0e0b38e0885e30044014424180962f3a0e3c0ed038e4b84a4f824105e108d63a792e108921f32054c0a917ca003459c8c7907ae08d48f58ae8846b08541d093b11f0e08d49aa9032815302a442b8c7885ff003418342ed860e2a1ca1942eb86ee07e4212863083cf1104acb81e685cb0c1c59b9432809336dc024804a84ef09dc65942e384ce02ea16fc3e908310b4e34785268213008c00e810901910b161688afb058a2bf416184ed15c10b161698ac50a421adc16f86d505a21f3c57d936f058a2a22169c2d30da21b5416887cf15f624f44a0882105d219cc55842df8daa0b443e7809d15f61a2c3b6820b0e8e506c47e91a505be14845628ae10da2172457488c10a9e1984a2e8aa327261edc55842df85a22bec105941b120a223c34596f085a72ae41688afb0daa1f3c04e85b305a62ae429186d505a21f3c04e85c90a72131a169cae9265e2b52168c2d115720b7c10582d30ea62ac2169c00d15120bf41688ab90a460f5c16942df801a2a2417e82d11572148c1ee82d38a821b542ba9077236e46d2168c00d0b5e2a2436a971285931b5418342c787ae5a1a162c3d90a810b0e3a28ad4857717340b492ba843b087403941b9837250ca159c3252bc608841ad826d19650ac670b902f081a3f62112c9fd04490a961ec8304851f0be41a4423f87de08fa146c2f9068612b2134d441242e1c0a117c5bd15c1088e19d8c76843f00bc64941fb8c3e294a0f4cc5d19264bbc63b418d864a087a0c3c1fb04d23574bd3822e82ff2f9c2db8bd282a7127c01441499d9a169a08cc7cd0a81044675d85db1d3902ce37286ef099900f609b803c81230c8c89882f90ef60f141e4901504c21a0c0f487b5095900262a08091064605240a994370292044404887c902321bfc00481531dc60c8c1e281dd1cb23c240598e6e82a7059c0a440b3875603e403f815f1036200405984dd04ce17420a4c11101221f2413385d48123046437f8009012240cc7f6840f1e8d024608880090292054c83e819104c202420a9c6f902221f240a4835105e21bfc8dd8009023241f43748323077205fc1e491f3053203ec0d381e12b1606340a98fed029a0bd4595417f82920024111414982221f24004811920fa1bfc19182f90ef632dc47693150fca06b40b3809082331bcc37c86e902220c8c17c87c90f3606741ae95a72ace0522088c17f051e04643d6817302210466ba3828e822305fc3b3811106461b2402b877b2bbe0f24338828d1c321fe423c8f4d2c8a0b940d6411182fe1d9c19181112b4e04649d2417f8ef60be419184ad051e061c2aa921304c205fc379859d00310a561178cb2851f0be470780570b62002483e428d864603b413b97d280130c8c00486b306b909de13b8d6684e309c49e3428981da512a13cc39b073a01ca01ec03d005a32c2135c3a120c109761f1973a84b71b5489f424b80fe378a120c6ff056108fe1f38ab284770b7473d90568473054469d4223832241f2109c7ad0a8100663bb801880bb01747a8420d83be18da103c7f701360a92100c3070af107fe1f0854083f318c4ae6862a83d3164406441e7a87e5c8438441d3a15e117485f40cb83a6032caa441d39ca603446f24041a34a48f201fc041007e3f220dec77326bd06e617d8b2e832b16bc11c418d8a5a562a088c3fd022100d61ec803481070a44041418b8daa10520aed3d90fc1056e12d8a62829b)) (q (ReplayFast.packedGroup 6 0x16d47e3879907c60f5c16892d71dae3e6a02dc6c9066a1a7c00685f70f8609a42f385b50b5e5cfc7e3857507c60b447cd821516260c5454480852e722c7c19d8b1080ab012c19a802f002d012e00b805500b6306c00b805500b60cd42d78c9312c22fd418a80bb2792326c2f4854f0ee24f7462e881f061a225c0258c4481770cd42a78771001a336c30593dd0aea1d5c3b482091b964d345e5405b866a153c00687c300b615d405d876519b6369460885af2e7e372c5f59681177a5ce457740bb8f86016c2ba854f0ee202ec2d792a12e7e4b847e3874117d632241f183151b961d7c8a440bb801a30543af8cb917f6021455c405b801a2cfc3a792a11635015619a8017001a128c02a8b3f169e231c1eb8b27059e2c4c3a68b43062a0cf202ac017257222b41d688a710ea22a4251877100aa1f0c364805b0176231c1eb810d062a50ac92f83e32e762ea439f8bc0821b1a6c22f8bee8177128c95c88a710ea22b41d6805b0d3622a422f8c8881530f5c7c6405b8f8615d4364869f066a003480482cf07c609a46278da528564eec5f5810f07ae5ecc75693e680ab005c95c84a3066a1dc4006805500b61da466d8c9280b7005c95c869b1152117c64d4055866a015445683ad114e01245e58c9b0626497c39f80bb17e9015600682cf1925011e0028017008e015402d80a908d2323a054c005002e016c95c88a9111e011c0068bbf094603040548b4b1b865bc2054c01725720434454405b800a011c02a8017183602a464940558e9e015460d87cd2541015600b82ef0a46088a023c005002e03040068055023e016c171800d164e313c17782fd001a47e42f3812d050a011c610412d8bce0bf48fc8bd10502011a08fc2ef00b6047c95c84830a4622a435c86d8823f012405d82ef032a4b84a4f800d164e0b4c5ec405b866a16d4006857505de0554234819521b243743d9909705fe408402d840905fa142c0428b1e8183030410540d7805e2dfa060c005002e0cfc1ee80c11c1e15d41778469032a41f2060c3dd01ae0cfc12b8005002e16d40068afd18362d3c95c869b25ae22a44568c93075a453c3e680c117ea0c8cab383032b82117cb668c9a8183453c3e6800d169e306c34d925f050a2f2c0608d47174e3cf206bc00504ae005c60092b9234a22c400b8c0118ba0cfc2da800d0bba148c28e80d707ba383c5698085183d035e549808516bd02a6abd802e802f005c06b82572af602a206bc0d7002e047c006804918f22ce460582ef0a46313495f92ef112a197444783b6823f01243e18c8681af005c0068049023e035cb0f81e716ea2d6462685751969047e00b826681af012400682e4802f0124643801701ae047c0968049189a1d342a38315066a1dcc0068b3904221b241678c7d0bd21cfcb40885b176a0974a154211801a2082096c049025a1f0c605875305dd04b60248c86823f1d3c02493152542321c00680490f862ce416982ee81af095c06b800d00922ce4643820b181615d43e183dd05de148c17e812d236e3fb206bc6a52f56082a00bc0170e9e00340248c0b16722f9464383d71c1e15d4177852305fa0c1c80b853900ab021411740178092047a002c00500aa035c00b411f8b5e25845f24017802e01243ad800d16722f94574975d276223ea00bc74f0416005c2d792a112c2153c3ad85bd0f3a2f643e6853f0e9a1f145e888910097171c69540178eb616f4006804b2572120c07088a91156469497288351aca22c432f86510d76005c1778c0f0e9a0b3c2ee840d258e2d0c25582a281af01543ad897504150156002957b00960f743ad85bd001a01242ba8017168e01145748b3901ae2f941f48f9d20d207b40f7907f065e07540ed81dd1e12015477140d7801a012459c879d0d4a5eac3e683dd2af61d3c19183032eba57045da811f05ad005e02480d6800b012400b957b0096091c00280d7817631345ec854f1789001617c879d07ba1f6c2ba957b00961d6c2de876f001a01242a392d7257e11b45e18005167228c444888750622082410890f5111a22d41b084df0ade05ec02185df0bba064423080d71e11091eabd804b009231e46278d7715de0f8c1f496cf17d5005e105875b0b7a1dbc0068049002e091c18a83e927f61e8c487911710b22cfc4d2854f1899091e00b804901762f6208ac0f530e6045200bc75b0b7a1e7402487750a8e1d34123804b0d5616bc1338c0f002e1f140f5851b11224c942158eb3099e4444b1b85d10aea0332133c3350153012405442478a8e0cd43ad85bd001a0124054874d25ae303c96392c32392005c3e28b3f081a12a4255865f240109067f6840d1e8d07a670b82b10816103c7f34155ae1e0bba028c3fd2641012602481550f3a1f342d69848809305543ce88ed009207a4610805102aa0fa402493ad041507a6028815507d216fc894890f222e0eac3ce800d041621641a0405184ce01440aa879d009209045ef8b4717a101460aa80492af62f7c5e89003122212c4006815500a216a45ef85bd00922f442ff849306ae1ca42a2872f0aae15545ef856b08861a7c0f4844517de1b1c6a981f9251a60c20f4c56b088611145f786c7048e1124178415585760144006826702aa55ec1ab87290e5e07a41878c7717164f7462e8bf5169e1dcc18a8857061a324c2248c9a861f01440b485ad02aa) (q (ReplayFast.packedGroup 6 0xb4e327890e82530e549e2841104120bcc09442d1a70e3132167cef521b215a485c4247848e1882163c0f530e65a2a130c73d0ab2560c1b0417f879e098207ec16901f90016002817e820b001408242bf800a28720c5c00503150aee0028a3c8563001451242af800a469a151c0051c910a5600283ba8503001485a4277800a43ca06fc00501bd09a6002979484cf0014bb6425d800a590a12bc0052bad091e0028b48846b00148584231800a27e2117c0050f9108ae00287ce8447001451c4221800a28da10fc005176d08560028bb0842300145e94201800a30aa0ffc005158d07f60028b6283f7001464841f5800a2d320f6c0051831079e0028c42838f001463a41b9800a2bea0ccc00517e506560028be0831300144df4185800a26ea0bcc005190905d60028aea82df00145f3416d800a318a0b5c0051749056e0028c9882ab00145e44153800a32920a5c00518e104fe0028bf682670014619412d800a0f82091c00516e1047e0028b78823700142d84115800a2ff2086c0051675042e0028b32820700145904101800a31ea07fc005187103960028c6a81c7001462d40e1800a308a06ec0050ea90346068922c81af262cbcf407d88ce01f205ec531198502a600280a8817700141ec808701531f242a0408787b2001430280a902da1d9cbb696930d921ddc11082f914661ce48c08351010e1a8c17c80bb036e06b42c8867c817708ac9d2877f03ea03747a191770c4a144c08585d30b2206d2054c0052d261b243028767044208ac11383d91466021c05d93a50efe07d406e91571e8602a48bb806b21e640fc3258cc305d502ee002877705f21814364969307b21d9c1108a33010e05e411386a3017a00d40c485551a7e10840ba81ad0b620e9405d4087800a1b243bb86a3010e0abc0568427024603042d880290202038a060c4270aae054a05dc00501be16c433687f4815f00142e6979481530ffcafb819b033a052c0cc87670eee0b0409f80a901fe17d41c68d5d25d600149d28f430f9e4372054c76707fe57dc0cc819b058204fc0579177033a052c0c2877701524e940fa954b26120374118955d0fea0c840148555084a0e348438d5d0ba618a416e8633057d02be19596968153052c115811a81070cac04140a1800a2be2027c20b0a8e1d342ba914b009d025ec2a8c44809f4e1c48188fd234a1db418a873f0e9a2f0404b875727662f2c36680a90142195434b86910d3223045cf8bbd1622013c5da40a9ab8e4e1a050c3e30f822a8c2e785cd17461c2c5da4097a70e240c48387df062a1db42a3874d13d623bc5da86530cb2372c2d58ca9173e2f2cc2a8aa300f62e8a031d3ab15a9016e00283eb06ca0a0457d869905ea22fc47e8909228a21ac93a84111562149419183cf19b9015600291d0809309dc1604047800a07fa022c00509a500be00287cb0401003635086cb0019005e1ed8c310b6a30a2006d265015e039a002c005001a2cc400b80051891005e022802f000a00342d7957b0416005c024804705de08bc34782fd010a051461440479f8e011c1f196eb0c7250aa024c0492dd622a441a888f00aa130c1774055aaf6082c2d787c325c25cfcae98bea809301243e1973f17bd01262d7800d05de0bf4163800d17a202145584047801a028200bc02f2af6082c0228005008e31dc309874d0a9216e400b82df244e0c6418b89131222243c3c3856323ae07ec04b4047808a00bcabd820b000a16bc023821f001a01243ab8c6f23be0154b9f83d70f9a016c7c7821518d1016ea469441249901560028bde809355ec2d78047043e55ec105874d0b5e04cc18a8bdf07ae5c02023c20b001a25840238049046a1da463b917d175d01263a68c9b17de0c540994047801a1c643ab823519362fbc2dc82d8808b0014022402f800a00bc022c04918c100be0178047000a011463b404b860e06e2017c02f0ece011c002800d15c20ffc04288bb18520bbc2db8ca724f21adc0818c68805f00145d7802f008e120c3b88005009500be023802f008a0014006805500b6018c4e88bdf1436287c177831d01432b840428c2880c7001463b405b800a31dc19182f90092459402d86a502b647a202dc2f9064645941e886cd001a01243ba805b202a57048f4966b02b627f408b863d2672591437e405b86460be48b2804902d647a202ac02f05f2003402483e322460f4419195632306522c9bd96cf2b8205ac0b7819100c60ecc13982952d9a0dbc3e6402f808e1524006802f0b725f744558915041602848be8bbd244e038417782cf178100be1058047014200140178c6909061dc400682cf175e012e637869b245100be1778047001a1b54291804b05fa00bc11780850a720c1c80c80e51fd500be17e86d5001a00bc06b8bbd072a07f45f683d7060e3f648c68fea8097011c002820b07422ebc17e85230daa00341ca804b060e03947ec404ba0a2071c7f0401b818e006a023c0051809005e2dc9262800b001400b80c1008e012c02a805b0b6a00340548b2725ae2c6a054c047000a030402a87c30aea1b2419a869f001a012c2fb8269042a02a400280170182011c025821500aa02ec3e1857500b61b2419a869f001a17dc13485b51f1a06a40cb81ab034608547818e0b1d463c7403c81ed09c20f3408a40bb8f86016c2ba86c9066a1a7c00685f704d2) (ReplayFast.packedGroup 6 0x5cc0bf40eb81d60afa05cc73501710bfe010842e85e7494ca8f87191045095e3578fa71f061362088c1111d6d07a612b81e903ca078c15f82691ade0bca0f4c25703c61b2487487c101f61cc439781e9028f051c39683a1043237e403941e98aea07a4851425782561b5436490a304ae43a49a7945903d307a437f93d484af078c12b80a105db1b24177425783c6095c176826715c22a8c5748ab10b6a0f9483540a1a1d20282112c22523610bce07d81ac85e30e1495142ed80965482133c6d121d1095602583fd04cd059e8aa88092d163c0206ac2552fd501860b38061045e291c0ae96ed2dde012c1fe82670b660b4c17681550d320352176c2ed2ee622fa176c6c90061059e030822f148e0574b7696ef00960ff413385b31622059c17680af02190bb62a782ed23ca2c7a176c20b1156241c9ae81f485a709749d88e7b0e220d7c588406185da0f8c171817500c205d4bb24061ac4e1b0c793825d2c4e1d14c1c93b105a6589c9d9806085db0b8cb6785750742417484e83ef2c4d0b8e02583fd1f5509feb13825d27623c9c9ab83f68483148c290811483ff391462640d583be055406a8bb483971b2c298866f186903b60768f3282fb3c4478c8ec51d2a37ec06984670079039e1f383ef027d030e37c822a816f5ca42ba8240812f025c6438153045e15041e983cf169e4f7434c88bf120a05f4b0580c304fe077cb38966d1b52311460d85eb01ce15d405b8e8882fb08bc2a083d3169e0f3c171409795fa08bc2a08c5d012e306c2d5817d03fe2f2a04bc541079e0f4c1058b4f02a62ee464993dd2566241c3ef82ab0d3a2bf40e5809703bd0bae34c84d7276e1c4c92c882e85c7054c9ee8bcb2c4e620a16fc11b21b10b769c38ad485b304e463642a184f20e3214bc8ad113d02be0578a8883ef51d4028409182e60a5c1e78090815f2ce4b9980af1622291c67d88fd228a49d458941bd8542434209ec1ad099206c207cc13d0fe6201c52e940d0e9a03e43f987ef102220540fb845302be05843b1854f062606f433196f885af0084947404d8d5e4c3c026802882131a8c3bb8109003104c6190877705f2372409883908587260c48784e52492446a14cc5b90b7a05b2135c3d30a81093688e820a848f1b5405141df838e091c1268c7703be3f945ef4247848e2cc41268c7703be2f7c0e3854d0d221a5c13542578b9242dcc3f424d83be2f7c0e38ae1049a3184b9980af180a2ebc624869706360f943a297d0849b09341158ae104ae30a42c0801703be2f7c0e383e7127e162438891d904161a5c598826b98d2085c602425783be2f7c0e3807b01d649d49b88c04849b150412383d916622b841268baf01ee5ce4177424d83be2f7c0e3831b07ca51ac624424783be2f7c0e393c304161e0c11dc8fd228a547a0efcae1047631840e3824703f6077a123c1c704763184b76815d166230a400b8710847708ec5238ae08477071c63b8ae103f64f0c11d85b32eaa4f3c602896f175d08ee11d88fd21ea44ac63b423d85160fd4361854a8477071c0fd820b278644749598b31026a30120fdc3cf0151077e9e1988118ee16e487a912a82cf071cb77835f047a5bb45984031814215d40e381e70b7600c40bc8a470b9a21340cc403181c6151c3b196eb0492229c2af803103d6056c22187652ab61bec31d8ffd03f60e842f382572dde06f40cc4139a3ae483c72240a18142059c3d581390ba608ec10681df265206e428f8ac525e62ae211dc1b9156206fe57082c31546452c2a38ad482cf04e43e0804b15c22b145ca8ab115462bd41f28445211e116422b8025004e01bc0388219025e0934776413995c216ec56240a1814204ae16282ee81431efc2cb8af515c22b142ba8445217e5664a1690cd2336147455c409d84f64ce203ecec300fa432a02dcea5233e11da028c05b1545012e04e80510ece2c4402580a1148e05740aa8bb50d3203562a7943b174502863b38aa2813b15d404e804b0ece1cc405093972f261eb40ba81388143028402dc05b1511028604e87670eca1cc41fe815d02ce5bbc3ec87bd078a0f2c1d0822b0f5219c414c980d01aa028409581bf2b160d7c0a7412b8742059c0f28da70346009422c8475052a08ea051c22b1041027605187ab0f6a16cc04e804b0ece1d943ab87310aea4e5c123826b02ce5bbc1e583a10a3e60343c1812b12060474258856f1e4e4172135c11b0ba6003417642478f6a15d43d58767148e5d1c1d0852520b9028e3d58767014607fe1e7835f04d5028e3d587b50ece1d94397873129160f1492182510256028c86e409d837202743d587b50ece091cb7783a103fd091e3b396ef04b907fe1f5904482eb0f3c2a0409d813a1eb41fe923300961cbc2dd85b503fe29ac0ba409d813a1b2402587670e624e5c1bc81b902ba059cb7782af07960e8412e86710532035482c80a1a6aa542ca37830525290276123822b013a0282123c3fd0fb208ac123423da786620a025c1c700a20b5c02593c30ece0fdc11e9883160508f602582d727861d9c1fb83133106012c16b93c30ece0fdc3b28757165a0fac11e837124f61e0a16bc767175d014639883d304264c82025c731079e012c0288ae080971cc41e787650096015c602869705ae22fc2a089050f5a0f140b996ef15b6117c56f42d7adde2a0a025c22b0095)))) (q (q (ReplayFast.packedGroup 6 0x470c4818909108a21ac094400d858a003401c820b03722a24126890310ea241441a86990a3e574c9db8aef04120c5c1a0860d15aa10ac99281de807300e4558805900c6012c19a8039037201445558aad027222cc02182dd1552240c47e874510ea46949dd94bf118212341634051879e046c02880a880c7015c1e780910151015e01c8ab08097012c01c85ab10524884028c12b00ad012e2d982f9007206e40258a890d3222fc4828903106a21d408d817315562f3455492bf0e8a2abc992842b2ce24edc255820918260e5a025c5b3023600e40dc817315562f3455482dd0e8a240c5378875155e5c5c9924039807208bc04040398072018c5744039814202040dc80390b660a5c1d687b300c601440258a8907b2181451995131da601540438ac50672494a043c31f07b216643028321010e0d842ba839901be41f201cc08100a2018c0258a890072028419081b907b2420c14b83ad07ce494c83583390f622b14211822d06aa046a050c1b907ce028201cc7670b6e2b14a9083e3007206e4050c93f041500e62db8ac50da216d461e81b906420a2c01c86bf084616141168a6d15b90206050805100c65e8c07c83e3010103e60258a890a820f6410540a180c603e409880a1153904c60dc83e9006e2a5441482c281f3150402583d9151102ee28081ae80c7018c050c3e7010324fc0dc406380a2012c544806304160c7c19083d901760d840548575022e1d9c302855507e20064053907c80c706e44628905111e4664345804b15125bc401d851b0a464cac4924051837e06e2025c04b03720eac11f80511fca2b62028c1b9050a1a6414e83ab22b60a040dc9387120621d43a286990a9a01049698ae280972b5402581b90d324e1c02883e70082043c90f40518372012c1d585450e3e181454f946a80970a741d5812d00962a4c0dc9387121221ac47e9145120621d43a283e72ce25fd4b3e9135012a1c7c0ac81eb26661582025c1b904764472020c28505ea0bac104890910d623f48a283af08220c446d5400d95ea1afc5448af50102082c0208ab1001a012c02881b905ea097a028c1b90e1a2bf417682850bd21a6445f890511fa466491c8d47228a2b1455c925f06962a8c05890e907c62982025c1b915120104558870d15fa0bb43bb82850bd21a643b685b304ee1eac0258ae9052e04e41d688bf1192497c4828aa3112648e46a3813108fe2b1455c823706060dbc0ef91750ebe5a74289404b8b6606e4386805115f900360dc8a8915ea0204105804115621c3457e804b0b66003457480518b92077c562875f088a018c48184b102f62b52006ca8915ea17a4040820b00822ac40dc82850d3222fc48292391a8e2b140068ab8809706e417682850f720d243b383e315460b9c232404183f606e402b82ed00962ae402881f70c6e4e7413b85b3041a151447e804115d1020657a828305da0a1c5588051009602842d985e903722a2488e88fd234a240c2588875120a20d43a3869904ee09fc562977103be099c574875f24aa2b5438f88c10f8e4c6c2b785610cca020407c8337040d09fe55885b3128224f444281b904fe2ba4184932903be23ac55c427f8d3250ec13f9238850f0c54133c1b91512447448181df2d8a2b52050c1b91512447447e91450e8e07dc558942b2d5a0f8c551826701410a0e0dc8a89223a23f48a290f50e8e1a6457e885923ee489c55883e30b660de44144051a726014213fc487050e0a0c2a9855108a90976793825d04fe14941778a4706be013c1fb435f86be2e42177c52504fe097428f82d304161e0c47e914506be547c5c842d387fa05743ec8c6505a509fe13f96271e4e14941df85cb045e0bba1dfc25d2c4e39ec9c388fd21ea400c0ef42efa4760fda051c6d5014504ae36a812a84af1b5412b402f8daa00ba06ac0d505dd072e0e582ee85c70b8c177406180c20bba02dc05b05dd042608482ee825304a4177403180620bba043c08705dd02ee05d82ee81af035c177400d801a0bba172c6d505c9002600482ee816702cc177401980320bba0c3c18705dd05260a482ee82331b5408c43bbaf3e0bba155c6d50555015e02b82ee817302e4177400180020bba0bfc17f05dd02f605e82ee87731ffc17742bb8daa0aea158c6d505610db61b682ee876b0f0417743b393ee0bba1d8c9d505dd0ea64cc82ee856f0adc17743a79c6e0bba1d2d34105dd0e8e7bc82ee87330ea4177418383060bba1cbca1505dd0e461d282ee871b4a34177438b87460bba1c4cd4f05dd091612282ee856b0ad41774387aa9a0bba1c2c6d510a10e0ec0e82ee8703466c177437f8ada0bba1bed83505dd0d561aa82ee845b08b41774377ae5e0bba1bad67b05dd0dc693882ee86df191c177436ba5ba0bba1b4d59105dd0d9e21982ee86c717b4177435d8daa38ca1acc6d50ff90d4692682ee86974a1c1774349a1460bba1a1d21305dd0d0631d82ee867f190c177433d8c820bba19dc63f05dd0cc637d82ee865f1be4177432d8de60bba195c6e905dd0c8e36582ee863f1a8c17743198d420bba18bc69d05dd0c4e37f82ee861f14dc177430d8a660bba183c53105dd0c0e29682ee86030c0417742ff8a6a0bba16cc70705dd0afe38282ee84d71c0c177422b8b720b62095c22b04d62082051c0a32dda04aa0bfc6af05fd02f619880bc82e7) (q (ReplayFast.packedGroup 6 0x148c17d86b91cf101ee0598ff70f09015e2c08057008e04b4a38818b2e6602cc05782c905960bf47f54057814651c4274400ba65657b423880ad092616ac3bc816906ae0bdc394872f1b42095c12d82170175001600285750072148ca3882fb219a50cc746835c800b003401c805703160904165807b0b9a001400585b30d1a0f9c06b407b87fe062c2ba807b04220f9c848407b972a15d403d819517de02743c7816e80f712045ca85750d1a0e140a585e92181015e02b8575007201ec0ca800d013b062c2e68385042101ee02b80b30aea00340c585cd02d20b2c1e380390d1a36e403d82010902430203dc77300720e140b580e105620c6c3b18547202e034c5e182c92cb203fa02bc00d013a05b402b80390a46087c0b7818b00f5035e8608dc51b3a1ecc6df405780ae0aba04ec09d0b6a16dc02b8200813b035c0ca82150072148c1f2800d0316027206bc469007100160c5800481a71d4c0fe400b8902120c0994005831206140b78005001501ee1f2809c807307b401c80d3183500e60068c010e8a00e4009878300f623f48d28c0b0a920c2c5fd815d15322f3203dc03918021d14009878311fa4694006807b17f65bac6054039801a028c0c580391802171460240d381a6243c90786190f3a08bc0ba80d703d9034e069976a81af147c3c181ec81a71d6c60240c98742097483040c7863212e426640c3a70e3082059c0b32e660032059c01300ae004c2918521022a028c01c409d82360b2c0de4081801a02040c580b3186202740ef40b38102030c0c580a30165030e34589dd0d16028c2c48bd8816727c45e889f305d1029e4ac81de813b1714626408182f200340c581e72e1e038a03ece9f1bda38d474d8e99053e036a009c0130b9a003202ec43101c9004e009800c805700b4a04816680270274048857505da0954ba280f900261f045ca88d303ca1cbc3a881710056591405f402b83d22e5417687c10e620d243bb802b04ba00f40a7402b80b203ec41d81ab0b8645847fe8331062601f40a7805d0222102c7918f651c0a3c0479080d30545004e1769745012215d4009802b0102028407d83c2810300ac0098091013a15d4040872f0f5a030c0768f4c8103078407c82ed0eee1ee49ea803d8102562c04581828057004c04880f9013a15d417687770056078401e80812b16169c045872f03061ee201ec0f903c235bc09d82ed2e8a09541e392c5186a053c3d6825d066a0be410d80a7021206a42e18111254609c40fc801b1bfe1d4413186f1081e3d7c702803d05463b02033c3bd119500ae2ba82ed2e8a024407c81d700561cbc39487770e66027400980fb107616040338f3b1c823c0474e825d00fe0cd4796406780ce01b4ad692b5029e097420782a5018d00ae00982ed2e8a095404e80910aea16042d085a7035206ac01580b305b61eb4076905d01833c2c7b640b3818a04b412e829d1e0e3aaca138e1a805702740098575012216840d4883b0356169c249868303ae03e4176974504aa160405987b905b604b412e829d029e00ac14a832f256a14ec6ef83bb08b611ac17894051f3e04bc3ea87e901e220543f98f0729da092c0b040b38122169c249801301f20bb4ba2809d0aea1eb461a81490a7601c4152825d20b9004e04880f905da5d143bb83a12c8a086417c821b01820d3c05990ef12e2004c08387ad22660522059c2ed2e8a0e841a7834d043202441e380f908a20cd4b22809d0aea16043bb81e1018646fc7488d6f0e5e007c03a808d011637bc3dc948901ae060c059934922161bc4088807d003637fc796826502fa059c3f4803d0bb61fcc6d140c181220bb4ba283a1043603e406080c881f3000404240c985da024404e97452c8a030c39787b903c215d43bb91bf011a022c0c193d4818761fc0b891be818303ec8778107028d027604880c901865afc2d195f3001a09a40e280f901820544b228219013a58cc29d83a4818307cc060825d206903062d185a101821cf40c6835b05660c146808e7081f303242ba8091018616842ab90e7001a07142c0819f03363c4c77a90d91d7238b4742880d026e20642dd91aa8187068c07c819d01921cf406180df2b4d030e0648575018504a6042800c81f3032404883c70aea1ddc2d3849f04260054061c0c301bf0ffc00640c9812215d417687c121d2234c398819d0346569c061c3a101430974819409182d20032043c8a712064e1c0ff4077835a364c03b4081811a13ecac5406381460b8a02ac0512dda0032024c2932c160032022c3d90091002602a800d061a0c8c1838303001209e41fc804706c64654022811b02d20002022c00d008a012a004c06300120e82031c055001a01142014055845e0154134800c80ab015419683130606018c006822f00aa02141d083d907421ddc042836d261e463c0404063874201540318009879e0022031c055045e0e84196877706560c0c6b6808709fe13ec20085052d320744042829101920f64031408780aa0cac183822f0f5a030c1368351121a0c0c00680819ada0e8404295e307b210e4031c11b20f901660f1800c80af062c006404b845e437201ccbcd138a2724174400d801a00e4105400d801a015c025805100ae0ca4b47800c80a30f4c054404b9546003402b80390372012c34b81351571012e1f5800d00ae00e40dc851f058a) (ReplayFast.packedGroup 6 0x1ddc02d81d7049e0c640098021003e007403a82d708b204bc725806f2c9a006c260802b20ba1eb41a38f891fbe0bd470d809f1f5d00ae001802b26e60cbc060402b849e392c19a883b0a2e192c81e802b081e3e047549025200e0194404968b1e0900ae6f98f5502ce01f474b401b80ea20ec01c83190222053c049801b057e00b4131840f01de38147af8067111203442948e02800f06b44fe80a5000d009e12e812d027a053a002c03b007215d400883fd01be000c1768777000a05940dd81d5032e4f540638391201a055c01383a0800f08948d892fd071e50b405c922e800b00ec01c85750022037c002800703464ce401f80a0800f00e41fe8575002200143bb800305da037c075803b00b6093c18c8e91035a04b419a800703ba4f1ca88806b1d9e017c01e9645016a044400d814f1f16098c2078019097a00aa003c3fd025a0cd4b8d8efb1e2e3af47188007022501ae17c831905b20e0c17f84c10722192c0ab834d0c210016075800305da1ddc0d08d6f2e36001202dc0c5060a016c0d084c91ade395a02dc0c5060a000c02d81c50346032a02dc0c51bfe377ca0580c6807f000c15c81c503464ce41b38375024100ee06f83fd007203ac2ba801100061ddc038806900da115c01d839304ba3ddc17c8251007e1ecc3d6873300b6017c0e281a31c263eea02fc3192e360414046808b0031016e0b1816500bd00fe19a825300da01a40018039063200fc035801d00ea059424a80a50032016c04584c103a63ad4040812f1d22166c03d408180060bb40d187bb0e62569a03dc7e922aa1fcc404809b1bfa5a2c6fb406b9eee0bb43bb829b00be0ecc19391328077000c176803b04ee41740348003221609ec1c1403b81d601c422b806d00d200441fe80030632037c17680130eee00ec1d0910b04e609ec17c826b057e0e1c3d683a9240e130401e8733004e5c6c0d18a41029a017663085b71851009e0b281970536009c1bd403b80e2115c0368003006e0704097814f1ef6031a01bd04903bd00460758011007607240e092f5006d015e3b2838c807703ac00892f5005e13140d781d5039a00de16781de805f00bc9624011802200be13b90dc802300dc01780eb07fa000c18c80df05da1ddc96290dd007a1eb4197803b00d60be49ba801100ae06bcb8d80cd12e23e2a02bc0eb07fa000c18c80df00261ddc0b181cd00ae017415e81412a3a0d4202bc31926ea0044187806d00ae017c15e8c8b06a101ae096907c80af0c3c009877700be09cc02b836126960dea02fc3191eee3e2c079801880bb000c187807303c2055c0b1816507424dd402b82611a82005202bc193051a0146b0e950880770a54001830f015a05fc7b381b7035e54241ec8163039a12441d0802902ae087201bc02f01d60ff4001831901be07240e081f103e606ec15c8037036a0adc26795090922125401d838b1ece0f6411c825d20ad00ee00182ed00261ddc09682f9040a0e7ca43913304d61eb400a8545059e3184614808f038d00de0018319015a02940cf80372b4e0c9c19280f30536006201bc25d01d100be001831901be0bb4035807104320bfc01784cf09a202b418282d9074a1ecc19e92c5033e46c4050402f80d603ac001831905fe5f5c05f80df043201c403782ed0eee4bd40c0843707020afc06e87b30f5a0c1439992c5015a06ec0da83d904ba09648248c28800b06ac05681a70009002ea198ec91e16397416a8fb6800b000c0d681b1027a02ac02d84be8007003401b8003000a054a001c051007600dc1f48003001608d4539890f23ae445c01781e72dd6015c32b868d0d1237d401c8101042e047a02bc03b00a20fa40018037001608d4539890f23ae244c0f396eb111e0aec1b9402f87d208d4539891710d6243c88b91d71226223c41a802f05fa1a3c0678057046100be08196eb0219002e0028037005e01441f4800b03d64c8c0ef400b8016123c05686af0006014401d803700f61354215808107b20fa414c805d14e6244448788750962445c93a82f300bd0206002811880f7000c02883e9007600dc28d8b3500f60564864816c80f700ec28d8b35001614ac29780ad053a1374001805107d20014a388037010201dc8818f4d06b205b403d80a28103146c59a800300a200dc1ec805d853205dc091400b800601441f4803b006e00e46bb92d102d9000e02883e907560014a38803b006e05a400585cb2f02610417b83c70e5200e42918db725a2042c6a584390006100c17d8083286638ac0f980ec80074254a07908b00060172005c247006e0204005803925a20802040c05107d21ad43b9800528e200dc29085bf2252244c44783b70b7e49f4040800b0215020629080390596371404c4051800a00dc0178051000a51c417d943306b23a3407b8037005e00ec09f80e7013a028c040816e814715242dc80d8813b02040b7848700f50206005803925a2065203dc665090616e401c9389015a244c8cc8fdb038615dc7184057828a0884111831d0219001601b80a3000a5ccc040403b81c600de02b80370a7a01ec08c947100ae00dc643868b07de0b945ce83d30a9a2f7201bc07b006e04ac5fa83ef045500de04e868b006e01ec3db868b0f0a24148cc89890075027603d811928e20f6401b82aa80f7020402bc68b00f6015c08c83d9048d015e02b800b0072))) (q (ReplayFast.packedGroup 6 0x2c0d480a88017001400385d1001a05a42c080170016047400985751d2208bc05481ab1e2e3af47188079002a3cb44078335149e0d941ca980e80170014006822f001600440e78e9303223bf2008c005001608bc46c80050026003411781db0022005c00d81af0286174485081b3035e000c07e823316020ad46cd401b800a08bc2ba801903523af200cc0050151005e002822f00264ffa008c005045e15d4008907d034a3afa008c005035602a2005c011002e0014117800d03b2002a00bc005045e236200ac07901ea1fc4402881729de29740af829d066a0eac0234011800a00341178011039e3bf40cb80a8802300140548015002215d400281ab009500462ba8005002608bc7b68005021e004c0d7822f1e2e001411780b10026166c718800501ea01fc11780110b0216aca00816100720a7440d909d1002103417086db28663f4ca2390cc802b0014006822f03b62362009c005000e068c0544011800a1742005c5751d11001e0028575009500060b485cb00010016006801101c60014a4d800305da077c06f973b0022004c00380490ece0c7c0bc819903ce5baca3082490abe22a4456851b03d6056c8cc83ad07ce0a2c362951f06e2082c19883d9016d001600881550032128c006801103be000c00981790b6a15d400a8017000a002c83f40178032006c00ac01700220f9400a80030aea0bb4018909c8037128c0068575000a1ecc00590808033005c00883e503be000c00981790b6a15d408d909721b21ecc86e4015801a077c0088003002605e42da85750029005e003801100aa066200ac5cf01d60b7a003c1df002e00440cc80110006004c0bc8015001a0044a4d81e70036005c0018015001a0044b7596f70abe22a401c9199063207d40ad8285000e08dc00c40078006526c003401b8022038a00cc3e705ea49a200bc01101c60054006960b0d0619c48f596ef00060044a4d801302f2079c10594612dee1d3428d80391f26470200ac011001a15d400a80850032006c19a801701c5006e1d0825d025a40ca00cc01100060bb41fe803100c5005e00a800d010a004400b8019115a0eb40fa820b24be5bbc0cc401980225bac0f340178022000c0098178802b0554008c00d002a004407580391b52077a00ac00d0006004c008801700aa526c00a8be4802f04a4008c00d00320044001801300aa5bbc0ef80170a3e1e0c04388fd120e21d48d287df3052313459c932530aa1774b38801b085600e428d809510c2582a00dc00300c1006600880030026015461889f3184227c458f87450a921a6445f89051206241c41a88750fbe00641dc800d0b665bbc997924f0bba082c9db855d008607bc231820f22a50066001801300aa2c7c45f890910d62e8c00696ef05a64cea008c01100322e8c610874515322f4200cc0110006004c6188c210a921d145e883650186240c47e81df002e21d4258914505e6158200ac53d15322ed2008c0030026077c0088be517b260a44558907270d00460018013002e077c0018013010e21d4258801106ca0054626853d0a8e4e1c2b088fd228a0bca00ac1df014e60fc6d486990032147a008c1df0006004c0088015014e60fc6d4869900331d0c3a28039042e2c9a00acc4d197e2ed2008c51f009e60fc626400b81be03ec0758003033606a40c7802f061e0bfc005805f21b9002e00181a9033600bc0d280df00261ddc13b87b501920a3c08b91dd00a100162ba803901be000c1768777002200140058019002a068c1ec82a904ba0e84063905d0f66053a00ac0ad00220054ba6801a802b02b40018319002a049200dc003003659ac198930a803703ac00182ed0eee02b400880df003609741d0801f029e007414a8342803f000c0e082b9006e0d9c22c401b815a578c00d803f0359006e056800302c605940dd80f300520a9c1b3804508ae1cf46a084c127a900660058039000a02b42ba801101d6000c18c80df05da1ddc00c801b05f20f6410b8035003e591410c933927c601dc1a2816303aa0134010835322ca1eb432583828043000c009842520fe290402e401f871e0d9c15c81ad039a07440ab83a300e5006e05680df00060bb43bb825d0742007c3d9801b03e20ae40d18391235a00cc1b4805306d5006e056814f018e0e44156801a803f02b406f800307620ed415681f10037055c6ed81ac8033001406f800b007202b400183191ffe15d400880eb230e0b0412e83a1034641743bb87b3029e00f47ef8e6505aa3eba005c039000a02b42ba801101d6000c18c80df0eee01a40368301003239f400d918705820b3412e83a10346065c05f827d067e03740058733003b1eb482e400bae36002a00dc07108ae000c180806d01be0bb43bb82750452089c139826b01ba09743d987ad0e6600da00cc003060201c407583fd01be1d9402b833b25ea11441a880252bca4a8c8c3969101ba0cca002c0390aea004407583fd00060c640028007002a09bc0388057048641cc833401581be4a8c0018319002660c4a8e82030032008c25e961d22ca03741a0860c800f1d941768a5103f2393c00c4005807215d400883fd00060c6406f82ed00261ddc01d80051bb6076c0e093e3004e001c7c580c7003230d4248938b0f5a0052003c0390aea004400182ed07fa03ac01d80df000a376c0e093e303b6009c00381ab066a) (q (ReplayFast.packedGroup 4 0x160058011000a0fbc11582d117ca08f447e400b80220014003800b00424e1c47e9145002a15041ec8013270e23f48d2890310ea005c00f8041033606a40c781a5001d005600b951f041500460068025002200141f786c304560b4447e90f523fa2ed2008c3f9004a0fbcbf6400f80060ddc01c81af021e0034bc08023306e003a002c00d03be00541f78003000a001c0088039091e0c0c19180150b7a1d6c3d18911096205e42a7856b08860354bf64011800a0054013929f02f100160038003001a00040148047001215d4002909c8013000c01484990b960e24c2085570e7a05a4bc080010646004401585c321de00241ce839b22160354639801c8057000c24c85cb07126104397873d000200ac0eb8271038a061c0e582a08057000c24c85cb07126104397873d0e5200041918779017a14641d3827925360a241228187024e01ca00cc00303561dac0d38019146602f41e1827300e500a600183fb00c1009e1f78014803306ac0444009800600240f181a30031001600280e6804b001404b4023800a321a007c005001d008600284a4803f00149f0401d800a0df200dc005045d005e0028bf4802b00140a94013800a2d3a005c00518b9001e002800b000d004600284028017077c00285bb0b7a3112003c007045e48ca003c005000e) (ReplayFast.packedGroup 2 0x36001c0068003000a12642e583890016003cc20873d02d200a40008581008e0cd40049123003215d478b85411c6206a40d180791d7a47ec7b64009800600140148001008e0024007801103461502008c003000a172c0b4909d039651bc02c400f800a024400297810019002e00185ab06fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36816 : (runProg 6 (evenMask 217) (s36816,get4 s36816 0) p36816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h44 h46 h48 h60 h64 h78 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36816 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,Z7657,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z4556 u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R (R Z5669 u60 60) u106 106) u124 124),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2582,(R Z6783 u30 30),Z2582,Z2582⟩⟩,⟨⟨(R u1 Z193 1),Z3682,(R (R (R Z7762 u30 30) u44 44) u64 64),(R u1 Z193 1)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z4910 u15 15),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u53 Z1874 53),(R (R Z5832 u60 60) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),(R Z7023 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3875,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1221,Z5076,Z1221,Z1221⟩,⟨Z2011,Z6238,Z2011,Z2011⟩,⟨Z2906,(R Z7302 u44 44),Z2906,Z2906⟩⟩,⟨⟨Z645,(R (R Z4301 u60 60) u124 124),Z645,Z645⟩,⟨Z1378,(R (R Z5409 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2295,Z6522,Z2295,Z2295⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7507 u44 44),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3483,(R (R Z7678 u44 44) u46 46),(R u65 Z30 65)⟩,⟨Z895,(R (R (R Z4612 u60 60) u107 107) u124 124),Z895,Z895⟩,⟨(R u65 Z1694 65),(R (R (R Z5714 u60 60) u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R Z6845 u30 30),Z2646,Z2646⟩⟩,⟨⟨(R Z254 u14 14),Z3721,(R (R Z7793 u46 46) u64 64),(R Z254 u14 14)⟩,⟨(R Z1098 u30 30),(R (R Z4956 u15 15) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1919,(R (R Z5870 u60 60) u124 124),Z1919,Z1919⟩,⟨(R u117 Z2782 117),(R Z7081 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4064 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1265 121),Z5146,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u48 Z2038 48),(R Z6330 u44 44),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2929 57),Z7412,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4362,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5453,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2344,Z6602,Z2344,Z2344⟩,⟨(R Z3233 u64 64),Z7572,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3543,(R Z7701 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z945,Z4676,Z945,Z945⟩,⟨(R Z1764 u106 106),Z5748,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2704,(R Z6941 u44 44),Z2704,Z2704⟩⟩,⟨⟨(R Z332 u87 87),Z3778,(R Z7827 u46 46),(R Z332 u87 87)⟩,⟨Z1123,(R Z5006 u15 15),Z1123,Z1123⟩,⟨Z1961,Z6006,Z1961,Z1961⟩,⟨(R u53 Z2820 53),Z7173,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4111 u15 15) u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1313 u30 30),Z5182,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2081 u112 112),Z6394,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2946,(R Z7443 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z737,Z4418,Z737,Z737⟩,⟨Z1487,(R (R Z5500 u60 60) u124 124),Z1487,Z1487⟩,⟨Z2412,Z6662,Z2412,Z2412⟩,⟨Z3263,Z7599,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3596,(R (R Z7729 u46 46) u64 64),(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R (R Z4712 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z5793 u60 60) u107 107) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),Z6985,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3828,(R (R Z7848 u44 44) u64 64),(R u68 Z367 68)⟩,⟨(R u23 Z1146 23),(R (R (R (R Z5026 u15 15) u60 60) u107 107) u124 124),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1981,Z6126,Z1981,Z1981⟩,⟨(R Z2884 u64 64),(R Z7248 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4178 u60 60) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1339,(R (R Z5370 u60 60) u124 124),Z1339,Z1339⟩,⟨(R (R Z2159 u44 44) u46 46),Z6458,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u57 Z3014 57),Z7471,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z753,Z4510,Z753,Z753⟩,⟨(R Z1548 u96 96),(R Z5557 u107 107),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6719,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3339,(R Z7639 u46 46),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R Z7663 u46 46),(R u1 Z15 1)⟩,⟨Z864,(R (R (R Z4578 u60 60) u106 106) u124 124),Z864,Z864⟩,⟨(R u32 Z1611 32),Z5683,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2607,Z6800,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z212 65),Z3690,(R (R Z7767 u30 30) u64 64),(R u65 Z212 65)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R (R (R Z4918 u15 15) u60 60) u124 124),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u53 Z1887 53),(R (R Z5854 u60 60) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2754 53),(R (R Z7030 u44 44) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3879,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1231 u87 87),Z5087,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2016,(R Z6254 u30 30),Z2016,Z2016⟩,⟨Z2910,(R (R Z7357 u30 30) u44 44),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z681 78),Z4309,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1389,(R (R Z5415 u60 60) u124 124),Z1389,Z1389⟩,⟨(R Z2318 u46 46),(R Z6538 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3196,(R Z7517 u44 44),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R Z7682 u46 46),(R u65 Z34 65)⟩,⟨Z903,Z4628,Z903,Z903⟩,⟨Z1706,(R (R (R Z5722 u60 60) u107 107) u124 124),Z1706,Z1706⟩,⟨Z2660,(R Z6869 u44 44),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z268 78),Z3738,(R (R Z7808 u44 44) u46 46),(R u78 Z268 78)⟩,⟨Z1104,(R (R Z4969 u15 15) u106 106),Z1104,Z1104⟩,⟨Z1936,Z5923,Z1936,Z1936⟩,⟨(R u117 Z2786 117),(R Z7113 u44 44),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z531,(R Z4080 u15 15),Z531,Z531⟩,⟨(R u121 Z1274 121),(R Z5156 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2053,(R Z6346 u64 64),Z2053,Z2053⟩,⟨(R u121 Z2933 121),Z7421,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4376,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5470 u60 60) u106 106) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2382,Z6618,Z2382,Z2382⟩,⟨Z3242,Z7579,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3570,(R Z7713 u44 44),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z964 u87 87),(R (R Z4684 u60 60) u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1788,(R (R (R (R Z5758 u60 60) u106 106) u107 107) u124 124),Z1788,Z1788⟩,⟨Z2715,Z6953,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z339 4),Z3786,(R Z7834 u44 44),(R u4 Z339 4)⟩,⟨Z1127,(R Z5011 u15 15),Z1127,Z1127⟩,⟨Z1965,(R Z6026 u64 64),Z1965,Z1965⟩,⟨(R u117 Z2834 117),(R Z7201 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4118 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1320,Z5188,Z1320,Z1320⟩,⟨(R u57 Z2089 57),(R Z6410 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2954 57),(R Z7450 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z741,Z4471,Z741,Z741⟩,⟨Z1498,(R (R Z5506 u60 60) u124 124),Z1498,Z1498⟩,⟨Z2441,(R Z6672 u64 64),Z2441,Z2441⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7617 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3617,(R (R Z7736 u30 30) u44 44),(R u68 Z169 68)⟩,⟨(R u68 Z999 68),Z4720,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z5804 u60 60) u107 107) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),Z6989,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3832,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u23 Z1151 23),(R (R (R Z5033 u15 15) u60 60) u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1986,(R Z6150 u44 44),Z1986,Z1986⟩,⟨Z2893,(R Z7260 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z629 78),Z4185,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1347,(R (R (R Z5379 u60 60) u106 106) u124 124),Z1347,Z1347⟩,⟨Z2207,Z6471,Z2207,Z2207⟩,⟨(R u121 Z3040 121),(R Z7478 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z757,Z4524,Z757,Z757⟩,⟨(R u32 Z1557 32),Z5565,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6726 u44 44),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,(R Z7644 u30 30),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,Z7670,(R u65 Z22 65)⟩,⟨Z877,(R Z4592 u107 107),Z877,Z877⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5695 u60 60) u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2611,Z6820,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z219 65),Z3707,(R Z7782 u44 44),(R u65 Z219 65)⟩,⟨(R u117 Z1056 117),(R Z4941 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),(R (R Z5860 u60 60) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),(R Z7048 u44 44),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z456,Z3883,Z456,Z456⟩,⟨Z1235,(R (R Z5099 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2025,Z6294,Z2025,Z2025⟩,⟨(R u57 Z2917 57),Z7385,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4328,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1393,(R (R Z5428 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2322,(R (R Z6550 u30 30) u44 44),Z2322,Z2322⟩,⟨Z3200,(R Z7528 u30 30),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3528,(R Z7691 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,(R (R Z4637 u60 60) u124 124),Z914,Z914⟩,⟨Z1729,(R (R Z5729 u60 60) u124 124),Z1729,Z1729⟩,⟨Z2665,(R (R Z6877 u44 44) u64 64),Z2665,Z2665⟩⟩,⟨⟨Z281,Z3758,(R (R Z7814 u46 46) u64 64),Z281⟩,⟨Z1113,(R (R (R Z4976 u15 15) u60 60) u124 124),Z1113,Z1113⟩,⟨Z1947,Z5966,Z1947,Z1947⟩,⟨Z2806,(R Z7141 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4088 u15 15) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u121 Z1280 121),(R (R (R Z5162 u60 60) u107 107) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2062,Z6358,Z2062,Z2062⟩,⟨(R u121 Z2938 121),(R Z7429 u44 44),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4406,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1470 u30 30),(R Z5479 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6634 u44 44),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3246,(R Z7584 u46 46),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3579,(R Z7719 u46 46),(R u4 Z156 4)⟩,⟨(R Z969 u87 87),(R (R Z4698 u60 60) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1813 u107 107),(R Z5778 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2721 53),(R Z6970 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3799,(R (R Z7839 u46 46) u64 64),(R u4 Z346 4)⟩,⟨(R u23 Z1132 23),(R (R Z5016 u15 15) u106 106),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z1971,(R Z6062 u30 30),Z1971,Z1971⟩,⟨(R u117 Z2846 117),Z7221,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4148,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1328,Z5192,Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z6425,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2979 121),(R Z7456 u44 44),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z745,Z4489,Z745,Z745⟩,⟨Z1533,(R (R Z5539 u60 60) u124 124),Z1533,Z1533⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z6682 u44 44),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3317,(R Z7625 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3645,(R Z7745 u30 30),(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R (R Z4724 u60 60) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),(R Z5809 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R (R Z6997 u30 30) u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3840,Z387,Z387⟩,⟨(R u23 Z1155 23),(R Z5045 u15 15),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1998,Z6174,Z1998,Z1998⟩,⟨Z2898,(R Z7273 u44 44),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z634 78),Z4256,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1363,(R Z5388 u107 107),Z1363,Z1363⟩,⟨(R Z2213 u44 44),Z6487,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7488 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4541 u60 60) u124 124),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u23 Z1564 23),(R (R Z5581 u60 60) u124 124),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6737,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R Z7649 u30 30),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R Z7674 u46 46),(R u65 Z26 65)⟩,⟨Z887,(R Z4608 u107 107),Z887,Z887⟩,⟨(R u1 Z1663 1),(R (R Z5705 u60 60) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6833,Z2623,Z2623⟩⟩,⟨⟨(R Z249 u14 14),Z3715,(R Z7788 u44 44),(R Z249 u14 14)⟩,⟨(R u117 Z1069 117),(R (R (R Z4949 u15 15) u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),(R (R Z5866 u60 60) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2762 53),Z7070,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4052 u15 15),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1245 57),Z5134,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2029,Z6314,Z2029,Z2029⟩,⟨(R u57 Z2922 57),Z7395,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4354,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1418 u60 60),Z5446,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2330,(R (R Z6566 u30 30) u64 64),Z2330,Z2330⟩,⟨Z3208,(R Z7556 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3536,(R Z7695 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u23 Z928 23),Z4643,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R Z1760 u106 106),Z5741,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2691 u60 60),Z6933,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z322,Z3762,(R (R Z7823 u44 44) u46 46),Z322⟩,⟨Z1117,(R (R (R Z4999 u15 15) u60 60) u124 124),Z1117,Z1117⟩,⟨Z1952,(R Z5990 u30 30),Z1952,Z1952⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z7163 u44 44) u46 46),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4106 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,(R (R Z5169 u60 60) u124 124),Z1302,Z1302⟩,⟨(R Z2077 u112 112),Z6378,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2942 121),(R Z7434 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z733,(R (R Z4412 u60 60) u124 124),Z733,Z733⟩,⟨Z1475,Z5494,Z1475,Z1475⟩,⟨(R u48 Z2404 48),(R Z6653 u44 44),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3258,(R Z7588 u30 30),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3591,(R Z7724 u44 44),(R u68 Z161 68)⟩,⟨(R u4 Z978 4),Z4704,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1817 u107 107),(R Z5785 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2726 53),(R Z6977 u44 44),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3808,(R (R Z7843 u44 44) u46 46),(R u4 Z353 4)⟩,⟨(R u23 Z1137 23),(R (R Z5020 u15 15) u106 106),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1975,Z6078,Z1975,Z1975⟩,⟨(R Z2880 u64 64),Z7242,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z599,Z4166,Z599,Z599⟩,⟨Z1335,Z5355,Z1335,Z1335⟩,⟨(R (R Z2131 u106 106) u107 107),Z6442,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z3010 57),Z7466,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z749,(R (R Z4501 u60 60) u124 124),Z749,Z749⟩,⟨(R u78 Z1543 78),(R (R (R Z5548 u60 60) u106 106) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6706 u64 64),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3331,(R Z7633 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3672,(R (R Z7755 u30 30) u46 46),(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),(R (R Z4728 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R (R Z5825 u60 60) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R Z7008 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z5052 u15 15),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2005,Z6202,Z2005,Z2005⟩,⟨Z2902,(R Z7285 u44 44),Z2902,Z2902⟩⟩,⟨⟨Z639,Z4284,Z639,Z639⟩,⟨Z1373,Z5395,Z1373,Z1373⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),Z6502,(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7501,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z833,Z4547,Z833,Z833⟩,⟨Z1591,Z5655,Z1591,Z1591⟩,⟨Z2572,Z6758,Z2572,Z2572⟩,⟨Z3380,Z7653,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z7658,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4560 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5671 u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2585,Z6787,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z202 65),Z3683,(R (R Z7763 u30 30) u46 46),(R u65 Z202 65)⟩,⟨(R u53 Z1030 53),(R (R Z4912 u15 15) u107 107),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1879 53),Z5833,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),(R Z7026 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R Z5079 u107 107),Z1224,Z1224⟩,⟨Z2012,Z6242,Z2012,Z2012⟩,⟨Z2907,(R Z7315 u44 44),Z2907,Z2907⟩⟩,⟨⟨Z651,(R (R Z4302 u60 60) u124 124),Z651,Z651⟩,⟨Z1379,Z5411,Z1379,Z1379⟩,⟨Z2308,Z6526,Z2308,Z2308⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7510,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R Z7679 u44 44),(R u65 Z31 65)⟩,⟨Z897,(R Z4616 u107 107),Z897,Z897⟩,⟨(R u65 Z1698 65),(R Z5715 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R (R Z6847 u30 30) u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z262 78),Z3733,(R Z7795 u64 64),(R u78 Z262 78)⟩,⟨(R Z1100 u30 30),(R (R (R Z4963 u15 15) u60 60) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1924,Z5871,Z1924,Z1924⟩,⟨(R u117 Z2783 117),(R Z7090 u44 44),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4068 u15 15),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u121 Z1268 121),Z5147,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2044 48),(R Z6334 u46 46),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2930 121),Z7416,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4364,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5461 u60 60) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2345,Z6606,Z2345,Z2345⟩,⟨(R Z3234 u64 64),(R Z7574 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,Z7702,(R u68 (R u65 Z115 65) 68)⟩,⟨Z947,Z4678,Z947,Z947⟩,⟨Z1765,(R (R Z5750 u60 60) u124 124),Z1765,Z1765⟩,⟨Z2705,(R Z6942 u46 46),Z2705,Z2705⟩⟩,⟨⟨(R Z333 u87 87),Z3780,(R Z7831 u64 64),(R Z333 u87 87)⟩,⟨Z1124,(R Z5008 u15 15),Z1124,Z1124⟩,⟨Z1962,(R Z6010 u44 44),Z1962,Z1962⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7182,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4112 u15 15) u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1315,(R (R Z5184 u60 60) u124 124),Z1315,Z1315⟩,⟨(R Z2082 u112 112),(R Z6398 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2951 57),(R Z7444 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z738,Z4420,Z738,Z738⟩,⟨Z1495,(R (R Z5503 u60 60) u124 124),Z1495,Z1495⟩,⟨Z2413,Z6666,Z2413,Z2413⟩,⟨Z3292,(R Z7601 u46 46),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3613,(R Z7731 u64 64),(R u68 Z166 68)⟩,⟨(R u4 Z987 4),Z4714,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),(R Z5794 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z6986,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3829,(R (R Z7850 u46 46) u64 64),(R u68 Z371 68)⟩,⟨(R u23 Z1147 23),(R (R Z5028 u15 15) u107 107),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z1982,(R Z6130 u30 30),Z1982,Z1982⟩,⟨(R Z2885 u64 64),(R (R Z7252 u30 30) u44 44),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4180 u60 60) u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1340,Z5371,Z1340,Z1340⟩,⟨(R Z2161 u46 46),Z6462,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3015 57),Z7472,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z754,Z4512,Z754,Z754⟩,⟨Z1553,Z5560,Z1553,Z1553⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z6720,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3341,Z7641,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z7665,(R u1 Z18 1)⟩,⟨Z871,(R (R (R Z4580 u60 60) u106 106) u124 124),Z871,Z871⟩,⟨(R u32 Z1612 32),(R (R Z5684 u60 60) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2608,(R Z6801 u44 44),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z213 65),Z3691,(R Z7775 u64 64),(R u65 Z213 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4920 u15 15),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u53 Z1888 53),Z5856,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2755 53),(R Z7031 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5093 u107 107),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2021,Z6258,Z2021,Z2021⟩,⟨Z2911,(R (R Z7361 u30 30) u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z682 78),Z4310,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1390,(R (R Z5416 u60 60) u124 124),Z1390,Z1390⟩,⟨(R Z2319 u46 46),(R Z6542 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3197,Z7520,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3500,(R (R Z7684 u46 46) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z908,Z4632,Z908,Z908⟩,⟨Z1712,(R Z5723 u107 107),Z1712,Z1712⟩,⟨Z2661,(R Z6873 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z269 78),Z3739,(R Z7809 u44 44),(R u78 Z269 78)⟩,⟨Z1105,(R (R Z4970 u15 15) u107 107),Z1105,Z1105⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R u117 Z2787 117),(R Z7123 u44 44),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z540,(R (R Z4081 u15 15) u106 106),Z540,Z540⟩,⟨(R u121 Z1276 121),(R Z5157 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2057,(R Z6348 u64 64),Z2057,Z2057⟩,⟨(R u121 Z2934 121),(R Z7422 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4380,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1447,(R Z5472 u106 106),Z1447,Z1447⟩,⟨(R u78 Z2383 78),Z6622,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3243,Z7580,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3574,Z7715,(R u4 Z145 4)⟩,⟨(R Z966 u87 87),Z4686,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1790,(R (R Z5760 u106 106) u107 107),Z1790,Z1790⟩,⟨(R Z2716 u124 124),Z6964,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3787,(R Z7835 u44 44),(R u4 Z340 4)⟩,⟨Z1128,(R (R (R Z5012 u15 15) u106 106) u107 107),Z1128,Z1128⟩,⟨Z1966,Z6042,Z1966,Z1966⟩,⟨(R u117 Z2835 117),Z7209,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4120 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1322,Z5189,Z1322,Z1322⟩,⟨(R u57 Z2091 57),Z6414,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2955 57),(R Z7451 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z742,(R Z4475 u106 106),Z742,Z742⟩,⟨Z1499,(R (R Z5507 u60 60) u124 124),Z1499,Z1499⟩,⟨Z2442,(R (R Z6673 u44 44) u46 46),Z2442,Z2442⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7618 u44 44),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3619,(R Z7738 u30 30),(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),(R (R Z4721 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),(R Z5805 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R Z6991 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3833,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u23 Z1152 23),(R Z5034 u15 15),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1988,Z6162,Z1988,Z1988⟩,⟨Z2894,(R Z7261 u46 46),Z2894,Z2894⟩⟩,⟨⟨(R u78 Z631 78),Z4186,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1349,(R Z5381 u106 106),Z1349,Z1349⟩,⟨(R Z2210 u44 44),(R Z6474 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3050 u107 107) u124 124),(R (R Z7479 u44 44) u46 46),(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨Z758,Z4530,Z758,Z758⟩,⟨(R u32 (R u23 Z1558 23) 32),(R (R Z5574 u60 60) u124 124),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6730 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3355,(R Z7646 u30 30),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,Z7671,(R u65 Z23 65)⟩,⟨Z879,(R Z4600 u107 107),Z879,Z879⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5697,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2613,Z6823,Z2613,Z2613⟩⟩,⟨⟨Z225,Z3710,(R Z7783 u46 46),Z225⟩,⟨(R u117 Z1058 117),(R (R Z4942 u15 15) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),(R (R Z5861 u60 60) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),(R Z7052 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3884,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5112 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2026,Z6298,Z2026,Z2026⟩,⟨(R u57 Z2918 57),(R (R Z7388 u44 44) u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4332 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1394,Z5429,Z1394,Z1394⟩,⟨Z2325,(R (R Z6554 u30 30) u46 46),Z2325,Z2325⟩,⟨Z3205,(R (R Z7530 u30 30) u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3530,(R (R Z7692 u30 30) u44 44),(R u68 (R u65 Z62 65) 68)⟩,⟨Z915,(R (R Z4638 u60 60) u124 124),Z915,Z915⟩,⟨Z1739,Z5730,Z1739,Z1739⟩,⟨Z2666,(R (R Z6880 u46 46) u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z303 u15 15),Z3759,(R Z7818 u44 44),(R Z303 u15 15)⟩,⟨Z1114,(R Z4978 u15 15),Z1114,Z1114⟩,⟨(R Z1948 u46 46),Z5970,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2807 53),(R Z7144 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4092 u15 15),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1282,(R Z5163 u107 107),Z1282,Z1282⟩,⟨Z2066,(R Z6362 u30 30),Z2066,Z2066⟩,⟨(R u121 Z2939 121),(R Z7430 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4409 u60 60) u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1471 u30 30),Z5484,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,Z6642,Z2401,Z2401⟩,⟨Z3247,Z7585,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3585,Z7720,(R u4 Z157 4)⟩,⟨Z970,(R (R Z4699 u60 60) u124 124),Z970,Z970⟩,⟨Z1814,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1814,Z1814⟩,⟨(R u53 Z2722 53),(R Z6972 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3801,Z7840,(R u4 Z347 4)⟩,⟨(R u23 Z1134 23),(R (R Z5017 u15 15) u106 106),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1972,Z6066,Z1972,Z1972⟩,⟨(R Z2857 u87 87),(R Z7226 u64 64),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4152 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1329,(R (R Z5324 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u57 Z2102 57),Z6426,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2981 121),(R Z7457 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z746,Z4496,Z746,Z746⟩,⟨(R u78 Z1534 78),Z5540,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z6686 u44 44) u64 64),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3321,(R (R Z7626 u44 44) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3647,(R (R Z7747 u30 30) u64 64),(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R (R Z4725 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z5811 u60 60) u107 107) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R (R Z7000 u30 30) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3841,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5046 u15 15),Z1182,Z1182⟩,⟨Z2000,Z6178,Z2000,Z2000⟩,⟨Z2899,(R Z7278 u44 44),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z635 78),Z4260,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1368,(R Z5389 u107 107),Z1368,Z1368⟩,⟨Z2215,(R Z6490 u64 64),Z2215,Z2215⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7490,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4543 u60 60) u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1566,(R (R Z5584 u60 60) u124 124),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6740,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R Z7650 u30 30),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,Z7675,(R u65 Z27 65)⟩,⟨Z888,(R (R (R Z4609 u60 60) u107 107) u124 124),Z888,Z888⟩,⟨Z1680,(R (R Z5706 u60 60) u124 124),Z1680,Z1680⟩,⟨Z2634,(R Z6834 u44 44),Z2634,Z2634⟩⟩,⟨⟨(R Z250 u14 14),Z3716,(R Z7789 u44 44),(R Z250 u14 14)⟩,⟨(R Z1070 u87 87),(R Z4950 u15 15),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1913 117),(R (R Z5867 u60 60) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),Z7075,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4057 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1248 57),(R (R Z5135 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z6318,Z2030,Z2030⟩,⟨(R u57 Z2926 57),Z7405,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4356,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1422,Z5448,Z1422,Z1422⟩,⟨Z2334,Z6570,Z2334,Z2334⟩,⟨Z3209,(R (R Z7557 u44 44) u46 46),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3538,(R (R Z7696 u30 30) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z932,Z4644,Z932,Z932⟩,⟨Z1761,Z5742,Z1761,Z1761⟩,⟨Z2693,Z6934,Z2693,Z2693⟩⟩,⟨⟨(R Z328 u87 87),Z3763,(R Z7824 u44 44),(R Z328 u87 87)⟩,⟨Z1118,(R Z5001 u15 15),Z1118,Z1118⟩,⟨Z1954,Z5994,Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z7164 u44 44),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4108 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1308,Z5170,Z1308,Z1308⟩,⟨(R Z2078 u112 112),Z6379,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2943 121),(R Z7439 u44 44),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z734,Z4413,Z734,Z734⟩,⟨Z1476,Z5495,Z1476,Z1476⟩,⟨(R u48 Z2406 48),(R Z6654 u44 44),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3259,(R (R Z7592 u30 30) u44 44),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3593,(R Z7725 u44 44),(R u68 Z162 68)⟩,⟨(R u4 Z980 4),Z4706,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R (R (R Z5786 u60 60) u106 106) u124 124),Z1818,Z1818⟩,⟨(R u53 Z2727 53),(R Z6978 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3823,(R (R Z7844 u44 44) u46 46),(R u68 Z361 68)⟩,⟨(R u23 Z1139 23),(R (R Z5021 u15 15) u107 107),(R u23 Z1139 23),(R u23 Z1139 23)⟩,⟨Z1976,(R Z6082 u44 44),Z1976,Z1976⟩,⟨(R Z2881 u64 64),(R Z7243 u44 44),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z618,Z4172,Z618,Z618⟩,⟨Z1336,(R (R Z5360 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2145,(R Z6446 u64 64),Z2145,Z2145⟩,⟨(R u57 Z3011 57),(R Z7467 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z750,(R (R Z4504 u60 60) u124 124),Z750,Z750⟩,⟨Z1544,(R Z5550 u106 106),Z1544,Z1544⟩,⟨(R u48 Z2463 48),(R Z6708 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3333,Z7634,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3674,(R (R Z7758 u30 30) u64 64),(R u1 Z181 1)⟩,⟨(R u68 Z1016 68),Z4730,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z5826,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),(R Z7018 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R (R Z5054 u15 15) u60 60) u124 124),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2007,Z6206,Z2007,Z2007⟩,⟨Z2903,(R (R Z7286 u44 44) u64 64),Z2903,Z2903⟩⟩,⟨⟨Z640,Z4292,Z640,Z640⟩,⟨Z1374,Z5396,Z1374,Z1374⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6509,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7502 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4548,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,(R (R Z5660 u60 60) u124 124),Z1592,Z1592⟩,⟨Z2573,Z6776,Z2573,Z2573⟩,⟨Z3382,Z7654,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z7659 u64 64),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z4572 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R (R Z5677 u60 60) u107 107) u124 124),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2601,(R Z6788 u44 44),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z207 65),Z3684,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u65 Z207 65)⟩,⟨(R u53 Z1032 53),(R Z4913 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1883 53),(R (R Z5835 u60 60) u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2752 117),(R (R Z7027 u44 44) u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3877,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5080,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2013,Z6246,Z2013,Z2013⟩,⟨Z2908,(R Z7338 u44 44),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4303 u60 60) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1384,(R (R Z5412 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2310,(R Z6530 u64 64),Z2310,Z2310⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7511 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7680 u44 44),(R u65 Z32 65)⟩,⟨Z899,(R Z4618 u107 107),Z899,Z899⟩,⟨(R u65 Z1700 65),(R Z5716 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6850,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z263 78),Z3735,(R Z7803 u44 44),(R u78 Z263 78)⟩,⟨(R Z1101 u30 30),(R Z4964 u15 15),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1928,(R (R Z5872 u60 60) u124 124),Z1928,Z1928⟩,⟨(R u117 Z2784 117),Z7109,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z522,(R Z4073 u15 15),Z522,Z522⟩,⟨(R u121 Z1270 121),(R (R Z5148 u106 106) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2047 48),Z6338,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2931 121),(R Z7418 u44 44),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4366,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1444 u124 124),Z5462,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2346,(R Z6610 u44 44),Z2346,Z2346⟩,⟨(R Z3235 u64 64),Z7576,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3566,(R Z7704 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z952,Z4680,Z952,Z952⟩,⟨Z1782,(R (R Z5751 u60 60) u124 124),Z1782,Z1782⟩,⟨(R Z2713 u124 124),Z6943,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z334,Z3782,(R Z7832 u64 64),Z334⟩,⟨Z1125,(R (R (R Z5009 u15 15) u60 60) u124 124),Z1125,Z1125⟩,⟨Z1963,(R Z6014 u46 46),Z1963,Z1963⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7185,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4114 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1316,Z5186,Z1316,Z1316⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨(R u57 Z2952 57),(R Z7447 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,Z4469,Z739,Z739⟩,⟨Z1496,Z5504,Z1496,Z1496⟩,⟨Z2415,(R Z6669 u64 64),Z2415,Z2415⟩,⟨(R (R Z3311 u112 112) u124 124),Z7602,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3614,(R Z7732 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z989 4),Z4716,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5795 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),(R Z6987 u44 44),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3830,(R Z7852 u64 64),(R u68 Z372 68)⟩,⟨(R u23 Z1149 23),(R Z5030 u15 15),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1983,Z6138,Z1983,Z1983⟩,⟨Z2890,(R (R Z7256 u30 30) u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z627 78),Z4182,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1341,Z5372,Z1341,Z1341⟩,⟨(R (R Z2162 u44 44) u46 46),Z6469,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u121 Z3036 121),(R Z7474 u44 44),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z755,(R Z4516 u106 106),Z755,Z755⟩,⟨(R u32 Z1554 32),(R (R Z5563 u60 60) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2507,(R Z6721 u30 30),Z2507,Z2507⟩,⟨Z3351,(R Z7642 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R Z7666 u64 64),(R u65 Z20 65)⟩,⟨Z873,(R Z4585 u106 106),Z873,Z873⟩,⟨(R u32 Z1614 32),Z5686,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2609,Z6812,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z214 65),Z3692,(R Z7778 u46 46),(R u65 Z214 65)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z4938 u15 15),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u53 Z1891 53),(R (R Z5857 u60 60) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2756 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨(R (R Z1233 u87 87) u96 96),Z5094,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2022,Z6262,Z2022,Z2022⟩,⟨(R u57 Z2914 57),(R Z7376 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4316,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1391,Z5417,Z1391,Z1391⟩,⟨(R Z2320 u46 46),(R Z6546 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3198,(R (R Z7526 u30 30) u44 44),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3501,(R Z7686 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z911,Z4634,Z911,Z911⟩,⟨Z1718,(R Z5724 u107 107),Z1718,Z1718⟩,⟨Z2662,(R (R Z6874 u44 44) u46 46),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z274 78),Z3741,(R Z7810 u44 44),(R u78 Z274 78)⟩,⟨Z1107,(R Z4971 u15 15),Z1107,Z1107⟩,⟨Z1943,Z5958,Z1943,Z1943⟩,⟨(R u117 Z2788 117),(R (R Z7132 u30 30) u44 44),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4083 u15 15) u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1277 121),(R Z5160 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2059,Z6350,Z2059,Z2059⟩,⟨(R u121 Z2936 121),(R Z7424 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4388 u107 107),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1459,(R Z5477 u107 107),Z1459,Z1459⟩,⟨(R u78 Z2384 78),(R Z6626 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3244,Z7582,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3575,(R Z7717 u64 64),(R u4 Z152 4)⟩,⟨Z967,Z4690,Z967,Z967⟩,⟨Z1797,(R (R (R Z5765 u60 60) u106 106) u124 124),Z1797,Z1797⟩,⟨(R Z2717 u124 124),Z6965,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3789,(R (R Z7836 u44 44) u64 64),(R u4 Z341 4)⟩,⟨(R u23 Z1130 23),(R (R Z5013 u15 15) u106 106),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1968,Z6050,Z1968,Z1968⟩,⟨(R u117 Z2843 117),(R Z7217 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4128,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1325,(R (R Z5190 u60 60) u124 124),Z1325,Z1325⟩,⟨(R u57 Z2093 57),Z6418,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2956 57),(R (R Z7452 u30 30) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z743,(R Z4476 u106 106),Z743,Z743⟩,⟨Z1531,(R (R Z5529 u60 60) u124 124),Z1531,Z1531⟩,⟨Z2443,(R (R Z6674 u44 44) u46 46),Z2443,Z2443⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7622 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3620,(R (R Z7740 u30 30) u64 64),(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R (R Z4722 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R Z5806 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),(R Z6992 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u23 Z1153 23),(R Z5035 u15 15),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1990,(R Z6166 u64 64),Z1990,Z1990⟩,⟨Z2895,Z7262,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z632 78),Z4187,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1358,(R Z5382 u107 107),Z1358,Z1358⟩,⟨(R Z2211 u44 44),(R Z6478 u46 46),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7482 u44 44) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4538,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u32 Z1560 32),Z5576,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6733,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,(R (R Z7647 u30 30) u44 44),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R Z7672 u64 64),(R u65 Z24 65)⟩,⟨Z882,(R Z4602 u107 107),Z882,Z882⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5699 u60 60) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2618,(R Z6824 u44 44),Z2618,Z2618⟩⟩,⟨⟨Z228,Z3712,(R Z7786 u64 64),Z228⟩,⟨(R u117 Z1059 117),(R Z4944 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),Z5862,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),Z7065,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3885,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5128 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2027,Z6302,Z2027,Z2027⟩,⟨(R u57 Z2920 57),(R Z7389 u44 44),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4336 u107 107),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1395 32),Z5430,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2326,(R Z6558 u30 30),Z2326,Z2326⟩,⟨Z3206,Z7533,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3531,(R (R Z7693 u30 30) u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z916,(R (R Z4640 u60 60) u124 124),Z916,Z916⟩,⟨Z1744,Z5731,Z1744,Z1744⟩,⟨Z2667,Z6886,Z2667,Z2667⟩⟩,⟨⟨Z309,Z3760,(R Z7819 u46 46),Z309⟩,⟨Z1115,(R Z4991 u15 15),Z1115,Z1115⟩,⟨(R Z1949 u46 46),Z5974,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7151 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,(R Z4100 u15 15),Z546,Z546⟩,⟨Z1288,(R Z5164 u107 107),Z1288,Z1288⟩,⟨Z2068,Z6370,Z2068,Z2068⟩,⟨(R u121 Z2940 121),Z7431,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4410 u60 60) u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1472 u30 30),(R (R Z5485 u60 60) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2402 48),Z6646,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3256,Z7586,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3586,(R Z7722 u64 64),(R u4 Z158 4)⟩,⟨(R u4 Z973 4),(R (R Z4700 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1815 u107 107),(R Z5782 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2724 53),Z6973,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3803,(R Z7841 u64 64),(R u4 Z351 4)⟩,⟨(R u23 Z1135 23),(R (R (R (R Z5018 u15 15) u60 60) u106 106) u124 124),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1973,Z6070,Z1973,Z1973⟩,⟨Z2859,Z7232,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z592 68),(R Z4156 u107 107),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1330,(R (R Z5337 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u121 Z2126 121),(R Z6430 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7461,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z747,Z4498,Z747,Z747⟩,⟨Z1535,Z5541,Z1535,Z1535⟩,⟨(R (R Z2450 u107 107) u112 112),(R (R Z6688 u44 44) u64 64),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3323,(R Z7627 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z175,Z3651,(R (R Z7749 u30 30) u44 44),Z175⟩,⟨(R u68 Z1012 68),(R (R Z4726 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5814 u60 60) u107 107) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),Z7003,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R (R Z5048 u15 15) u60 60) u124 124),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2001,Z6182,Z2001,Z2001⟩,⟨Z2900,(R (R Z7283 u44 44) u46 46),Z2900,Z2900⟩⟩,⟨⟨Z637,Z4266,Z637,Z637⟩,⟨Z1370,Z5391,Z1370,Z1370⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R Z6494 u30 30),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7495,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4544 u60 60) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u23 Z1568 23),(R (R Z5585 u60 60) u124 124),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6742,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,(R (R Z7651 u30 30) u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3447,Z7676,(R u65 Z28 65)⟩,⟨Z891,(R (R (R Z4610 u60 60) u107 107) u124 124),Z891,Z891⟩,⟨(R u65 Z1689 65),Z5707,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z6838 u64 64),Z2635,Z2635⟩⟩,⟨⟨Z251,Z3718,(R (R Z7790 u44 44) u64 64),Z251⟩,⟨Z1076,(R Z4951 u15 15),Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z5868,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2780 117),(R Z7077 u44 44),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z493,(R Z4059 u15 15),Z493,Z493⟩,⟨(R u57 Z1253 57),Z5137,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2032 48),Z6322,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2927 57),(R Z7406 u44 44),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4358 u60 60) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1423,Z5449,Z1423,Z1423⟩,⟨Z2339,Z6577,Z2339,Z2339⟩,⟨Z3211,(R (R Z7560 u44 44) u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3539,Z7699,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u23 Z935 23),Z4646,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R Z1762 u106 106),(R (R Z5744 u60 60) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2696,Z6939,Z2696,Z2696⟩⟩,⟨⟨Z329,Z3775,(R Z7825 u44 44),Z329⟩,⟨Z1119,(R (R Z5002 u15 15) u106 106),Z1119,Z1119⟩,⟨Z1955,Z5998,Z1955,Z1955⟩,⟨(R u53 Z2818 53),(R (R Z7166 u44 44) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4109 u15 15) u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1310 u30 30),Z5171,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2079,(R Z6382 u44 44),Z2079,Z2079⟩,⟨(R u121 Z2944 121),(R Z7440 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z735,Z4414,Z735,Z735⟩,⟨Z1484,(R (R Z5496 u60 60) u124 124),Z1484,Z1484⟩,⟨(R u48 Z2407 48),(R Z6658 u46 46),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3260,(R (R Z7593 u30 30) u46 46),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3594,(R (R Z7726 u44 44) u64 64),(R u68 Z163 68)⟩,⟨(R u4 Z982 4),Z4708,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z6981 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3826,(R (R (R Z7845 u44 44) u46 46) u64 64),(R u68 Z365 68)⟩,⟨(R u23 Z1140 23),(R (R Z5023 u15 15) u107 107),(R u23 Z1140 23),(R u23 Z1140 23)⟩,⟨Z1977,(R Z6086 u46 46),Z1977,Z1977⟩,⟨Z2882,Z7245,Z2882,Z2882⟩⟩,⟨⟨Z619,Z4174,Z619,Z619⟩,⟨Z1337,Z5362,Z1337,Z1337⟩,⟨(R (R Z2157 u44 44) u46 46),Z6450,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u57 Z3012 57),Z7468,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z751,Z4506,Z751,Z751⟩,⟨(R u78 Z1545 78),(R Z5551 u107 107),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z6710 u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3335,Z7637,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3675,(R (R (R Z7759 u30 30) u44 44) u46 46),(R u1 Z182 1)⟩,⟨Z1018,Z4731,Z1018,Z1018⟩,⟨Z1865,(R (R Z5829 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u117 Z2748 117),(R Z7021 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3873,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1197 32),(R (R (R Z5055 u15 15) u60 60) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2008,Z6210,Z2008,Z2008⟩,⟨Z2904,(R (R Z7289 u46 46) u64 64),Z2904,Z2904⟩⟩,⟨⟨Z641,Z4296,Z641,Z641⟩,⟨Z1375,(R (R Z5405 u60 60) u124 124),Z1375,Z1375⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6510,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3158,Z7503,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z843 65),Z4550,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1595,Z5661,Z1595,Z1595⟩,⟨Z2576,(R Z6778 u64 64),Z2576,Z2576⟩,⟨Z3384,(R Z7655 u44 44),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3415,Z7660,(R u1 Z12 1)⟩,⟨Z859,(R Z4576 u106 106),Z859,Z859⟩,⟨(R (R Z1604 u87 87) u96 96),Z5681,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2602,(R Z6792 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z208 65),Z3689,(R Z7766 u30 30),(R u65 Z208 65)⟩,⟨(R u53 Z1033 53),(R Z4917 u15 15),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1885 53),(R (R Z5836 u60 60) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,(R Z7028 u44 44),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),Z3878,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5085 u60 60) u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2014,Z6250,Z2014,Z2014⟩,⟨Z2909,(R Z7348 u44 44),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4304 u60 60) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1388,Z5414,Z1388,Z1388⟩,⟨(R Z2316 u46 46),(R Z6534 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7512 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3493,(R (R Z7681 u44 44) u64 64),(R u65 Z33 65)⟩,⟨Z901,Z4626,Z901,Z901⟩,⟨(R u65 Z1703 65),(R Z5717 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6852 u46 46),Z2658,Z2658⟩⟩,⟨⟨Z264,Z3737,(R Z7807 u64 64),Z264⟩,⟨Z1103,(R Z4965 u15 15),Z1103,Z1103⟩,⟨Z1931,Z5903,Z1931,Z1931⟩,⟨(R u117 Z2785 117),Z7112,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z525,(R Z4076 u15 15),Z525,Z525⟩,⟨(R u121 Z1271 121),(R (R (R Z5154 u60 60) u106 106) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2050 48),Z6342,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2932 121),(R Z7419 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4368,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5468 u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2347,(R Z6614 u46 46),Z2347,Z2347⟩,⟨Z3237,(R Z7578 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3568,Z7712,(R u68 (R u65 Z117 65) 68)⟩,⟨Z958,(R (R Z4682 u60 60) u124 124),Z958,Z958⟩,⟨Z1787,Z5752,Z1787,Z1787⟩,⟨(R Z2714 u124 124),(R Z6945 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3784,(R (R Z7833 u44 44) u46 46),(R u4 Z335 4)⟩,⟨Z1126,(R Z5010 u15 15),Z1126,Z1126⟩,⟨Z1964,Z6018,Z1964,Z1964⟩,⟨(R u117 Z2833 117),(R Z7197 u44 44),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4116 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1319,(R (R Z5187 u60 60) u124 124),Z1319,Z1319⟩,⟨(R u57 Z2086 57),Z6406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2953 57),(R (R Z7448 u30 30) u44 44),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z740,Z4470,Z740,Z740⟩,⟨Z1497,Z5505,Z1497,Z1497⟩,⟨Z2418,(R Z6670 u64 64),Z2418,Z2418⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7604 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3615,(R Z7735 u30 30),(R u68 Z168 68)⟩,⟨(R u4 Z990 4),Z4718,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R Z5802 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R Z6988 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3831,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u23 Z1150 23),(R Z5031 u15 15),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1984,Z6145,Z1984,Z1984⟩,⟨Z2892,Z7259,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z628 78),Z4184,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1346,(R Z5376 u106 106),Z1346,Z1346⟩,⟨Z2206,Z6470,Z2206,Z2206⟩,⟨(R u121 Z3038 121),Z7476,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z756,(R Z4520 u107 107),Z756,Z756⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5564,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6725,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,(R Z7643 u30 30),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,Z7667,(R u65 Z21 65)⟩,⟨Z875,(R Z4587 u106 106),Z875,Z875⟩,⟨(R u32 Z1623 32),Z5694,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2610,(R Z6819 u30 30),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z218 65),Z3696,Z7779,(R u65 Z218 65)⟩,⟨(R u53 Z1043 53),(R Z4940 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),Z5859,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),(R Z7035 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z440,Z3882,Z440,Z440⟩,⟨(R Z1234 u96 96),Z5098,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2024,(R Z6274 u44 44),Z2024,Z2024⟩,⟨(R u57 Z2916 57),(R Z7383 u44 44),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4324,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1392,(R Z5422 u107 107),Z1392,Z1392⟩,⟨Z2321,(R (R Z6549 u30 30) u44 44),Z2321,Z2321⟩,⟨Z3199,(R (R Z7527 u30 30) u46 46),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3527,(R Z7688 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨Z913,Z4636,Z913,Z913⟩,⟨Z1726,Z5728,Z1726,Z1726⟩,⟨Z2663,(R Z6875 u44 44),Z2663,Z2663⟩⟩,⟨⟨Z277,Z3756,(R (R Z7811 u44 44) u64 64),Z277⟩,⟨Z1108,(R Z4973 u15 15),Z1108,Z1108⟩,⟨(R Z1945 u46 46),Z5962,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2789 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4084 u15 15) u106 106),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 Z1279 121),(R Z5161 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2060,Z6354,Z2060,Z2060⟩,⟨(R u121 Z2937 121),Z7428,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4392,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1469 u30 30),(R (R (R Z5478 u60 60) u107 107) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u78 Z2394 78),Z6630,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3245,(R Z7583 u44 44),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3577,(R Z7718 u44 44),(R u4 Z154 4)⟩,⟨(R Z968 u87 87),Z4692,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1803,(R (R (R Z5776 u60 60) u106 106) u124 124),Z1803,Z1803⟩,⟨(R Z2718 u124 124),(R Z6967 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3792,(R Z7837 u46 46),(R u4 Z345 4)⟩,⟨(R u23 Z1131 23),(R (R Z5015 u15 15) u106 106),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z1970,Z6058,Z1970,Z1970⟩,⟨(R u117 Z2844 117),Z7220,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4132,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1326,(R (R Z5191 u60 60) u124 124),Z1326,Z1326⟩,⟨(R u57 Z2095 57),Z6422,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),Z7455,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z744,(R Z4480 u107 107),Z744,Z744⟩,⟨(R u78 Z1532 78),Z5531,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2447,(R Z6678 u44 44),Z2447,Z2447⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7623 u44 44) u46 46),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3621,(R (R Z7744 u30 30) u46 46),(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),(R (R Z4723 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R (R (R Z5808 u60 60) u107 107) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R (R Z6996 u30 30) u44 44),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z384,Z3837,Z384,Z384⟩,⟨(R u23 Z1154 23),(R (R (R Z5044 u15 15) u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1995,Z6170,Z1995,Z1995⟩,⟨Z2896,(R Z7264 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u78 Z633 78),Z4254,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1361,(R (R (R Z5387 u60 60) u107 107) u124 124),Z1361,Z1361⟩,⟨(R Z2212 u44 44),Z6486,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7487 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4540,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R (R Z5578 u60 60) u124 124),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6734,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3372,(R (R Z7648 u30 30) u46 46),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R Z7673 u44 44),(R u65 Z25 65)⟩,⟨Z885,(R Z4604 u107 107),Z885,Z885⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5702 u60 60) u124 124),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2621,(R Z6829 u30 30),Z2621,Z2621⟩⟩,⟨⟨Z238,Z3713,(R (R Z7787 u44 44) u46 46),Z238⟩,⟨(R u117 Z1067 117),(R Z4948 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R (R Z5863 u60 60) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),Z7068,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3886,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1244 57),Z5130,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2028,(R Z6310 u30 30),Z2028,Z2028⟩,⟨(R u57 Z2921 57),(R (R Z7391 u44 44) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4340,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1406 32),(R Z5445 u107 107),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2328,(R Z6562 u30 30),Z2328,Z2328⟩,⟨Z3207,(R Z7552 u44 44),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3534,(R Z7694 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,Z4641,Z917,Z917⟩,⟨Z1750,(R (R Z5740 u60 60) u124 124),Z1750,Z1750⟩,⟨Z2678,Z6895,Z2678,Z2678⟩⟩,⟨⟨Z316,Z3761,(R Z7822 u64 64),Z316⟩,⟨Z1116,(R Z4998 u15 15),Z1116,Z1116⟩,⟨Z1951,Z5986,Z1951,Z1951⟩,⟨(R u53 Z2809 53),(R Z7158 u44 44),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4104 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1296,Z5168,Z1296,Z1296⟩,⟨Z2072,Z6377,Z2072,Z2072⟩,⟨(R u121 Z2941 121),(R Z7433 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4411 u60 60) u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1473,Z5486,Z1473,Z1473⟩,⟨(R u48 Z2403 48),(R Z6650 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3257,(R Z7587 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3589,(R (R Z7723 u44 44) u46 46),(R u68 Z160 68)⟩,⟨(R u4 Z976 4),Z4702,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1816 u107 107),(R (R (R Z5783 u60 60) u106 106) u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2725 53),Z6976,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3806,(R Z7842 u64 64),(R u4 Z352 4)⟩,⟨(R u23 Z1136 23),(R (R Z5019 u15 15) u106 106),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z1974,Z6077,Z1974,Z1974⟩,⟨Z2878,(R Z7238 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z595,Z4160,Z595,Z595⟩,⟨Z1334,Z5339,Z1334,Z1334⟩,⟨(R u121 Z2128 121),Z6438,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2999,(R Z7463 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z748,Z4500,Z748,Z748⟩,⟨(R u78 Z1536 78),(R (R Z5542 u106 106) u107 107),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2451 u112 112),(R Z6705 u64 64),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3325,(R Z7631 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3671,(R (R Z7754 u30 30) u44 44),(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R (R Z4727 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R (R (R Z5815 u60 60) u107 107) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R Z7005 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3861,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u23 Z1186 23),(R (R (R Z5051 u15 15) u60 60) u124 124),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2004,(R Z6194 u30 30),Z2004,Z2004⟩,⟨Z2901,(R Z7284 u44 44),Z2901,Z2901⟩⟩,⟨⟨Z638,Z4272,Z638,Z638⟩,⟨Z1372,(R (R Z5394 u60 60) u124 124),Z1372,Z1372⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),Z6498,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7499,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4546,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u23 Z1571 23),Z5586,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2560,(R Z6747 u64 64),Z2560,Z2560⟩,⟨Z3378,Z7652,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3477,(R Z7677 u64 64),(R u65 Z29 65)⟩,⟨Z892,(R (R (R Z4611 u60 60) u107 107) u124 124),Z892,Z892⟩,⟨(R u65 Z1692 65),(R Z5713 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R (R Z6843 u30 30) u44 44),Z2639,Z2639⟩⟩,⟨⟨(R Z253 u14 14),Z3719,(R Z7791 u46 46),(R Z253 u14 14)⟩,⟨Z1088,(R Z4952 u15 15),Z1088,Z1088⟩,⟨(R u117 Z1917 117),(R (R Z5869 u60 60) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2781 117),Z7079,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4060 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u57 Z1254 57),(R (R Z5145 u60 60) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2033,Z6326,Z2033,Z2033⟩,⟨(R u57 Z2928 57),(R Z7410 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4360 u60 60) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1441 u96 96),(R (R Z5451 u60 60) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2342,(R Z6582 u44 44),Z2342,Z2342⟩,⟨(R Z3232 u64 64),Z7567,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3540,(R Z7700 u44 44),(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,Z4648,Z941,Z941⟩,⟨(R Z1763 u106 106),(R (R Z5747 u60 60) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2699,Z6940,Z2699,Z2699⟩⟩,⟨⟨(R Z330 u87 87),Z3776,(R (R Z7826 u44 44) u64 64),(R Z330 u87 87)⟩,⟨Z1121,(R Z5004 u15 15),Z1121,Z1121⟩,⟨Z1959,Z6002,Z1959,Z1959⟩,⟨(R u53 (R u23 Z2819 23) 53),(R (R Z7169 u46 46) u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4110 u15 15) u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1311 u30 30),(R (R Z5180 u60 60) u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2080 u112 112),(R Z6386 u46 46),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2945 121),Z7442,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z736,Z4415,Z736,Z736⟩,⟨Z1485,Z5498,Z1485,Z1485⟩,⟨(R u48 Z2409 48),Z6661,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3261,(R Z7594 u30 30),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3595,(R Z7727 u46 46),(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R (R Z4710 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R Z5788 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6983,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3827,(R (R Z7847 u44 44) u64 64),(R u68 Z366 68)⟩,⟨(R u23 Z1143 23),(R (R Z5024 u15 15) u107 107),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z1978,(R Z6098 u64 64),Z1978,Z1978⟩,⟨(R Z2883 u64 64),(R Z7247 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4176,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1338,(R Z5363 u106 106),Z1338,Z1338⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6454 u30 30),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u57 Z3013 57),(R Z7469 u44 44),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z752,Z4508,Z752,Z752⟩,⟨(R u78 Z1546 78),(R (R (R Z5556 u60 60) u107 107) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z6716,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3337,(R Z7638 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3677,(R (R Z7760 u30 30) u44 44),(R u1 Z186 1)⟩,⟨Z1023,(R Z4905 u15 15),Z1023,Z1023⟩,⟨Z1871,Z5831,Z1871,Z1871⟩,⟨(R u117 Z2749 117),(R Z7022 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3874,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1202 32),(R Z5056 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2010,(R Z6214 u44 44),Z2010,Z2010⟩,⟨Z2905,(R Z7291 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z644,Z4300,Z644,Z644⟩,⟨Z1377,Z5407,Z1377,Z1377⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6514 u44 44),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7506,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4552,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1598,(R Z5668 u106 106),Z1598,Z1598⟩,⟨Z2581,Z6781,Z2581,Z2581⟩,⟨Z3385,(R Z7656 u46 46),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36816 ok36816)
