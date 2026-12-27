import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s30140 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 1144050653250650140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912858267791) (lf 15234859020) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 90169885884436) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646745) (lf 113258757996574) (lf 1646745) (lf 1646745)) (node (lf 3959873587) (lf 1117010363385823262) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269451923604) (lf 1022408385884373028) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007269) (lf 990893083426488346) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 113258623778870) (lf 1812111379) (lf 1812111379)) (node (lf 12550824091) (lf 138553498501216) (lf 12550824091) (lf 12550824091)) (node (lf 140202833862863) (lf 15235481688) (lf 140202833862863) (lf 140202833862863)) (node (lf 3416479) (lf 990895283926171696) (lf 3416479) (lf 3416479))) (node (node (lf 12483518602) (lf 13690830876) (lf 12483518602) (lf 12483518602)) (node (lf 4899528773) (lf 1135033558256894006) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 5903624714399380570126) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178809))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 918829986595848222) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 1022405086275698708) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906513073) (lf 6493947550754970746902) (lf 15906513073) (lf 15906513073))) (node (node (lf 7453250302387237781643) (lf 1089590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 125356003328046) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631447) (lf 1022435873809694758) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 7969741125347505913888) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182728842672787832836) (lf 1135019265209892940) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2089135) (lf 1135002771930923054) (lf 2089135) (lf 2089135)) (node (lf 123710025179345) (lf 5903624713299868942348) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162383) (lf 14765457464) (lf 3162383) (lf 3162383))) (node (node (lf 18144022454295) (lf 963869282075574300) (lf 18144022454295) (lf 18144022454295)) (node (lf 15638012101) (lf 9298122885732774887482) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 990876589946519566) (lf 136904835915977) (lf 136904835915977)) (lf 3227973))) (node (node (node (lf 1351813) (lf 8925724700) (lf 1351813) (lf 1351813)) (node (lf 11142049619144025096206) (lf 102258474139678) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 15101206729) (lf 1022418280549646358) (lf 15101206729) (lf 15101206729)) (node (lf 811059) (lf 91269531746326) (lf 811059) (lf 811059))) (node (node (lf 81605370723237347941498886) (lf 15435874311) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 13690830902) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769369) (lf 1022435875017654328) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641107641) (lf 999917875270189088) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117657945956486) (lf 1026943869269082208) (lf 117657945956486) (lf 117657945956486)) (node (lf 13624729795) (lf 7896044232040197341236) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 6051252709085342334988) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 122060556238916) (lf 3293463) (lf 3293463))) (node (node (lf 15100813465) (lf 1008908577555300380) (lf 15100813465) (lf 15100813465)) (node (lf 12249124497688531386436) (lf 9371972922318135263308) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811051) (lf 6936804512115580141582) (lf 811051) (lf 811051)) (lf 3408215))) (node (node (node (lf 335897) (lf 123154362794012) (lf 335897) (lf 335897)) (node (lf 11745419407) (lf 1144016568389681182) (lf 11745419407) (lf 11745419407)) (node (lf 14832787605) (lf 1022407286104293408) (lf 14832787605) (lf 14832787605)) (node (lf 1859763) (lf 14899396630) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 927837189810274350) (lf 3288604689) (lf 3288604689)) (node (lf 16711622837) (lf 138550948364346) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 1022431477910601798) (lf 16711884953) (lf 16711884953)) (node (lf 1711436585663037500) (lf 96768163708966) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14563877015) (lf 98959536406556) (lf 14563877015) (lf 14563877015)) (node (lf 56630151028807) (lf 963872580610506806) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 990895281510252556) (lf 1892455) (lf 1892455)) (lf 3260711)) (node (node (lf 125906229469349) (lf 1135020364117164060) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306960629901) (lf 9372081032898448162936) (lf 130306960629901) (lf 130306960629901)) (node (lf 1663147) (lf 5903633724897170210836) (lf 1663147) (lf 1663147)) (lf 3375457)))) (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 442398) (lf 3825541159) (lf 3825541159)) (node (lf 122609439695047) (lf 1022405085873045518) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958095) (lf 101165002326036) (lf 1958095) (lf 1958095))) (node (node (lf 1006739467) (lf 125353251864606) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 1117018059967332382) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 1022424878559035428) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523817079) (lf 990895282449776666) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 123151745204229) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504349) (lf 139653278580836) (lf 33539064504349) (lf 33539064504349)) (node (lf 139653010940118) (lf 2056412) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178761) (lf 114361021104176) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 15301640220) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416069) (lf 7896125300132025040954) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498665) (lf 6789077437138304417806) (lf 57731273498665) (lf 57731273498665)) (lf 3309881))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 1026916379263352862) (lf 15637815465) (lf 15637815465)) (node (lf 12396644407632368042000) (lf 1022420479438716948) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1071986469257216176) (lf 990876590483390486) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 9887797105876965343236) (lf 12483354682) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447589) (lf 12080037940) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 16845684774) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 96767761055776) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 1135020364855738446) (lf 10268876947) (lf 10268876947)) (node (lf 1548465) (lf 9297996778346138517550) (lf 1548465) (lf 1548465)) (node (lf 123709890961569) (lf 999880490532110348) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293455) (lf 990900782289698876) (lf 3293455) (lf 3293455))) (node (node (lf 1288047087694594070) (lf 1144013269854748700) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 5302231115) (lf 9150611983537613340730) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 6789122473134578204686) (lf 15638241449) (lf 15638241449)) (lf 3211591))) (node (node (node (lf 319495) (lf 229383) (lf 319495) (lf 319495)) (node (lf 11142328842320922066958) (lf 125351036895262) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 712787) (lf 124809469149206) (lf 712787) (lf 712787)) (node (lf 2056437) (lf 999900282412793878) (lf 2056437) (lf 2056437))) (node (node (lf 927820697673220230) (lf 16912449541) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1515577) (lf 15301640246) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987383320) (lf 15235219512) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1121531563521802424) (lf 14899478560) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214797335) (lf 1135030260326170720) (lf 2214797335) (lf 2214797335)) (node (lf 1613893) (lf 8412634130898297126964) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 6936696424625011425292) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490077) (lf 14765572166) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 927853678659469340) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301387) (lf 9298194954321929224270) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941731) (lf 999902480899211278) (lf 1941731) (lf 1941731)) (lf 3178841))) (node (node (node (lf 1187975) (lf 136348368306204) (lf 1187975) (lf 1187975)) (node (lf 1369121227842846736) (lf 1035940071326973982) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14832836757) (lf 1022418281220735008) (lf 14832836757) (lf 14832836757)) (node (lf 8121131109) (lf 6789122479731647971354) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805715087) (lf 1116988374025961518) (lf 10805715087) (lf 10805715087)) (node (lf 1116994424494424216) (lf 125358016593996) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 23220338762) (lf 138003609075782) (lf 23220338762) (lf 23220338762)) (node (lf 1139548161054572732) (lf 990895283255083046) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416458905) (lf 113254932398108) (lf 12416458905) (lf 12416458905)) (node (lf 98531217821735768226848774) (lf 1026932871938015286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108202919607636519910162470) (lf 990900779068473356) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3522863)) (node (node (lf 1026919682161262724) (lf 1117010363385823260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898132620) (lf 1022405085738827788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 5903651739295679725588) (lf 7315693645) (lf 7315693645)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 15033171998) (lf 7046766629) (lf 7046766629)) (node (lf 131406606491791) (lf 1022431474152505358) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040911023) (lf 107762072190996) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 138547391594526) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 1135043453861691422) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 1044959919126413348) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 114359544709146) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 918836587491065914) (lf 10403111059) (lf 10403111059)) (node (lf 1423171021246464028) (lf 139654620758136) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1843297) (lf 15571116136) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 14899609648) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025421) (lf 17046683676) (lf 33537051025421) (lf 33537051025421)) (node (lf 7047094345) (lf 9298077849736501100602) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 990874390923231246) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 837768490630152222) (lf 12550791339) (lf 12550791339)) (node (lf 123709085573321) (lf 124809334915092) (lf 123709085573321) (lf 123709085573321)) (node (lf 974965) (lf 6789122477532624715798) (lf 974965) (lf 974965))) (node (node (lf 112159649513604) (lf 13825064967) (lf 112159649513604) (lf 112159649513604)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 1022435874480783408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164280) (lf 101165807632416) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 1026938371845161046) (lf 1237015) (lf 1237015)) (node (lf 1450145) (lf 9298122879135705120814) (lf 1450145) (lf 1450145)) (node (lf 8302034753247350751392) (lf 82472767504396) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227925) (lf 990910677894496316) (lf 3227925) (lf 3227925))) (node (node (lf 53328528793629) (lf 117653515976732) (lf 53328528793629) (lf 53328528793629)) (node (lf 13893214411) (lf 7896134317226884448332) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 990879888481452046) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457357))) (node (node (node (lf 1368199) (lf 102263507337244) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 139646432886814) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 16845553686) (lf 1728707) (lf 1728707)) (node (lf 2056439) (lf 103364159832086) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 17046741118) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 17046683702) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564384921) (lf 1022431477239513148) (lf 14564384921) (lf 14564384921)) (node (lf 2072827) (lf 91270471270436) (lf 2072827) (lf 2072827))) (node (node (lf 3825410069) (lf 1144039658604183652) (lf 3825410069) (lf 3825410069)) (node (lf 13758931139) (lf 9150548929844295155764) (lf 13758931139) (lf 13758931139)) (node (lf 130307766132933) (lf 87970325725196) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211553) (lf 14899871824) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 1035940071326973980) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301381) (lf 8486529212276024311894) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 114358739402766) (lf 1958115) (lf 1958115)) (lf 3342681))) (node (node (node (lf 1187973) (lf 1089566) (lf 1187973) (lf 1187973)) (node (lf 11879702673) (lf 963883575726948382) (lf 11879702673) (lf 11879702673)) (node (lf 16443482309) (lf 1022431475360464928) (lf 16443482309) (lf 16443482309)) (node (lf 7852564533) (lf 990879889286758426) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456909) (lf 837768495663366196) (lf 11879456909) (lf 11879456909)) (node (lf 1414163272302936090) (lf 125358150811726) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 190221015138330) (lf 1022435876628267088) (lf 190221015138330) (lf 190221015138330)) (node (lf 210015244697710) (lf 114360350015526) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1269787) (lf 126450682544156) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 1117005965339246646) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 118756651761676) (lf 135805324288199) (lf 135805324288199)) (lf 3309873)) (node (node (lf 30239724199971) (lf 1135030259721961500) (lf 30239724199971) (lf 30239724199971)) (node (lf 12322920481182758551622) (lf 1022418279878557708) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941709) (lf 999883789603913748) (lf 1941709) (lf 1941709)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 16912449566) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297806) (lf 15234875406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040927409) (lf 14765162516) (lf 16040927409) (lf 16040927409))) (node (node (lf 11476787339) (lf 12080021509) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 11677384750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 1022418281623388198) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 14899429402) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1144016568860000314) (lf 14161240211) (lf 14161240211)) (node (lf 16980091061) (lf 9297969756748374245422) (lf 16980091061) (lf 16980091061)) (node (lf 193520556703776) (lf 990869992742436876) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244301) (lf 114361557975096) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 98959670804508) (lf 33537050976269) (lf 33537050976269)) (node (lf 14564270279) (lf 9298086856935755857978) (lf 14564270279) (lf 14564270279)) (node (lf 136904835916005) (lf 6493947546356924235790) (lf 136904835916005) (lf 136904835916005)) (lf 3350935))) (node (node (node (lf 303109) (lf 3506559) (lf 303109) (lf 303109)) (node (lf 837765199679471754) (lf 1035926877187244062) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448465) (lf 16845537300) (lf 14027448465) (lf 14027448465)) (node (lf 974947) (lf 990879889018322966) (lf 974947) (lf 974947))) (node (node (lf 43433863553039) (lf 15033491552) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002839869819446395028) (lf 136351522422836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 16845766704) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 103364830920736) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84023517546404981246148614) (lf 1135024762768031830) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103366442483872) (lf 9298276001523035996206) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013430876934635680) (lf 7969687071156861091852) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162391) (lf 14765490236) (lf 3162391) (lf 3162391))) (node (node (lf 10625473221738958618640) (lf 139646432886812) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13893197963) (lf 9150548943038434689100) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 91268994875406) (lf 892971) (lf 892971)) (lf 3178833))) (node (node (node (lf 598023) (lf 113258757996572) (lf 598023) (lf 598023)) (node (lf 16040468655) (lf 1008908577555300382) (lf 16040468655) (lf 16040468655)) (node (lf 14832836819) (lf 124809334964250) (lf 14832836819) (lf 14832836819)) (node (lf 2056419) (lf 999917874599100438) (lf 2056419) (lf 2056419))) (node (node (lf 5435957263) (lf 810743599364210734) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289750265880) (lf 123157785346106) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272265) (lf 16845865020) (lf 15101272265) (lf 15101272265)) (node (lf 208915598835820) (lf 107763145932836) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5973155865) (lf 1135043454465704056) (lf 5973155865) (lf 5973155865)) (node (lf 15369576645) (lf 9150620987438333214772) (lf 15369576645) (lf 15369576645)) (node (lf 130307497435301) (lf 96766418878476) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227941) (lf 127558248792168) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 963883575726948380) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 8486529217773582450784) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859787) (lf 14765113358) (lf 1859787) (lf 1859787)) (lf 3473755))) (node (node (node (lf 1253521) (lf 9060139038) (lf 1253521) (lf 1253521)) (node (lf 1450129) (lf 1135020364117164062) (lf 1450129) (lf 1450129)) (node (lf 1098999269854691524) (lf 138003608764448) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712114357) (lf 91269800181786) (lf 16712114357) (lf 16712114357))) (node (node (lf 14027202705) (lf 1116991671687872519) (lf 14027202705) (lf 14027202705)) (node (lf 12685107355) (lf 125358687682646) (lf 12685107355) (lf 12685107355)) (node (lf 16980353229) (lf 16846028880) (lf 16980353229) (lf 16980353229)) (node (lf 17114783967) (lf 14899527718) (lf 17114783967) (lf 17114783967))) (node (node (lf 3959676955) (lf 11677319196) (lf 3959676955) (lf 3959676955)) (node (lf 8486466154191170060422) (lf 1135024762163740726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 14899314700) (lf 135805189808295) (lf 135805189808295)) (lf 3408183)) (node (node (lf 783718705347707014) (lf 1117019159478976540) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609573945547) (lf 1022435872064864268) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735143) (lf 6936696429023057936404) (lf 8523735143) (lf 8523735143)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 1144052852273938460) (lf 1384489) (lf 1384489)) (node (lf 131406606508239) (lf 16845471756) (lf 131406606508239) (lf 131406606508239)) (node (lf 7449731119) (lf 91269397528596) (lf 7449731119) (lf 7449731119))) (node (node (lf 1646761) (lf 117653515780101) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 1135024762163740702) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854576788) (lf 1022413883442593828) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16443547829) (lf 999900282681229338) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422724115) (lf 113258757996598) (lf 3422724115) (lf 3422724115)) (node (lf 12550758555) (lf 139653010145376) (lf 12550758555) (lf 12550758555)) (node (lf 140202699579599) (lf 16846094424) (lf 140202699579599) (lf 140202699579599)) (node (lf 3514795) (lf 103365904662576) (lf 3514795) (lf 3514795))) (node (node (lf 102264984453258) (lf 13825064988) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436416071) (lf 1135043453861691446) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 999880490666328078) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211577))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 927837185984806942) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412361) (lf 1022407285298987028) (lf 53331750412361) (lf 53331750412361)) (node (lf 15638077617) (lf 6789095455934860443670) (lf 15638077617) (lf 15638077617))) (node (node (lf 1155085) (lf 1105974) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 126455514972206) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 138003608813606) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 91270202834976) (lf 17114783959) (lf 17114783959))) (node (node (lf 10182836929063844724740) (lf 963883579015348302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 17114292399) (lf 1144009971319881774) (lf 17114292399) (lf 17114292399)) (node (lf 123710025179297) (lf 6124985642184786214924) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211535) (lf 14899675192) (lf 3211535) (lf 3211535))) (node (node (lf 18144022454287) (lf 1026919677798285340) (lf 18144022454287) (lf 18144022454287)) (node (lf 14564335817) (lf 9371909862027747311674) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915945) (lf 84671925010446) (lf 136904835915945) (lf 136904835915945)) (lf 3260741))) (node (node (node (lf 1613957) (lf 9059942428) (lf 1613957) (lf 1613957)) (node (lf 11142328842871013457958) (lf 112155286749214) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 15101206673) (lf 1022431474689376278) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 6936768487716607623190) (lf 679987) (lf 679987))) (node (node (lf 113811198713999) (lf 15436144742) (lf 113811198713999) (lf 113811198713999)) (node (lf 11437512781245968695334) (lf 13825065014) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12691792317210438467608) (lf 124809335210040) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136904835801273) (lf 118757993938976) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 117657878806662) (lf 1026943869403299936) (lf 117657878806662) (lf 117657878806662)) (node (lf 14161600707) (lf 8412553066105004310580) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 6125039685380314759180) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 14765555780) (lf 3326231) (lf 3326231))) (node (node (lf 15100813457) (lf 1116994970222805020) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531386380) (lf 9298194953222417596492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 614443) (lf 999900281875922958) (lf 614443) (lf 614443)) (lf 3424599))) (node (node (node (lf 598041) (lf 125353251864604) (lf 598041) (lf 598041)) (node (lf 16040452239) (lf 927853678659469342) (lf 16040452239) (lf 16040452239)) (node (lf 14161584277) (lf 1022408385615937568) (lf 14161584277) (lf 14161584277)) (node (lf 1728691) (lf 127553416003606) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 963865986829303854) (lf 5436088337) (lf 5436088337)) (node (lf 136901614280857) (lf 139650460008506) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930377) (lf 1022435875957178438) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664395965) (lf 6936804525309719674918) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805780629) (lf 3624124444) (lf 10805780629) (lf 10805780629)) (node (lf 56630687948871) (lf 1026922976333217846) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 999902480764993548) (lf 57731273252903) (lf 57731273252903)) (lf 3408175)) (node (node (lf 810740302977712260) (lf 1144027563506122780) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8707854109071898132676) (lf 1022395190134030348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 6789077440436839301140) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490145)))) (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 12482723870) (lf 7046766631) (lf 7046766631)) (node (lf 122609439694991) (lf 1022413881966198798) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958063) (lf 990895282047123476) (lf 1958063) (lf 1958063))) (node (node (lf 1812045835) (lf 125353386082334) (lf 1812045835) (lf 1812045835)) (node (lf 12550824083) (lf 1135032458745249822) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788950) (lf 1022425978070679588) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147479) (lf 999902481704517658) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 136348368306230) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 138553901154406) (lf 68723570860085) (lf 68723570860085)) (node (lf 139653010940110) (lf 127558584352872) (lf 139653010940110) (lf 139653010940110)) (node (lf 3211529) (lf 118759067680816) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477275) (lf 15435874332) (lf 33537319477275) (lf 33537319477275)) (node (lf 5973286981) (lf 8265060181606887161914) (lf 5973286981) (lf 5973286981)) (node (lf 66527500754985) (lf 6936651389728249266190) (lf 66527500754985) (lf 66527500754985)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 1116988373152940062) (lf 15637881001) (lf 15637881001)) (node (lf 123709085573325) (lf 1022425976996937748) (lf 123709085573325) (lf 123709085573325)) (node (lf 130857723101360) (lf 999883789738131478) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 112709673787531) (lf 13691297868) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447573) (lf 102266661453876) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1022418282294476848) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305946681) (lf 6936804522011184791584) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12147925139) (lf 1144027564110495822) (lf 12147925139) (lf 12147925139)) (node (lf 1548449) (lf 8412634127599762243630) (lf 1548449) (lf 1548449)) (node (lf 123709890896033) (lf 81373255860236) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326223) (lf 108864268189756) (lf 3326223) (lf 3326223))) (node (node (lf 1288047087694594062) (lf 102258474139676) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 630859) (lf 9298185936127558189114) (lf 630859) (lf 630859)) (node (lf 136904835899593) (lf 7231844330904412749838) (lf 136904835899593) (lf 136904835899593)) (lf 3227975))) (node (node (node (lf 581639) (lf 1105948) (lf 581639) (lf 581639)) (node (lf 97318524510375) (lf 126450682740766) (lf 97318524510375) (lf 97318524510375)) (node (lf 680003) (lf 138003608682518) (lf 680003) (lf 680003)) (node (lf 2007267) (lf 101165136543766) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 16912523388) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772813353) (lf 15435874358) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272279) (lf 16845832248) (lf 15101272279) (lf 15101272279)) (node (lf 9187586568371679461560) (lf 127554087092256) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3825410071) (lf 1117018060839911524) (lf 3825410071) (lf 3825410071)) (node (lf 55530505183301) (lf 9371864822732938641460) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 7969714092754625363980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408159) (lf 14899789894) (lf 3408159) (lf 3408159))) (node (node (lf 11208532131) (lf 963882476215304220) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 9298276019115222040654) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 103363622961166) (lf 2056429) (lf 2056429)) (lf 3211609))) (node (node (node (lf 1253511) (lf 136348502523932) (lf 1253511) (lf 1253511)) (node (lf 1369121227842846736) (lf 1117004865827602462) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16443449541) (lf 1022420480244023328) (lf 16443449541) (lf 16443449541)) (node (lf 8121131061) (lf 6936696432321592819738) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456911) (lf 1116988374160179246) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 126457528238156) (lf 1531963) (lf 1531963)) (node (lf 23220338714) (lf 1044959921408114758) (lf 23220338714) (lf 23220338714)) (node (lf 1139548160517701820) (lf 103365233573926) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14563942553) (lf 117653515780124) (lf 14563942553) (lf 14563942553)) (node (lf 118211393167559) (lf 1117004865827602486) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563297027211302) (lf 108861046964236) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211569)) (node (node (lf 1026919682362613892) (lf 1135024762163740700) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8707854109071898083468) (lf 1022407284762116108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 6125012668180596998164) (lf 8389501005) (lf 8389501005)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 15301640222) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125297862) (lf 124809334865934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 108861583835156) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476770955) (lf 138547525812254) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 1144050653250650142) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 15235055652) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 118757591285786) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1026922978548154426) (lf 12013723795) (lf 12013723795)) (node (lf 12685107381) (lf 139654889193596) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 5903597691702104670220) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 127555160834096) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 927837185984806940) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047159881) (lf 9371864826031473524794) (lf 7047159881) (lf 7047159881)) (node (lf 13282196222757367775272) (lf 999881590177972238) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3506491))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 918833285130780702) (lf 11745452171) (lf 11745452171)) (node (lf 14027448521) (lf 124809469132820) (lf 14027448521) (lf 14027448521)) (node (lf 958563) (lf 7231844335302459260950) (lf 958563) (lf 958563))) (node (node (lf 112159850864772) (lf 13825531982) (lf 112159850864772) (lf 112159850864772)) (node (lf 6936804533563976614036) (lf 123157382692916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 124809335144496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 7969840204539308245024) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 47832447049751) (lf 1035945571099918422) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685090993) (lf 9298167915131978907694) (lf 12685090993) (lf 12685090993)) (node (lf 1013431976714764448) (lf 5903651734897633214476) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277077) (lf 118759872987196) (lf 3277077) (lf 3277077))) (node (node (lf 53328528793625) (lf 126450682740764) (lf 53328528793625) (lf 53328528793625)) (node (lf 13758980291) (lf 9150512914241415659596) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 999887087736193038) (lf 909421) (lf 909421)) (lf 3440975))) (node (node (node (lf 1630343) (lf 112159112134684) (lf 1630343) (lf 1630343)) (node (lf 97318524477583) (lf 918836583665713182) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 1022405086678351898) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 107762206408726) (lf 2023651) (lf 2023651))) (node (node (lf 1140973581) (lf 17046683655) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136281) (lf 112162668904506) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904298930391) (lf 124809335242812) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089211) (lf 96768029491236) (lf 2089211) (lf 2089211))) (node (node (lf 5972893717) (lf 1144039658738401380) (lf 5972893717) (lf 5972893717)) (node (lf 15369543875) (lf 8412724202890844700724) (lf 15369543875) (lf 15369543875)) (node (lf 130307766132901) (lf 7231862344203410636812) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244321) (lf 122060556402776) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 1117004865827602460) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323589) (lf 9298194958719975735382) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 999917874062229518) (lf 2056431) (lf 2056431)) (lf 3359067))) (node (node (node (lf 1253509) (lf 1105950) (lf 1253509) (lf 1253509)) (node (lf 1450159) (lf 1008919572671741982) (lf 1450159) (lf 1450159)) (node (lf 14832672917) (lf 1022435873407041568) (lf 14832672917) (lf 14832672917)) (node (lf 16980582645) (lf 999887088541499418) (lf 16980582645) (lf 16980582645))) (node (node (lf 14026940557) (lf 1008905279020367877) (lf 14026940557) (lf 14026940557)) (node (lf 11584825526706189451290) (lf 136353267253326) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305037) (lf 124809335406672) (lf 15101305037) (lf 15101305037)) (node (lf 25636626550) (lf 118758396592166) (lf 25636626550) (lf 25636626550))) (node (node (lf 32437673631771) (lf 136347495153692) (lf 32437673631771) (lf 32437673631771)) (node (lf 127008023109831) (lf 1135020364117164086) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288167) (lf 122060555780108) (lf 135805324288167) (lf 135805324288167)) (lf 3375413)) (node (node (lf 56628540203047) (lf 1035953265466703900) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920481182758551566) (lf 1022420478901846028) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484325) (lf 84672327663636) (lf 16980484325) (lf 16980484325)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 17046683678) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125265038) (lf 16845488142) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040730801) (lf 14899380244) (lf 16040730801) (lf 16040730801))) (node (node (lf 13624270987) (lf 12080685108) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 102266258800686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 1022424878693253158) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 6789140497428692369440) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 963882479369502796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138551150198964) (lf 918829986595913774) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025212121) (lf 999877191997177868) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260685) (lf 990910677626060856) (lf 3260685) (lf 3260685))) (node (node (lf 10478020867438799962124) (lf 837768490630152220) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15638012103) (lf 8265105217603160948794) (lf 15638012103) (lf 15638012103)) (node (lf 16712016103) (lf 6789095451536813932558) (lf 16712016103) (lf 16712016103)) (lf 3547567))) (node (node (node (lf 565253) (lf 3539327) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 1116991671687872542) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1022401787874983958) (lf 14027432137) (lf 14027432137)) (node (lf 974931) (lf 999887088273063958) (lf 974931) (lf 974931))) (node (node (lf 43433863667727) (lf 15301910628) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 1022420481854636088) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775325369) (lf 107762877497376) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83573018345606) (lf 1135024762163740679) (lf 83573018345606) (lf 83573018345606)) (node (lf 1597507) (lf 9372080992216517935150) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 990876589812301836) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 14899707964) (lf 3211543) (lf 3211543))) (node (node (lf 87046200935750735069642768) (lf 918836583665713180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 927853687049044106) (lf 9298122895628379537484) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909387) (lf 7674638246268285353998) (lf 909387) (lf 909387)) (lf 3244369))) (node (node (node (lf 204817) (lf 117656670355484) (lf 204817) (lf 204817)) (node (lf 131403519221903) (lf 1026922976333217822) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352197) (lf 138003608715290) (lf 14564352197) (lf 14564352197)) (node (lf 2056403) (lf 118757322850326) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 95666571755566) (lf 2214731789) (lf 2214731789)) (node (lf 11511308765289616048152) (lf 125356808634426) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711950553) (lf 1022425980218163268) (lf 16711950553) (lf 16711950553)) (node (lf 1711436585663037500) (lf 14765293604) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10268893333) (lf 1144052852877934716) (lf 10268893333) (lf 10268893333)) (node (lf 15369609413) (lf 9372062981116543303732) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041039229124) (lf 990893082486964236) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 1818844) (lf 3309861) (lf 3309861))) (node (node (lf 55528894308389) (lf 1026933971449659420) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306960629957) (lf 9372081019704308629600) (lf 130306960629957) (lf 130306960629957)) (node (lf 1859755) (lf 14899331086) (lf 1859755) (lf 1859755)) (lf 3490139))) (node (node (node (lf 1384593) (lf 102263641554974) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 1144027563506122782) (lf 1466419) (lf 1466419)) (node (lf 990910679371776148) (lf 1044959918857977888) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549861) (lf 990888685379911706) (lf 16980549861) (lf 16980549861))) (node (node (lf 7674638256168252850316) (lf 102263507337270) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916399648923) (lf 136353804124246) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553499295948) (lf 124809335472216) (lf 138553499295948) (lf 138553499295948)) (node (lf 17114718431) (lf 127554489745446) (lf 17114718431) (lf 17114718431))) (node (node (lf 102264984453258) (lf 12080021532) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466157489772093574) (lf 1135030259721961526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394310) (lf 127552744914956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424567)) (node (node (lf 8486285992611741450374) (lf 1135033558256893980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300559) (lf 124809334849548) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 990879888884105236) (lf 7449927759) (lf 7449927759)) (lf 3260777))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 11677319198) (lf 2751782949) (lf 2751782949)) (node (lf 122609573945487) (lf 1022399588314824718) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958119) (lf 96766955749396) (lf 1958119) (lf 1958119))) (node (node (lf 7379454317793767374980) (lf 117653515780103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 1144031961552699422) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1022418281489170468) (lf 1761367) (lf 1761367)) (node (lf 2007221) (lf 101165404979226) (lf 2007221) (lf 2007221))) (node (node (lf 5570207763) (lf 117656670355510) (lf 5570207763) (lf 5570207763)) (node (lf 9224218816401005428890) (lf 126459138850916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144037465621446862) (lf 15235530972) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3547567) (lf 107763951239216) (lf 3547567) (lf 3547567))) (node (node (lf 102264984453258) (lf 14362001436) (lf 102264984453258) (lf 102264984453258)) (node (lf 5973286983) (lf 1144052852273938486) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 81373390077966) (lf 1908841) (lf 1908841)) (lf 3227961))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 963865983540641822) (lf 15637749925) (lf 15637749925)) (node (lf 101553310987325458780586000) (lf 1022408384810631188) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 130857723298000) (lf 7231817313704694988822) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9887580933094851559428) (lf 12482723845) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915996995733) (lf 138550143057966) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068487) (lf 1044959919260631078) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 7674638256163890004000) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931263069331460) (lf 1117005966212005966) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 17047175342) (lf 7600896323561772761134) (lf 17047175342) (lf 17047175342)) (node (lf 123710025113761) (lf 6936642381429482881036) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244303) (lf 7969876248729490063420) (lf 3244303) (lf 3244303))) (node (node (lf 18144022421519) (lf 1035926877187244060) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638077641) (lf 9298167921729048674362) (lf 15638077641) (lf 15638077641)) (node (lf 16712016101) (lf 6125039686479826386958) (lf 16712016101) (lf 16712016101)) (lf 3342661))) (node (node (node (lf 122887) (lf 229381) (lf 122887) (lf 122887)) (node (lf 11142328842871013457934) (lf 113254932594718) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8265082710607389065360) (lf 1022435872735952918) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13651122103079349665842) (lf 96767089967126) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 113811198697611) (lf 16644087928) (lf 113811198697611) (lf 113811198697611)) (node (lf 11437512781245968695318) (lf 14362001462) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12691900403601495359512) (lf 138003608961080) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1121531563521933528) (lf 122060555943968) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1253401) (lf 1035951068523839584) (lf 1253401) (lf 1253401)) (node (lf 14161633475) (lf 9297996781644673400884) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 6493974566855176880140) (lf 1859747) (lf 1859747)) (node (lf 3375389) (lf 127556503011396) (lf 3375389) (lf 3375389))) (node (node (lf 123156108083344) (lf 1135009369000722460) (lf 123156108083344) (lf 123156108083344)) (node (lf 12249124496039062568972) (lf 9298122896727891165262) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13355938164704931299370) (lf 101164599672846) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3473751))) (node (node (node (lf 598057) (lf 125353386082332) (lf 598057) (lf 598057)) (node (lf 8781442908838841073806) (lf 963882476215304222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836805) (lf 1022413883174158368) (lf 14832836805) (lf 14832836805)) (node (lf 9224480056518695862450) (lf 6125039693076896153626) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 5436219409) (lf 5436219409)) (node (lf 16711622825) (lf 113263388508236) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 124809335324742) (lf 136904298930329) (lf 136904298930329)) (node (lf 1139548161054703836) (lf 101166210285606) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416393365) (lf 102258473943068) (lf 12416393365) (lf 12416393365)) (node (lf 98530627489893313900199942) (lf 1135009369000722486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 103363488743436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440943)) (node (node (lf 1026913085091496068) (lf 1026938369496236060) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8117504253868195217548) (lf 1022398488668962828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 999881590580625428) (lf 1941613) (lf 1941613)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3473779) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 13690830878) (lf 3288670245) (lf 3288670245)) (node (lf 131406606491847) (lf 1022420479036063758) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114718439) (lf 999902481301864468) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812062219) (lf 126452897726494) (lf 1812062219) (lf 1812062219)) (node (lf 837768498751226002) (lf 1117019159478976542) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12618104419007622332438) (lf 1022431475628900388) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147447) (lf 103364428267546) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 138547525812278) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 139653412798566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144037465621446862) (lf 1859806) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227913) (lf 122060556075056) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 16643981340) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047028805) (lf 8412634134196832010298) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 7231799294908138962958) (lf 66527500738601) (lf 66527500738601)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 1135002771930857502) (lf 3959808043) (lf 3959808043)) (node (lf 14027448525) (lf 1022431474555158548) (lf 14027448525) (lf 14027448525)) (node (lf 130857454665904) (lf 84672461881366) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 79174300680324) (lf 13691314252) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 1022425978875985968) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 7969822190140798730272) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147957909) (lf 1008923970718318597) (lf 12147957909) (lf 12147957909)) (node (lf 1515697) (lf 9298077843139431333934) (lf 1515697) (lf 1515697)) (node (lf 123709622460577) (lf 990874390789013516) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178773) (lf 990906279847919676) (lf 3178773) (lf 3178773))) (node (node (lf 1288046537603203086) (lf 112155286749212) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 647243) (lf 9371972912422530613306) (lf 647243) (lf 647243)) (node (lf 16712016073) (lf 7674566188674247294990) (lf 16712016073) (lf 16712016073)) (lf 3260743))) (node (node (node (lf 1171591) (lf 95666437472284) (lf 1171591) (lf 1171591)) (node (lf 11879702699) (lf 136347495350302) (lf 11879702699) (lf 11879702699)) (node (lf 679955) (lf 1044959918186889238) (lf 679955) (lf 679955)) (node (lf 2007251) (lf 990895282181341206) (lf 2007251) (lf 2007251))) (node (node (lf 927837190414786694) (lf 16912539772) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339772813337) (lf 16643981366) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384969) (lf 1022424880169648188) (lf 14564384969) (lf 14564384969)) (node (lf 1121531562716496056) (lf 6789149506826970382372) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5972893719) (lf 1117018059967332359) (lf 5972893719) (lf 5972893719)) (node (lf 11953832472922519257092) (lf 9298086853637220974644) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076773038304280612) (lf 990879888347234316) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490079) (lf 122060556337232) (lf 3490079) (lf 3490079))) (node (node (lf 11476967587) (lf 1008918473160097820) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 9372081009808703979598) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 107761669537806) (lf 1941707) (lf 1941707)) (lf 3227993))) (node (node (node (lf 1384583) (lf 138547391594524) (lf 1384583) (lf 1384583)) (node (lf 167129056083984) (lf 1135019264605519902) (lf 167129056083984) (lf 167129056083984)) (node (lf 14564237461) (lf 1022424878290599968) (lf 14564237461) (lf 14564237461)) (node (lf 8389566565) (lf 7231844337501482516506) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 1135002772669693998) (lf 14026940559) (lf 14026940559)) (node (lf 1414163272303001642) (lf 136353133035596) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 23220273178) (lf 15235334214) (lf 23220273178) (lf 23220273178)) (node (lf 2089087) (lf 107763280150566) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 123151745007644) (lf 14564139161) (lf 14564139161)) (node (lf 127008023060679) (lf 1135019264605519926) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 114358605185036) (lf 131407277777095) (lf 131407277777095)) (lf 3244337)) (node (node (lf 1368103) (lf 1144031961552699420) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1022408384273760268) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 6936669407425293664276) (lf 1941733) (lf 1941733)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 15435874334) (lf 7046832169) (lf 7046832169)) (node (lf 8191291231262545068174) (lf 138003608616974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 114359142055956) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 11677319173) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 1144052852273938462) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653084887) (lf 16845668388) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 122060555894810) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1026922978682372154) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 6862999539014284247086) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769360) (lf 6124958620587021942796) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178765) (lf 990895284463042616) (lf 3178765) (lf 3178765))) (node (node (lf 33537319477269) (lf 1116988373152940060) (lf 33537319477269) (lf 33537319477269)) (node (lf 13490512069) (lf 8412643141396086767674) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757233557544) (lf 82472901722126) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3522875))) (node (node (node (lf 106501) (lf 3441023) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 963869282075574302) (lf 12550758563) (lf 12550758563)) (node (lf 15101206735) (lf 1044959918052671508) (lf 15101206735) (lf 15101206735)) (node (lf 958547) (lf 7305631311597431685142) (lf 958547) (lf 958547))) (node (node (lf 1171471) (lf 14362386518) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 125356405981236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 138003608895536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643491687329514818043960) (lf 990895282852429856) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84022336846697872777953286) (lf 1117010364392734806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685025441) (lf 9298185929530488422446) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976714698912) (lf 6125012663782550487052) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293461) (lf 122060556173372) (lf 3293461) (lf 3293461))) (node (node (lf 53328528793617) (lf 136347495350300) (lf 53328528793617) (lf 53328528793617)) (node (lf 13758980235) (lf 9298086866831360507980) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 87970459942926) (lf 893027) (lf 893027)) (lf 3457359))) (node (node (node (lf 204807) (lf 112159246352412) (lf 204807) (lf 204807)) (node (lf 131403519221927) (lf 927843783054671902) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 1022420479841370138) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 108861718052886) (lf 2023635) (lf 2023635))) (node (node (lf 2214731791) (lf 17046757502) (lf 2214731791) (lf 2214731791)) (node (lf 66524279119913) (lf 113262180548666) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622509721) (lf 138003474776124) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 6936804524210208047140) (lf 2056379) (lf 2056379))) (node (node (lf 3825475609) (lf 1135033558861054054) (lf 3825475609) (lf 3825475609)) (node (lf 13758963909) (lf 9150611980239078457396) (lf 13758963909) (lf 13758963909)) (node (lf 134705812644005) (lf 90169349013516) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277089) (lf 14765719640) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 1135019264605519900) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 9298276023513268551766) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 118756785979406) (lf 1958091) (lf 1958091)) (lf 3391835))) (node (node (node (lf 1384581) (lf 95666571690014) (lf 1384581) (lf 1384581)) (node (lf 11879702673) (lf 1026933971449659422) (lf 11879702673) (lf 11879702673)) (node (lf 16443482261) (lf 124809335013408) (lf 16443482261) (lf 16443482261)) (node (lf 16712114405) (lf 87971265249306) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879587985) (lf 1008905281503756340) (lf 11879587985) (lf 11879587985)) (node (lf 1414162721943142426) (lf 138552290541646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16980386013) (lf 124809469624400) (lf 16980386013) (lf 16980386013)) (node (lf 25636626542) (lf 122060555993126) (lf 25636626542) (lf 25636626542))) (node (node (lf 2080612379) (lf 138546786844700) (lf 2080612379) (lf 2080612379)) (node (lf 7896134315035445444742) (lf 1035945568885194806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 1044956069225103372) (lf 128108608413863) (lf 128108608413863)) (lf 3424565)) (node (node (lf 88858040197222780681601030) (lf 1135032458745249820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920480632667160590) (lf 1022425976460066828) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906676941) (lf 6125039689778361270292) (lf 15906676941) (lf 15906676941)) (lf 3506535)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 810743593928343582) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 1022399588717477908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906709713) (lf 127553281785876) (lf 15906709713) (lf 15906709713))) (node (node (lf 11476885643) (lf 12080701492) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025196665124454420) (lf 112161863598126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 1022425978204897318) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 999889287967440928) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1008918475643289676) (lf 1220629) (lf 1220629)) (node (lf 1532079) (lf 927837185984872494) (lf 1532079) (lf 1532079)) (node (lf 123710025212113) (lf 78074720927756) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293453) (lf 999917876880801848) (lf 3293453) (lf 3293453))) (node (node (lf 10478020865789331144716) (lf 918833285130780700) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14027399365) (lf 8412679170193105797178) (lf 14027399365) (lf 14027399365)) (node (lf 15638257865) (lf 7231817309306648477710) (lf 15638257865) (lf 15638257865)) (lf 3178821))) (node (node (node (lf 1155205) (lf 8925708295) (lf 1155205) (lf 1155205)) (node (lf 26941189349391) (lf 1135006070465789982) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101206733) (lf 1022405086409916438) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 87970996813846) (lf 974899) (lf 974899))) (node (node (lf 81604190059559036492267526) (lf 15435874309) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769431) (lf 1022424879901212728) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238745) (lf 7969885240535582031904) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 963853893275631750) (lf 1135024762902249558) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4765294659) (lf 7527109350565335220276) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 999883789067042828) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 127555966140476) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 927843783054671900) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 7969786151448175050766) (lf 909355) (lf 909355)) (lf 3260753))) (node (node (node (lf 335889) (lf 117656804573212) (lf 335889) (lf 335889)) (node (lf 11745452199) (lf 1116994970222805022) (lf 11745452199) (lf 11745452199)) (node (lf 14564352149) (lf 15234973722) (lf 14564352149) (lf 14564352149)) (node (lf 2056371) (lf 122060555862038) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 837765197128482862) (lf 3288473613) (lf 3288473613)) (node (lf 12416622761) (lf 126456320278586) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 15235317828) (lf 15101272217) (lf 15101272217)) (node (lf 208915598835772) (lf 14899511332) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10805780631) (lf 245788) (lf 10805780631) (lf 10805780631)) (node (lf 8412634141899923931268) (lf 9372080995515052818484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 101164465455116) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 15571075176) (lf 3162407) (lf 3162407))) (node (node (lf 10773132748219717271556) (lf 1035941170838618140) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 121509793800333) (lf 9372081021903331885156) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 127552879132686) (lf 2056395) (lf 2056395)) (lf 3539291))) (node (node (node (lf 1646737) (lf 112159112134686) (lf 1646737) (lf 1646737)) (node (lf 3691421747) (lf 1026938369496236062) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691476) (lf 15235022880) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2072821) (lf 999895884634652698) (lf 2072821) (lf 2072821))) (node (node (lf 1204243) (lf 102263641554998) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 138552827412566) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025162959) (lf 124809469689944) (lf 123710025162959) (lf 123710025162959)) (node (lf 1148555360443678942) (lf 6936804530807277813808) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10403070090) (lf 442396) (lf 10403070090) (lf 10403070090)) (node (lf 8486466157489704943750) (lf 1117018059967332406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 5534689832924518449166) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473719)) (node (node (lf 1035920284480454790) (lf 1144040757645852700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122609573945543) (lf 138003474382860) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927727) (lf 999887088138846228) (lf 7449927727) (lf 7449927727)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 12080021534) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967695) (lf 1022401787338113038) (lf 131405666967695) (lf 131405666967695)) (node (lf 2089199) (lf 999900282278576148) (lf 2089199) (lf 2089199))) (node (node (lf 1138699) (lf 117656804573214) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 1035953265466703902) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1022420480512458788) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7969840201240773361690) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 117656804573238) (lf 1812127763) (lf 1812127763)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (node (lf 123160269340878) (lf 1859804) (lf 123160269340878) (lf 123160269340878)) (node (lf 3383707) (lf 108863462883376) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 15033171996) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047028807) (lf 7600977394952135344186) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 6493929531958414721038) (lf 66527500755045) (lf 66527500755045)) (lf 3277113))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 1008901980485435422) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632502259728) (lf 1022418280415428628) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 130857723297968) (lf 7305604289999667413014) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 81000833945388945089052676) (lf 12483338298) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 139649654702126) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 15235072038) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050661371723990) (lf 7969786161343779700768) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 99516071190675) (lf 1117005966346223694) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548473) (lf 7896044228741662457902) (lf 1548473) (lf 1548473)) (node (lf 123709890961617) (lf 990873291277369356) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260687) (lf 107764756545596) (lf 3260687) (lf 3260687))) (node (node (lf 17044242358287) (lf 1135006070465789980) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638143177) (lf 9371954898024021098554) (lf 15638143177) (lf 15638143177)) (node (lf 15638241481) (lf 6493974567954688507918) (lf 15638241481) (lf 15638241481)) (lf 3162439))) (node (node (node (lf 188423) (lf 1089564) (lf 188423) (lf 188423)) (node (lf 11142328842871013425166) (lf 117653515976734) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728595) (lf 124809334931478) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 6936804516513626652694) (lf 2023669) (lf 2023669))) (node (node (lf 783705509597364358) (lf 16644104312) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11437512780695877238806) (lf 15033172022) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103972048137830297584074776) (lf 1044959920468590648) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521933496) (lf 14765260832) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1677910037) (lf 1135030259721961477) (lf 1677910037) (lf 1677910037)) (node (lf 8338874188302428700867) (lf 9371783757939645825076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 6789122472035066576908) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 999917877820325958) (lf 3440925) (lf 3440925))) (node (node (lf 1335331) (lf 1144016568389681180) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 9298167932724164952142) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 990895281644470286) (lf 1958125) (lf 1958125)) (lf 3490135))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726492) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 1026932871938015262) (lf 1450033) (lf 1450033)) (node (lf 16443482329) (lf 828750299010629664) (lf 16443482329) (lf 16443482329)) (node (lf 8389599349) (lf 6493974574551758274586) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956877) (lf 1035923580733145134) (lf 9731956877) (lf 9731956877)) (node (lf 16711622809) (lf 117661435084876) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187843141784) (lf 124809469542470) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703804) (lf 7231970444888118886438) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14563877013) (lf 112155286552604) (lf 14563877013) (lf 14563877013)) (node (lf 98531217821732469624815622) (lf 1144016568389681206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 107761535320076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457327)) (node (node (lf 8412526037914533249156) (lf 1035945568885194780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707800064226900869260) (lf 1022401787203895308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501029) (lf 82473304375316) (lf 8389501029) (lf 8389501029)) (lf 3375461)))) (node (node (node (node (lf 286731) (lf 3506547) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 13825064990) (lf 3825541157) (lf 3825541157)) (node (lf 122609439662223) (lf 1022425976594284558) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911055) (lf 103364025614356) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 136348502523934) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 1135033558256893982) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 1022435873675477028) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 108861986488346) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 139647037456438) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810909) (lf 138555109113976) (lf 68723570810909) (lf 68723570810909)) (node (lf 139652943757518) (lf 2056414) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260681) (lf 14765391920) (lf 3260681) (lf 3260681))) (node (node (lf 33537051025429) (lf 16912449564) (lf 33537051025429) (lf 33537051025429)) (node (lf 5973352521) (lf 9150503897146556252218) (lf 5973352521) (lf 5973352521)) (node (lf 13282128667113555558440) (lf 7305586271203111387150) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440955))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 98959670804510) (lf 11745452195) (lf 11745452195)) (node (lf 114912858316945) (lf 1022435872601735188) (lf 114912858316945) (lf 114912858316945)) (node (lf 129757943038128) (lf 6493974572352735019030) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 918813498284261508) (lf 13825515598) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025317) (lf 113261777895476) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 1022431476434206768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164312) (lf 999900283083882528) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 810731505810817156) (lf 1008923973201428566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515681) (lf 9298086850338686091310) (lf 1515681) (lf 1515681)) (node (lf 1013431976714764496) (lf 999881590043754508) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195157) (lf 114361826410556) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 113254932594716) (lf 1318945) (lf 1318945)) (node (lf 614411) (lf 9298276008120105762874) (lf 614411) (lf 614411)) (node (lf 16712016041) (lf 7969714093854136991758) (lf 16712016041) (lf 16712016041)) (lf 3342663))) (node (node (node (lf 1237127) (lf 98965106622492) (lf 1237127) (lf 1237127)) (node (lf 97318524510351) (lf 138546787041310) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761491) (lf 15234940950) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 999902481436082198) (lf 2007219) (lf 2007219))) (node (node (lf 927837190347636870) (lf 17046683653) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524279136309) (lf 16912449590) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 1022425979681292348) (lf 16711885015) (lf 16711885015)) (node (lf 1121530463204868280) (lf 6936723459416915230756) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214797333) (lf 1135032459483644004) (lf 2214797333) (lf 2214797333)) (node (lf 11953940559313576148996) (lf 8412679166894570913844) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076771388835266596) (lf 999887087601975308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178785) (lf 14765654096) (lf 3178785) (lf 3178785))) (node (node (lf 12013838499) (lf 1026932871938015260) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 9298167937122211463254) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 108861181181966) (lf 1941675) (lf 1941675)) (lf 3277145))) (node (node (node (lf 1646727) (lf 245765) (lf 1646727) (lf 1646727)) (node (lf 11879702697) (lf 1144026463994478622) (lf 11879702697) (lf 11879702697)) (node (lf 16443449493) (lf 1022425977802244128) (lf 16443449493) (lf 16443449493)) (node (lf 8389566517) (lf 7969714100451206758426) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715085) (lf 1144009971790233646) (lf 10805715085) (lf 10805715085)) (node (lf 1414163272303001626) (lf 139651667968076) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 190221015138330) (lf 16845946950) (lf 190221015138330) (lf 190221015138330)) (node (lf 210015244697710) (lf 108862791794726) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 7969822190145161576596) (lf 125351036698652) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 118211393151171) (lf 1144026463994478646) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777063) (lf 990910674673270796) (lf 131407277777063) (lf 131407277777063)) (lf 3260721)) (node (node (lf 30239724216359) (lf 1026943867054456860) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523106831) (lf 1022413881831981068) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072813) (lf 990876590349172756) (lf 2072813) (lf 2072813)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 16643981342) (lf 7046897705) (lf 7046897705)) (node (lf 8781587041621250719886) (lf 1044959917650018318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040927441) (lf 118757188632596) (lf 16040927441) (lf 16040927441))) (node (node (lf 10403045515) (lf 11678031918) (lf 10403045515) (lf 10403045515)) (node (lf 33538661720085) (lf 98967723868206) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 1022413883576811558) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 14765211674) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1116994971095728186) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021045) (lf 8412526041208705155118) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769312) (lf 6493893502061884063756) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195149) (lf 103366441533496) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477261) (lf 1135002771930857500) (lf 33537319477261) (lf 33537319477261)) (node (lf 14027399367) (lf 9150512904345811009594) (lf 14027399367) (lf 14027399367)) (node (lf 15638257893) (lf 5903651735997144842254) (lf 15638257893) (lf 15638257893)) (lf 3244349))) (node (node (node (lf 172037) (lf 3473791) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 1026919677798285342) (lf 12550758539) (lf 12550758539)) (node (lf 123709085573265) (lf 15234924564) (lf 123709085573265) (lf 123709085573265)) (node (lf 958515) (lf 7969714098252183502870) (lf 958515) (lf 958515))) (node (node (lf 25840603766799) (lf 14362402902) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 126455917625396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 15235153968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 999902482107170848) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84023517438318590189256710) (lf 1135024762163740677) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416589985) (lf 9298194936729743179822) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976446263456) (lf 6936669403027247153164) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326229) (lf 1044956072446328892) (lf 3326229) (lf 3326229))) (node (node (lf 53328528777241) (lf 138546787041308) (lf 53328528777241) (lf 53328528777241)) (node (lf 13893198019) (lf 9371873843126332932172) (lf 13893198019) (lf 13893198019)) (node (lf 893003) (lf 90169483231246) (lf 893003) (lf 893003)) (lf 3490127))) (node (node (node (lf 335879) (lf 113258623778844) (lf 335879) (lf 335879)) (node (lf 11879702671) (lf 963872580610506782) (lf 11879702671) (lf 11879702671)) (node (lf 14430134419) (lf 1022431474957811738) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 114359276273686) (lf 2023603) (lf 2023603))) (node (node (lf 3288473615) (lf 810743593928343557) (lf 3288473615) (lf 3288473615)) (node (lf 11511025036863824265240) (lf 117660227125306) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762043033) (lf 1044959920737026108) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072701) (lf 103365099356196) (lf 2072701) (lf 2072701))) (node (node (lf 5972959257) (lf 1135033558995271782) (lf 5972959257) (lf 5972959257)) (node (lf 125907840344261) (lf 9371972909123995729972) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 91268860657676) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 14899937368) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 1144026463994478620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301325) (lf 9372081014206750490710) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958059) (lf 122060555796494) (lf 1958059) (lf 1958059)) (lf 3440987))) (node (node (node (lf 1646725) (lf 98964972404766) (lf 1646725) (lf 1646725)) (node (lf 1450153) (lf 1117005965339246622) (lf 1450153) (lf 1450153)) (node (lf 16443285653) (lf 124809469231136) (lf 16443285653) (lf 16443285653)) (node (lf 2040053) (lf 990883187821690906) (lf 2040053) (lf 2040053))) (node (node (lf 14027071633) (lf 1026919677798285319) (lf 14027071633) (lf 14027071633)) (node (lf 12685107371) (lf 139651802185806) (lf 12685107371) (lf 12685107371)) (node (lf 139103322218701) (lf 15235416144) (lf 139103322218701) (lf 139103322218701)) (node (lf 210015244697710) (lf 14765309990) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3959660571) (lf 139646432690204) (lf 3959660571) (lf 3959660571)) (node (lf 8486430125394151096454) (lf 1117010363385823286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 14765096972) (lf 131407143297191) (lf 131407143297191)) (lf 3522869)) (node (node (lf 127005338427555) (lf 1144039658134208540) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912858300615) (lf 1022431474018287628) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484301) (lf 6789122476433113088020) (lf 16980484301) (lf 16980484301)) (lf 3539303)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 95661135872030) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1022401787740766228) (lf 1712209) (lf 1712209)) (node (lf 15906709681) (lf 6051225692985136201750) (lf 15906709681) (lf 15906709681))) (node (node (lf 13624369291) (lf 442373) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740197) (lf 117659421818926) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 1022431475763118118) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 90170691190816) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 1026932874152804428) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2089147) (lf 1026916379263418414) (lf 2089147) (lf 2089147)) (node (lf 123710025212065) (lf 5682263784414951669772) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326221) (lf 118759604551736) (lf 3326221) (lf 3326221))) (node (node (lf 10478020867438799912972) (lf 927840484519739420) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14564270277) (lf 9150548933142830039098) (lf 14564270277) (lf 14564270277)) (node (lf 15638257833) (lf 7305604285601620901902) (lf 15638257833) (lf 15638257833)) (lf 3195205))) (node (node (node (lf 1220741) (lf 136348368306183) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 1144013269854748702) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 1022408384944848918) (lf 14027432081) (lf 14027432081)) (node (lf 811091) (lf 90170020102166) (lf 811091) (lf 811091))) (node (node (lf 81605370651179753903570950) (lf 15436128358) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339772796951) (lf 12482723894) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769417) (lf 1022431476971077688) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641238713) (lf 114359947362336) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 963853893275631750) (lf 1026943867054456837) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13356277955) (lf 7600896326860307644468) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 84671790792716) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 108864805060676) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164750401552) (lf 963872580610506780) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535388872717) (lf 8486529206778466173004) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 96766553096206) (lf 811083) (lf 811083)) (lf 3342673))) (node (node (node (lf 598033) (lf 123154228576284) (lf 598033) (lf 598033)) (node (lf 11745452175) (lf 1135009369000722462) (lf 11745452175) (lf 11745452175)) (node (lf 14832787653) (lf 16845586458) (lf 14832787653) (lf 14832787653)) (node (lf 1859795) (lf 14765178902) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 837765197262700590) (lf 5435957261) (lf 5435957261)) (node (lf 12416622745) (lf 136351925076026) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 16845930564) (lf 16711885001) (lf 16711885001)) (node (lf 208915598770236) (lf 6936768496512700645414) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 12416393367) (lf 95660598870044) (lf 12416393367) (lf 12416393367)) (node (lf 1630279) (lf 918836583665713206) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 7969840193544191967244) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227943)) (node (node (lf 125906229436579) (lf 1117005965339246620) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886822541) (lf 9372081023002843512934) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 5682272796012252938260) (lf 2056363) (lf 2056363)) (lf 3318163))) (node (node (node (lf 1384601) (lf 112159246352414) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 1035945568885194782) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070428668052) (lf 16845635616) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549813) (lf 96767358402586) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 112159112134710) (lf 1543675923) (lf 1543675923)) (node (lf 12550824107) (lf 136354475212896) (lf 12550824107) (lf 12550824107)) (node (lf 140202833862871) (lf 1044959922616074328) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162371) (lf 101166881374256) (lf 3162371) (lf 3162371))) (node (node (lf 12483518610) (lf 12482723868) (lf 12483518610) (lf 12483518610)) (node (lf 1646665) (lf 1117019159478976566) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 5682263785514463297550) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522871)) (node (node (lf 1035923583082487942) (lf 1135043453861691420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131405666967751) (lf 124809469067276) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 87970862596116) (lf 8523735119) (lf 8523735119)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p30140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5448a891321462f64042494f8cba174c3248ab5056e00fc4a9894f010a421c5ecc62b01ee0ce24a9c30d1311250e48f865d0ca219244a185a519b20b9c3648ccb02ce0adc61c82931569250e32886490d8a05b4363491f8c92194484f86c9212a423c2e9894312a6425c315891f214e2f62825cd090a36343a5ecc6510c921b24363859b060e136c5ec85f90d1e412a853c6490ca21b1c2d685af0d921b4c2ee85d30a22343c267850504f202147e0804d082d425e6848527099e34243698d0f0a0a10b427d49538c92194484f895189c21b224a1c6510c92427c36484e10da642543248651213e1b1c2d785ad212e254c4a886c90ba6250c843862b0872133c852c5051a1d250e369895312a2174c2729097210e110c31549419282250c04250a3922a244c84350a18eae1c2a84fc2e10daa0c6a84ec4c90e1f019c38787cea1370e3c0ab8513099210a43e688110f75247e67c85dd008600f41f38cdf18060efc48f50998666189a3acc8110eb1425e4a889530109425632885d30c92169431383330d8d424e0768084a12305b4042508f8daa2eac4fa8177211b317c845c6d502fd422626784b0830316f437b417f830200940bf508784f209dc04244f18b6e1b62241d07f09e111ee23d864d090542161a1833f08f1420e14582890765420614081791f0e13ac83fc7950f361f72834c69920d13fc63688ff08f8720643e1507d8fca1eda83dc16d044e41e607c8084a0ef1e6c3ca477d8efa41d640387f2a0e70dcc2bd5071905e1e2c378863d05d941be7d08820a0db05e42764fff8a7a3ffa835c66d0bce40ca834c133058d419e1b18564a0cb1f8c80b5063812e05f2373c5ef0dcd41862168416a0bf0e84042505d875a416e22484e8a0b31d5482bc70f00cd41563a9878590221e12829c0bb1bb51e263ef8788a0a31124245504f8aea16c2826c5f10c49412e38386ee9007182c31545c590061712824c6070df93fee35186fc8e031c044114707905e20cc383870110421f547fd90478b6e1b7a805c3ab0bd6402a822c2310bc5410e1ad83e2a083193c331847c8fa720c43e9501789da13ac2dd9016a07f01f404081c4a07b17fc37a47e3905e20cc383870110421f5481e47038e061f8a81ec4ed09d616dc31a86d8a07704440a1503989f63d6a25ac45108a600c2257c4b50caa12ba81bc6011f4940d61dc83b7006140ce36c876920631a3c2fc86f08ad714f42b5502f8a82183c1b986a50b0540b610f82190ab940ae2a0854503f51ffe38387ff0b891b8637085c5104220c43ff502989d21f6e38187daa04f17ac812d0210db2408e41087070fa620bc7c75021875a17fc31886350dde407e7cd84e8876b20943ea43b3876a0ecc018501d89da1bbc7cdcf9b0fa9406e016817c868b027c1a28119006140668018834a02f18ec37750158a86151401850138d221bba3d8c8070f6113de27b85f70dd5404633686daa01f19b436c500d889204cc246500b90661c043ea882f0e0e208436c863509d1402641a86f0a00f2084383882f0ddd1da67f6882e8e0b1c143b450058ace1d94801c8190fe140061168242900320042e24fff86c615aa7fec7f3100e1f127fdc4e90c6a1b727fcc28105d93fde12485c307e53fd61168ff385020bd27f8c4f50cfa1b927f7c7d31fdb20c44104767900e1d9a09ec0cf019a009403c813c9fd707e430881fc9fd301440fc86111f6d3f9e16c80670f0e1c3e402870e9fcb0cfc1bb425580a215bc12a81fa857b010410c81cb03cd0ace159864f05793f8e028821b04a207e27f0c72f103e1d42087c10f021a1992056c60b016602b42f880950466178a7efc5250c55123e24784950cc93f7601f816501093f6e2ba839b1f893f660e581e503c61a0c15b4fd7839607927eac05306820ec41ba4fd387f214842224fd188120d041ba4fcf9ec23f3c1bd837907fa0cfc1f14fcf872a0e5c1f14f6188123d827e2c0511f893f36085812e9f97003c000820f03b93f260858165025d3f1e40f876a9f8b07f401783789f87129424f86649f83014c1cd80849f7f0ba42cc81e69f7b0cb47544fbb8a821b4c35086649f7300f40564757903e1d5a7dbc21900a2072c0fe4fb584a21e9e028821b03fd1e3640e87a6835b0bd40d6878d104a1d2a7d9cfaf09da0bbc3e986371f631c1c41086e09f5f1e2c3c987070e0620843ed84eb09da18d42db86e09f5b02ec0d54fab8c8613ba7d4c6d10be619ec3734fa785ca0b9c0424fa58d261bda7d1c3a5010916d62da86e110421c1c3c5880905da170432245b58b6a16e432282ed101620643c74fa190621e2a7cfcf7f0de13e7624383f09f371c044194f9988420ea41e14f978f1a1e4c380870310661f6c37785bb09d93e5614182ba9f2714fc2ad4f918e7a20443924f8f8bfe0eb4377863b09d13e360ba8f6a9f170b8415b4f89873e1b127c3c17905e91ba636886e89f0b14fc1ad855e9f0705cc7bdcf7b0e0e208436e86310c6e3e0637982ef1eff20cc7bec8250f193dee3c5882f1ef30bbc31e86f29eef09fc1764f758da21b9a7b9c8210e0e20bc3794f718fa61f543838701104220cc7b7c6d90b661bba7b6c179045a13ac32182f48f731c8440e87b89ed70eac2764801904a20027b4c17905e13d9e418882e9ecb1a4c3794f638e0620e27b0c34106f93d7e1d4836307e1) (ReplayFast.packedGroup 6 0x133c3644b378c0217e459b46cf889e11fa282c6770a091b3636686470d9d2ad62718ab4a19b061c0c98d3a9d3b05840af86c89cdb18241d884189c733a746fe82951d5d38ce036802303cd365e6cb8d13031a36026d5cdab1c66069c7364db19ce238e40d38db0a197007c010817ca1931824216862aa18f182421c862aa18b18242d684330c49429617082b28f2b1e543cd90a4a17f14f42fe8697217d3ec67d887eca13f22fc4508897114e14f42fe869703e608b484f50bf83e6159a417c1511fcd1f9e01f8043217d1dce418882f206115363008693200d0a6629d87e70ee6153414c858505921b1a861c66d0bce1b6a46dc54111b5430676b8e0f052a3c5a85fc4db08f542f60c68c529eef182421a841a9beb08b47bb4d439cca350c0c68df491b7166c34e88daa17742cc0f690b984ce090a85bcdff1aa2063473a50b58c1210d431550b38b3641c630286269fdb11242754e6b8db63fb483847b5900e1ed26a4cd371a9206347354d37830e064c69b50b185da1e2e7d8878a892312443324f3f9dda158c79f4903807e01044814f9f9f3e3fe2857c28d0cc942a611682eca14b20ec818509f8ace254c17650058bae18aa677c7670f21250e2fe869703e64014123491f840a3292489c609086a189246dc6050af91fc634f84d30d891eee30582730c4d139629f84e48f671fc440c87b289cb19d42d2855a83af075c4a189130da613943dd842d1196236c468490385c20ae246dc5e7204a22ba3ddc59b11561eec46547eb899e12b23ddc03f00861b4c32d86490cda11fc26788d1117e22d41d5868f1ee2416a386c8070fd513960eb803d008617741f388ab007a010c272450589b611fa272ccf919be0efc60144278bf215920ecc8110e1a019a0ebc4e50c92194448f89430b5e174c46d862b12261414481890f0b3616142a3865d0cb2177c3548cf918fe038c21386c304f2021426b816102ce30e401b909f19de0e0c0ec827303d61eec3d381d6a143019c85081dc83b319b42f3853b05720adc0ec83070a9a1b6c3f4c7e91032209a84fcc39006e038c1bc802f067e337c1c482730f7731440238ccb02aa07ec65482c104123f9a213ccf90c9219444878c7f01c61aa4681838f02ae144c21387bb0f9b20443e684c889cb0fb448989430a0a236c48185d30c56247c36986510c9209e48438fa70d92135c27290a4a12f09440fd44c7a13e131a487cbd9121e1b227e3c7c90e73207439c4ab589ca0212487c1691569240e2e985e70bba0134029841712061b0c4878fc719f233bc1f78c1a9f8f196c02780530ca212cc4918d03090e33ba487c04f18a1240e2ee804d0ba6014c20b804f0da6240c628890f0582332a487c0511951240e4819025121d32d662882c11951236e4a1891f196a194432488db0d92188c7e38fa69ffb3ff439e4fc79a0632e432d86510bbe174c027804d00a2014c6288c1b1952099467784b3047e121c4714ce998b60484662c7cb0e5f207c3974cb5888610fc62547178e2e3f1c1364ca3957a0c2c5714c5b87161322625c4fb1a11305603380a5211e1c2a585c7cd1022256e3a981be91b7236c2218439099e1b4c85248db8d86188c2d784e1010a174c02685df00a209940278ccb1972314460d8ca9058208fc46d47f381fe04da282c9430b3616bc2c28913123e174c282862b1616194432486c90ba6177c369895b212e177436a87f3189609940fe802f004e00ac62d8185182a31e60b0813a989708ec32886490d92425c36986a901da0984042814509ae05ac0b08509198a32d46258c791946084c07082c104d60b643c2876c8fe7194432486c90ba6177c369895b0fe633a485484051a1d42a607680cc8fe714ec59d8b370bf21a3c37b8837100e1fcc26784e1166202148338439165d33a62e985df0da6256c0ff8ca9183608fc65c4c5ba12e10e404284d70a120de420e4c158da6196c328850b06ee30546258c5b096e33a40d38a83151e0d8c53c509789ca412e221808492b714ec026805112b6255c13285f90d1e23b448681f3212e159a585c9430d86174c282862b0b3616bc2c28913123e0b9c466853b0da6196c3288085088610e4854837b215e04c4585904b162542a68548131215f0b2436986d515c22c2c5678b130d260a042fc86f7058a42b641a877b90321dea854c6d30cb6194485450ab8ce2202e40c880b0c8942a625990a4a14f20443e650a38e9e1c8640e8720a13f1f347fec8110ea514162828ffca0971a3c2fc904b0965425e80c86f6a12b1a3c2fc841720970d7c37b90190ac93ff63288649065a1b224a9d0750f2114164a186230b3616bc2c289130a76247c36985dd0ba612e44a9895b17be412c68784cf09c22f5c2828085089203ac13a841716760d7c2fe869509123ff42b2508f903e1c5a4a9c9430c46166c2c289130a76247c2ee85d312a613848434bd982d62ad607a808492a701340298957082e17e434789290dee20dc40387f320ce133c49e49438ba6250c313494f8616226a4a1c6490ca20cb43634913923e196432885d30c92250c48985a50c4e18942ad86c70aba089c07c8043010a008c11382e103c5247e32885d30c9216b431283a30d89244e489891f0daa2c1c66c82e115b60c2c55a491581ee0212489c943123e194432486c70b5e16b466c8913129e0c2c58349138ba6)) (q (ReplayFast.packedGroup 6 0x1a941b9844f099612b28bec4ed22f71f6c8bcc8390de5419e2cc9066a2ef1a8430686fca2eb1124348866722e73dc427485b70b76401c36c517185c21b1a7b7c7011ece3dba7f5cf6709d216ec377476989721aba2c0c7690db515760e781e285cb1a742cc86c50d8e12e4172848906be15ec2c085c71fd6072c2ae516f867e0dd2886d11308424434415516d82e6447a322c7c70c8945ae30686a107320e9c2bd51698bce40928b3c44f08f145960e99163843e07e28b0c82b0db1457e08782a1025d457618786daa2b70d343cc8066a2b317cc33d86e4a2af20c420b45ab8fda204a2adc5ab0ab50d5e2fa83571f2545563ed8644a25717cc8955153812e031a8a8c67709be1b228a7c701102945362008f4a8dc30ea4370514b822245260af813aa28f00b41bb514589b61b128a1c4db0cee1b128a0c3ad08921fbc3fa83b520fa1f1c27783f5034e123289fc7710e2144f60b2812ea27744c42765139812e033a833c5f520cd44de087812ea26b3b2c76186ad1d613d8e388877104d53d767b18f5ca26713cc29c51319fde1b6a897c7390e1144b63408f92a25719ec7c9504388560ec42fa84f3208544a62fa904284e3025c064426f84e209bc04251138bd61b6284bc5f5212d17de2fb867d22252036210880ca23f08b488f5127862a3ea2892c5f31fe1448e33391218bd6442c7f786d8a23f0c3436d911da0de0bc288dc0ed019944662fb8f74a22f184c7fd51158bee444e27c86e4a22303dc0e2510f8926139a886c7030a29442e2249109875613a2883c6130a021bf2370c22d061a1b82882ce9903423982881c22103d5440633986c6a1ff0eb427450f1822604ea84dc1110275425e340906786b63e4a136c7110ee209b27ecc4bd0d5d3f4e11682f49f9f08840f14fbf834a3b227dec69b1f07184c37e40b781d6033200bc0b7002d10562ea84149ec73c8c3568f569ebf0cfc1bc480190021fba00bc0170e1134de18a8324853319c414c494384463efa418c04d21e102b601e80ac903f01047ec455b8a7e156a40ec53d12852066071909a902f1a54833481180a63f3a407c30d1f0520362fd8f5e900f0f247b147b78a7a1eda402c1951a6d1fce02387f2884f14f421347fd80a2425a09ec04f02791fee1d18fd28ff30cbc7de45698a7a15a22a5c53b0a95047e01b811e8acb14f42b241dd807207721a6c03b06990d3e01d834e815300d405440a5806a0292053c035014d04e60238138826f011c09b4135808e04d2091c037024502f602280bc8183011406040bf808a02fa0fac04903e9049601b8124824300dc090436780960d9a1b2c04b06c90da602583688acf14f42b3471390621c4a3f6c8310fd91e8e40287a28ec320143b0471b900a1c6a3f2c8050ff51dbe402876e8e4f201439347bd900a1ef23d6c8050f591eae40887f88f4320443d0475f90221d7a39ec8110e791cc640887308f3720443d5477f8f361dfa3bbc79b0eed1f1e3f287c68e9b1f943a647498fca1d222e2c8070b891e9640c88168eeb20643ba47998f321e923e8c7990fa11efe3cc87be8f5f1e643d747df8fbe1ff23b8c7df0ee11d6e3ef875a8f3f207c3cf4017903a005a3aec81d0eb91916407864490132034322471390121912033c71300cd1c4638880668e171c2c03347098e12019a412c17905de190c17885c30c7a16f437888330fab20943ea84ee8a9f14ec2a743f780a60fda86ec04d21b931e60278c78920719e44814e6d885a39b2864c5f12191075e36881d68dcf1b4437350498da641227fdc6d31ff5095610d82549fd308647f44feb80a23faa87ec0f11f7140b629f902c9fcb014c7f2503b809e40ea27bc6d109ed43ee2ff90129ec3014c7b04fd180a63f427ebc2191fad3f2601f8fc89fb7087c7ed4fcd807e3f3287cc0911f7107e602881f883f701440fd41fd80a207f2100c05104010de6029837886fb014c1be437780a60dda1bac05306e90dee029837a8dfb1b4c37e41ff80a207fa0f2c04103c902c601e80b0868f150c1a3412f807e04ba065c04d0195033e02680ce8b0715042c1413f809e04fa0a1c04f028505060278140819b013406640c7809a031a064c04d019102be01e80ae816700f4059413b809e04ea2aec53f0ab916062a085808aff15042bf457d8a8215f22bdc5410af5078e02081e283d701040f541e78082079a0f4c04103d10d76021835c860b1b54182455f8a7e157a375c6d10dd51b9636886e4a1c301348704e33808238ca272c5ed09c940ae028902aa1ef05e47d78f688dff0c7c0bf40178dfe005a87ac69b21e719dc36350f1818e0264877c09b0bc5208e41288230db543b63578815104a208c36c50eb9cf23a8c0d18db886870de42a183430cc943a6332811b1dbd439e2ed8237046a199422a84570061439675c8f2f0a263cca76fc5db1dbd33a60a9803b19d13b7e2ec80a12029390e76f8efd0582390a871c02d004a0eea7b1c3f90a3a11123dbc5f90acd1bde2ff83f30dee3d8c3db50e181da0fec86e43f787ee0d041bb50df8c96194c36250dd8136032286dc04d00a2099286cc6750b4a1b12839c69f0c1215042cd9072a1af014c2574f898bfa1a3c37b4f45875210841f949518cee25425e9c68f0d222f4a79fcf3f1e89156e33a8f890ab5435673f81891ab1434e70481871d09434634f8677219f) (ReplayFast.packedGroup 6 0x1f434284aaa09f087c827494d8d5a15244a652e98f461f3a47bc2950a9223da96fc13f005a04542bc8378895701246dc804b1b9e306c60c84ab03fa00ac0e9883f894604fa255cdd5009236e40258dcf009e306c60c85750af24b7c6ee81150d5a04fc41f836d0109128e25184ab0cc94b9e2538ddaa5cb1d4c0de4fc5810201fc7e252e3843a07f2970c10902b604fa96fc5750af21b122bbc0491b72012c6e78c1b183214442898dd11bb60e5c1fe923f094e3f441bd802d005e15d42bb813f00fe01e40fc84450be2189c12592cca5bb056c0af8d85052a371296dc1cb03c512262248488962f19bc3368b16a5b3160c8b1857aa5af157c1128f92a5ab059c7e652d38be210fc968c0ef07d14b3e0749152a59b188430d85e2a59718b419b86cca5933e9c04285af0d994b1e2658536a58b133c8e352c38c0a166c31252c18a821a948f552bf88fe0f7423e51df8bde0c5c8ef51eb889e47aa8b9c691089245ca898d131221516062c086eea567112495952bd862a4aee33e86e68c5f421c316c62f0b8e18b295cc5f1087a189240bc53d102d4ade18f8508a56b19cc37352b38db23fbc87f52b18d1612f4876514fa29e1aba957c37323d24aac25b858318f2087c01581f8a55b057c0a047ed8fda2082955c3730d4a12b24adc1d912b54aa6332810f050644f2953c3a907e14a9633e8f74a22b19dc88a4f858d023e12951c0dd04d202943b5d08f0ed516ae35785ab0ac90bb637885bd05d94a862f78ff0a53f165c302862489ab135429b529d8c0e3fea94dc50122ed3ef62808fbca53308940f55297a27a1b2294ac3a106b94a4e18c86e887830eac1e0529186b61392947c67d0dd1460e331927b23060c12946c657056946fe3e191bea51719bc18586da8eff42fc0f987f70efe0b1a944c0f70a5a0712943c29503b94a160af86c10d7604fc08ac11502261992941c08f01ce3ee23d7c015001a0fbc05f83650e571ebc39552818056463293fc0ff02450fae2e385d507cd0f961f585cd07c949f61f083cf0bc549ee1448235060949e608f82d70e6b1e2439a527787020cf40909257069949d60af821d05d11d763ae81f50476031a939c55107a60d72938c57109320de230ec02b004e060a30bc61d0c2e178a937c193024149b6080818702412c2e032806100ba2c2c261526b8d860e9c2d8926b0abd49361d085f1249949ae36192698bda16c2933c5270c5549963d7874288370cf41a64415882a106a931c5131ead1c7e1a687990e3d498603f84e6a4bf01e4273525d826a004c0fa525b87360dea92cc6470caa11f292bc7990e6d49560b584e6a4a7044463c525187960f642f1446b841e00e4023814b20ad116e22d846b0cc9493e01480ae901341d4404524d8aa20d72925c1170cc9492607f81208eb7073c0f3471d843207e2031c06300be01940ee875b0e6a1c74923c11f001a0292922c49b027d490e36182e8a48304040c68120a47f0ff42538374a47b0244057523b813a05f291cc11f242204da91bc089018148d604780e7019148ce3788f7f9efe0bb2918c22103cd417e021905ea45f415c033873f0f5e04e400a836489131a2c25e8488a45b1a1425a847e8fd31fa42a54ea581ae0354752522b811a02fa914c0e301b2369a913c73d0269165638887df0b29489632b86630961091611682449ebf0e547af52238f4a20d2910c1c903b9487e0bb911ea43b1a4c8e8521b842609b290cc0ef0165485e0ae8140a42b0cbc78b521381d20332908c72f0e75483e048817ca41b039c059520b8c021bc214dc775053548262e78304a40f199c36e52058e361cca901c3ab078947fe82b91fea4031a2437951ff8f9e13128fec6910de547ee2f586dea3f3044409f51f78c7616ec27451f584fa0b128f9c83910561bd437985b323e318c436c51ef845a3da28f6c68923a147ae3428664a3cb1f743ed9077107247928f4c60f0d4a0dcc2bd51e79efa3e1a8f2c6f50de616f431e82f4a3c70c2c6fa51e18c021bd28efc67f1ee9477633f83191ee9476e1168f86a3b308b43ee90771f0d451634d9144a3af3f0c20b43f5875a180c1fa42fb85f619928eac3ab20d9474e81a85e2a3a33dcc36c51a1861a05dc8d050f1899e19dc227869f21a212c433282e721e11a0e3418f92a39f16fc27451cd811e00c28e5c1b11ce50b9633a82e4a3931a7433c51c78d3e19e28aec66f22b9471622784b2a38717fc7d251c18d3619e2898c5eb226119e633c82e10d9146fe0998363091946f67b89064a377056c09d51b985060c127c4cf89203242fa8dbc6a50af91df634b81f3217e1df416151b58a7a1a5c40551b38fc61bca8d8c28102f20bd42e1906ca35f0c3c33786dca35b02ec3018244a34f05e414091a6a3571e5c398811e8e271c4c4105059a0b206e28cec177061a4672834c28120d1191619f847e89171914245507fa0fe13b28d4c6672225469e84084eb0b8245527c5c6791f154696099869920a10fce1d680bb0c060fca8d1c28105dd46867d782eea33f05840a0519d9f5e3fd28cdc449045a42028ccc21d03fd465e03d807f038946560b49193838a01ec174519182e60bba8c7c283056d396617c817e9ba739640d28dd2a31b057409d518b8e5e1c2a8c4c6150bc5461e1418664a01f179c80751858132033a8c1c237096946060498fb8a2ff))) (q (q (ReplayFast.packedGroup 6 0xa1401853b58926141a9d9c02f03c91c760e5871ca76310140768444a75f18241d893ad8be2178a1e0c5eb078124560ae8914a6e34dc41a651878daa461a9d5c5f1076239b49d4c24f274f03ac4184713a2ba09f438953a58c9a195436453a3872e0dda7c8d339020e3e429d0c7210e7202fc0068134a4bf01f492f539f96e614045bd539d89fe1404538539b85060c4c7c5454f90521c342a75395a72a06aa9ccc15d21354e5e0748270a72b1d3441c5393890e3caa9c8c30905dd4e3e07790f8a0bf17c4114862320be0f8a1f2cfb907c94e36302857aa60703fc9815249828e49229c5d2c1025d04fe253813ea4970464925538981124e227c2c5f51f094e2606980a6a70f00ec1c49056a70b0e64042534982924d229c1c39708020dd29c0c40f246933160908cc509894dfe28f92b702fd4c160799304a6fb101407680c8a6f7022c9b0522d804a008400d802b24594de614781229f233e4409a53778aae16c29bac56103f94dce0128fb8a6e34ba4261524382da490a9b7c57503f906f67fe81bca6db06349af536b87360de265eccbd0371131e26381bea6d303bc0575367823e4d967f081b8a6c703bc7dc536181be0efc053535f8116029a9aec22b01094d6e06683210a194d6609a82d9263b1e243a05303828e4c749815357877e49da9aac08901a602fa9a9c5a50bda189a9a8c751037d4d3e1128fc0a69b006c0108084a697006400f8084855f0abc14f86648e6b1cd40925349808e068482c5347825e19dc08753458d3e1a741bc5343845616c2936c14f24d94d061558fc8a67f024c04a85e2a66b125c99a533d8aae0d7296dc21925b54cee0d3823f01794ce60d3922aa62700dc9895337806e054c1c79312a66b05848fc5333807a03bc04243fb87f6101c2f1533187020cf41b2834d0f3e1ea288bc503222d096e2f68912849f093c12d85e2a65f121c09b532d81e60f2c04a80aea657040414a811ea653147c0e245558aaa0af2993c161092e04fa388c7110f120b5a992c121198a130a86ec40b21b94c8e2078374a643103c138531f889e133c33b847ea63b484409040058f5a415c00283648fcb03843f2531b83763f840905319872a103c8b74fa381f23e8a065c25303f6009c065530f80760e2c82b4d1f811a02f2402c8051a3e062c6924cbba61e065c0c58be6989b121c6264c239846321465d8297184d4c5e1498151023d4c560a3930381fe04d248fd303123e3242989d0570e660482988c0e7011e031a987cc5503122fca3c3d0570d5a1e1c16d530d81160292918c53f0a8a48c2985c0e501ae3042984c4f906b9308e9848c290522308a984c293052a321a983c0ed011e4c161eb80aea60708441058c80a14300ec01c8c88839307248505301a60206540c58c1ea60330a40c38c54a5fb4bf438552ff81b6038c5fb524783b21c2c38c872f248d4bf63978124a5eb4bd45f9819318514bd60ca92f4a5f7007c03480ae8e1f0ab438752f98c963dd297bc08f01954bd60cb8be4a09f0e6482752f3830e04046744c17847e305a7e3c7490f2532fe09b8fc7098501560ad8054997b1d3c39c81348e1f14fc2a2870e97e332fc65e83bf17e14bc601280ae98db152463652ef829204da976c0e104d94bae05792e7804a04ba972c6530cbe15042a184b309620ff41bb52df9a2234043568cc8a5bb0bcc96ac5c309dd4a1629f8545044a079a93ac40524691f7e3ef8710a09f15042a1849306f13f166808cf70a2631f26e7c3d118930e741ae494d858230f22bcc03f0af123e65fd8193186120fe63a8bfb0326062461892d518b11f960ec92e48f9f03cc222470f8446079a2c8cce719fa121c62445798216024480a45778fba41dc17744ab875a13b2251c6890de1116e1cd904e8013011c0048d9480b31c3c26140099836306402580491b9e36e425185750af2116c00486c50d8e126c94240099832306c0248db90096373c251857908b6045400492451ba900262558547001201246dc92751b8a306460d804b1b9e128c2bc845b022a15d46ee856100b2015c35685910fca1f3c41f8577027d12ae00480491b7249d46e28c191836012c6e784a30af2116c08a85751bba0af46db84ab1baa1ab447c92dd052a04bc6c248f783a60a32255c0491b72306460d804b1b9e128c2bc845b022a491222dc04b1b9e01246dc84a30aea37742bc80091836306432786770d0249d415e8dc51b6e25346ea845b08de373447b8d84894701246dc804b1b9e306c60c84ab03fa00ac0e992df09463f1409f52df8096373c0248db9095607f401592451baa3edc6db80090cee1a0493a8dc5129a37741cd85b0929b1a0433b894d0d5a373447c8477052a3612922c161248912ae0248db91f6e36dc0258dcf010601fc2558dd509360de4016813e895701246dc821d1b8a087c6ee807f001212e435686cd11f20a546c28055821204ba004c04b1b9e4b9c0248db90096373c00484ab02be05847e28dc51baa15d43568ddc80130a3c0048055095604b42bb8d850f961cbc09144ab89561a140248db90096373c60d8c1925bd15de02a805902ba05846da8dd50aee132241fc04b1b9e015402c8485093613146ea44ab8956012c6e78399072a0204342847f089e114c09f44ab81021a140258dcf1836306408484ab1b8a0a8441f44ab8096373c1cc80830102) (ReplayFast.packedGroup 6 0x1a949e752d5867e0d727cbcf7d076a4b522c0c73124910bb634682ed0b020a047cb898ea943182420b549b81b64162953c421254d16062c0830d0d1a51068d9817912b93dbe3029440939f17ac2f389ce902720547b788128ed31a0484b835b0b0a1da423c51d38c12474a65fc14d197d50ae342847908fa0d54a4d539182ee4e429edc5eb2855407633593da85db0bb495d4f9782ee3e5c80e549f873e1202a24d44928c5407617a85bd0b864072a4ec22b0c59526e0968084a9330d24240547b875a4f42176c3070b020bb47b288331efa0c1ca3d898ea91710f4a45549789621a947f254958c160992a49c4cb0a65160634686670b013e0626592aa85db0c1c18c82ed0cd63e02176c319060e0a0434682ed0f4a3e049ed85851ff20a04919897902ee3e5ca3d4f818d1a0a044bd81771f014f3e1b984b6a09b18248264ff98bde1eea2c0c281279e1b6c7fc8580a923523419c548f86122c62a46c07b00f20ba2a45c5f1100552260c88d50a90f3f8c19c5485887a18b2404c6050afd15ee29e8809217d0db62ce86a50c0a0db42bd548384e60c92a40c0bb07e947d616791f48b034f3c2c04ff9904216f47d08ff8a8ff08b4a3ec5e7216151ee0bb91a2a8f318249d554778226050aa32c60528c951d61138fdc86df0dbc1a3547382d2071214dc29b104d51c60f9878f0ef60b0a826c42d209951be08a814292a73fd44a990bea8cb17b4a32546d874a111296ad2d505e9473e413882110161f4c8e7546b843e07fa8a0c28102f24502809c6011f373fb47cd9012a8d309cc864536981224da2401c27310053f1e7e3819ca46718041169232a8cf02740bd541782f2505c8ed54658b2e189aa12c3ad28493e4e2f68f92a8c717fc37747ff8a7a1ffa88ed11d0db9518618686dca8bf05e47d791ee8197086c065545d81d20322a2dcf331e7a1ab478b5459a6ee515e9ff862aa8ab1a8c33254538bde1b92151c2a30cc95146020803f0575513e1b986a50c1e4b62a26c59723d1512e304842d0c5150c62169431287d51267cd90fe85db1e3c41a82eca88f182c82253aba7564322a22cdd5034a396aa21cec71c32064c6bb42fd85fa178aa20c5970c5150fe2f8842d281d50f6216943b87620f9a897d12f026d502e04e940a9a67066469954398c1a15eaa1bc41f082950d602180410abd50ce03480308eef1ddc4165431a506105aa17d33f016150b634e857aa8570ea42e25429834e375aa13c76f0e7d1b862f586030dc1509630185c48ec30144029858283eb07d43b0873ea847072c0fd54158a7a5052a10c07925e142be016802f215d507e40d9075102d507629e85fb0b891ffe2fd87fea5bb1f4c7d092dca837185420954198fa613baa0bd1410f1e13bc2df880aa82b1a5440554138c1a1a842be51418fae1f7440590770b820bd27b4c3632282205a241c1790756120c7b4540d80525032a08c42b281f0ec41f4540d805a0612a05d24b03090f161d483c4a81303c405754079c1635840c98eb4a80b066475a43df9c9e06946e443cd879a0f7c2f15403875613baa00d33f015d4ffe07880b2a7fb371c75a81a51c99406e014901aa7f74cfc87e437180a60dc401853f981e643e27a3c3631e8d455e2eb85db0bc2455a9fbc02901914fd62fd8363228215aa9f9c55f25ae078a80fd0130892407a9f8c09101614a36323928ca7df44e406793ed81320c129f5d2ad0282056c15b53e982f246ca9f3c17520c94f969ef927aa7c7161c85f50bba176236a9f0c39b06e94e5630080bb272a1bc29efc027005605f289dc3ab22754f761d593d0a0971104825528ba51641bc8f153db859e1a3435850958a7a4252917c385245d4dc61c59370a637053c98d4cc582a63312002c04b000949e60a89278a1cf1b54873434380a60d0a4a1c04112853e7e3498f9ea5d30e1497442d982b20b629e0c39327813e460d38f90a677023499d47af81b21eba8ddc109237549ae115926a8eff1a5c3bf481f8432207a9eac60d27a94eee0a893ba922b013c48a532b82a24caa054c0dd01514cbe0a6932e819703ac065526f829e49ba944c1632511106e1c2841aa7b3053493f5287841e4a1a23bc22508ed4f5e202911aa78708949e15273874a49ca1ffc39b07fd48b6095922ca48708ac921533d87424cf29b7c21f26dd48861029220902f17ec40b5271874e49c294fc5ed253d48fe1cb923ea46f034c91b52f784420792752c0d91d4948a60729228a0cf19d483347b78d1e1eda3f9c1470fe5109e34784268ffb086c3fe4009808a00228b7c0e725ed172e1ca916e87ef0e5c1fb41d78b96075a7f4c1cb1fd13f961ca8fe49faf01047eb53d58d424b629dbc287276d4c960a99324a7a71a6c82443578b4e0d5a9e8c17709d94f3e2d985b924654f361eb862aa123089c848524fa49e0d72974c14d067a121c1a792e909894dde07980b286f70e5c1fe837a88ef0e849bb446388c611dc33242d98d5a0b62917c04b090e48bc00280030e7e04e29e5c047029a0762341c1e30d0607929e4c4f30a1509c6076840504e14f1e2e68418a78b185420b53c38aae079a9e0c217277f05640ec400b80761e840ec800b06994ef607890f88f7303ac8a944258f72109220ec5d70bc210729ddc29502494ee607983d724793e8e1148fa2813b027c04e85e287ff15b41ff8376a76f)) (q (ReplayFast.packedGroup 6 0x105c9cc86530cbe14fc2a1864b2b260d74acb84b308fa147c28355978bb21724232852302d60fa4acac0ef0389243e07a86530c9608a4644890f00d6071419b94dcab27197c325807d01020e7c994847caaa3197c29f85430c960e84aa85591a37612caac7c1632221563666e84731a0d562e329865f239b013c02984b2927f01348e6454f8a9e24faac4c1670746139aac2c5c92b09561e1708fccab0b192c372558381e60f5c05955198a82150ca8c502b81d20712129c21b04a640aaac0c08b01ba0292abfc25722a5023e04790fcaae717442e487fd2ae555f610f953aa15b42b4163557b859e2b7a602d57b0342068c602494d929a31a2ab9d5730c4d55ee61e81a7181155e64e3817514c155de0bc817712ed55d60c3829aaae715042a2821f03f955c629f85450c964bdc15a4ca399462c4a4a6c94d18c54be62e492f8aadf19b42f38faaaadb55b46374dcf8a7e150c6e7556d98c6158c63d5569aad234422a7c5e70cda153c807556b8a8215149714cdb99b615246455569994e158c67655679a2233742a48c92a5e344f427992f0a5e730dc9798c5caacb08ac329864b121e553aab1c5d10b920cb43155561861a2b8aaafc0f12abb4d2c7dc555b871e10a2aacc3a7191142f685e95578326062460f5555845654ea644c2291efd2fae6468beb077e3222aa9c5d90a7e17242a1930907d20d72aa8d2bf06b9553e2e885c90c5533365f98ccd077e3342a19c5450a8601c4a194c3b847e318a603cc3b180e0694629554d843e07ea85ed0bd1841552e1c193129907083c1098c828ffb15042a287fcaa9317442e48626aa8f194c32586c8aa8b0f541ae4c9b9902152464d554389e60d72636cc6d18c1550601c820f12b554fe6498cc9052a30daa9ec21f205549be29f854525ed3296006926e982f305c652553b874a3dfaa9cc5cf0bae189aa9bc0db029e064c0dc5535899a12ca849c3a32125546ea8d8832aa673b1c7aa85131e9d4f1e2e393c685370a6c36d5531899e1b12406c80d0f66205aa97c5ad0b5e0212a96cf511e960fbc6ed552b80d601bc9e984e70d46113c25b50618c12014c02683b120c154a62ff84a2aa4f0ca431555258c1a1a843b055238c1217341fc8624a85b0e641d18412a69f166ca164777861e46bc3bb829ca48b01049a7449b8732491424d9521805a0dd2a8fc21d03f112de0278053096d547685f8adca70b121c730436f80a64e121a8c3b106a20dba0d6c28103594e4613f9390848f05d42554241848e16f41204cef8bfa33ba735c6011cd5546e1da84aaa80720843e99402aa330e5c1bc4fff8d2a3ffaa38c69728e11e2e3c582f2a7c30dd42c145b58c7e18cc31c86410b69404611682f09eff150429f85b09cd739ac80886371efd404637886311cd515f62f490108683160c2be834127c133bea5281f319de090aa8bc22b05d15456342871d03f2087415a5513844a0792a88ce51034a372a723cdc1034a391a80bc7d31ece405a7ffc5fb1ffd50962f5915ca0df1a14020803f05713eb66e28e4b034a3ac27d5c30d21611d2e83790c2884705e41d694250f221f647d591da836705e41d6874b03661e443ec9510836706cc05d8603045a1d9c3da91ad04920fcc103842325d91d2e0bc83ad1f5a1d2c1da8f7d2a2313bc3218fd28b571a2c1b185fb0b553f663458fd8aa1f181496c550d839a08e23f4c5e70fd2403aa85c31302fd54261e48624a79b175c2f8809321fa4f32a83c09321f954161898324aa070c4c18255018c4a189c07c8444a9ff07e416e9486a9fb4cfc7dc45ab8b0e16aaa7dc60908253fae3e98feaa9f30cb431654f7863a288a82ac155037e415416b54f585da26daa79c2ed149d53c618e8978a9df1a444f454ed9e02371c11f8ee8a9d703c491e54e98b0616c2a12c22d2849539e1868fb2a9cb1f6c41c91c31705122e14081330d32122a0d6c13303593da634a8f68a6cf04040a793669edb1f4c7d08f6ca55f183c95754e38c3e178aa70c5f1288d537e2f88ae8a9bb136ca6dc6770d911f7e33a86070d36156a2c9c7df0b2553663098412a9af0e641bc51f38df2199283dcf6304260854358463ba01647cc37987db0c7644222adc5ed0b4a4d4c86c855b0c4a41ec36354d5899e141a8b0c66723791f8e3f1906523661bd43ed86310b664582a69c09703094d761d2935ca9a30eac80f54378a2a0d7ca1b54cf80563f3a844c44f2111497610d81d1049607e20e4c20503911d7e39e875f24b953360a0813b0d3e0452a65c6730dc953260b18fcca98f1ccc09154c5876210b41f154c381624fc411b8304a983009403c812ea2ab442c2249154a97f12f4886518984624622a5ec38b071e0f02a5dc7930fb64f723eec5f10fb952e607f9312a88f1b54a2354058326501216cc21705b14cee06b933a8f5f0e0c3d7517f89fa45fa7b7c5ed1edd50f62f8943ca28b19dc8a251dd8bde4772389c66f0e2552de2f88626a96b165c84b54b3829e4c4aa38c28128e25292a58c647209152be1d18444a95b08b44bc54398d4250e23eec43d0c5517063eb87dd101641dc2e082f2a9570c2c4bd543584420ce2949c3b520b519fe33f929285eb0a040d082f48be717cca1a5461861a5184a54d06f2949464614091908fdb403c3f693e2a94f1c1412454a5850242a2a51c4ff253948e607f9238a79f) (ReplayFast.packedGroup 6 0xe7e0779598843b568c0ecccdd1b9e341a0a9d2351831030619b954e80c333745f980c1043a337403081d902a611cc236854107da3f94ac985c90bb214fc2a1835d07d21744aa8862483b30e84ad141538a820fb47f295930cbe192c1cf847d0a3e194c29f8543207e465c1ae92bf0a0e142c259832b02ba071406880f50dfe151429f81e50a820fb47f281fd02a60fbc62b8c9f195e2fdc04681c9840e08fc9514153808a2fd46718c2b193a322c0ec8ccf006a0e3c0a9829703910e7e2a083ed1fca564c29f8543073e565c1ae471593320bb44cd406199ba018432f8dcf0c9611f407b8bec8b03051c91c44ad9846213a030ccdd2a8a15041f68fe5016a010c0b18061009e04242568ede80c33374236853f0a860e741ae83bd2a8a15041f68fe50ca6197c25980610e324e242c08bfe80c33374236854107da3f941ce954500861c540304723aad224ca030cce717fe018467e471588da15047f2865f0ca612cc2c0c5250a0d1486292958e80c3034c01a90a7008a0e1403093cb277e0cbc620406182c603dc29f854504060214028806103ca247a030c06104060e1429f85410b621aa4a1584c4843b15041f68fe50ca6197c29f854318de0fbc6388c77073a373caa2835d17d20ef401a80d327121c6439890a7043a11b46398385237630f42598487279605344f38203098a162c3548f7f18f5087632f864b184211f49248521187a125c28340c197e63374060821d18de1c5429f8543072a0d742a08f5f1fca02d42e885d90832129c61e858107ba31d22c0c3bd0bb217245f483e9271211cc38c858118411c5663785411fca0ff463b421d99ba14fc2a1821d073a373c07b872306b9087605a8cdd008617442ec853f0a82568c1d0821d00a63f947af841909fa465c2d8956521a1087605a85d10bb214fc20b89db0bb2174405a84170a7e3374ad183a10086194c2a08859043a16c4ab2895119ba0e8442c85852666554cad0421d816a17442ed8229043e32b464e8265047e264a0fdc71b0149076605a85d10bb2197c29f85410a86192c6708fe5072a3d7c20c835d209e129c1de8c4303b230b495f924917ee1ccc38d938883b317442ec85411fca10647af853f0a860e541ae84fd0b9211cc9688c9881832fcc66e8c3303b2030467b81fb066232da0fdc7710a7e150c1ce835d077a4e2438a8721246e08ec38c8731211e034c01a8045016a15042a2823f121e305c0fd821d0432080c6638c91277e4eec67f846d1869243e07b8dcf06be197c3258387042a1c2c487811d08fa2fb62968c98921f551402185410a8a2fb4487804f1dbe04241008c24921f243c236839d25ca14fc2a1835d2a8a03dc6e785c919325044292943297db051429f8543073a0d74aa280f71b9e172484d890f08da3264a0885252b19243e2a08545184a30740fd821d0296309a256d1f901ee194c32f846d095a14940e24729828e52e2060c35f0182034c06b890f2a8a188c5f740c18a7e150c1d0835d077a0d7c060871927121ca4487c53f0a860e841ae80b50ba2176420b8bf707ba4d3442c93330452087c60f8caf047e327a3b8d545180103062a1853f07420d741af80b5192e243c0608089183e1ca66e780f70e4710f464c40c1816a0d7c4878c970a7e150c1d0835d077a030439487230ee2423c0538c1f2a8a2fbc1359573040e2fb264cd34d0389307e29f854307420d742e885d90bb6105c5fb83dd10b24d344c98c1f2665243e1d08043121d325e1d08043047654f464b8c9f047e243c6574c97847654f4aa28623192e00d45f6823f17dd325e65880f7047654f40228c97065e326410993bf194214b4acc4cb181ee14fc2a183a106ba011411f843d0c4632c41978caa996308249df959919614efe1c293be83b314fc2a18c71073a373caa2835d17d20ef401a808901a6029c38c87150e42030411d81d92a7a318c11f862318c90766398879b008a31ec1c393c118e611b46109249187a56946348151042e0762ad2d56b18f60e1c1af956d06d2121495653c1870e011432f864b09724f0423e8c690e1e318410893cb237630f2ad0c7e913c130ce5f98c32ab1b194c32f84ad23f250ce2c889d898670d7c2ec85d1016a107c20b89829853197c29f85430c960d741cf847c983f087c1324bf399ba56345f98c1f18ea14fc2a183dd06ba01f40594c1f97d242f42398c7497e7563466e95a11a0e11cc66e80b51a0e307c2ec85db0142010c329865f0cc219643258c290a3e2fcc08d90e9286601ac0e24bf3816a341c5f99216985330cc0c68bfe97e7569423280430ca6197cac584b31dbe04241958c29031e06345f94c2997ca064461455a59b9e010c2e885d90cbe19842a080531fca3d7c76f841908e6129c08d4c1f97ce33746838473183e06641958c54ab4717442e48624a69b010c32f853f0a86020403f806b00f205ac9a6835cab43337407795a11a0d50ae2438c4ea69b50ac9a6555181de010c2e885c90742554448781631fbe07129a6c65f0c960d5423e8163269a04baad0c3dd0165567e2e885c9191218aaaa2c53f0a860e74aa2558dab1a3432ac9ccf507de339a3f4c66d0fd147e60ae91f8ab1b563466e865f0c96564c6e7847d18ea5676290959b81ee56660b581c4ab27563466e853f0a82150c63e95931fca0e541ae83312191564e05a85d10bb2)))) (q (q (q (ReplayFast.packedGroup 6 0x3bf2019d2bb063200ca03bc27f108100f61168cee80670c1c4a292a10fce01c401f803d0036006400e8075063e00cc339869b108e0c9c194832b018e05ec36486c703f20a342c2807710ee236447a848b11e101de45380750fce00740fc801900e2031c95085f300e600fc01e8077036623944a08889091706c40b98d971cce08fc73241b384fe12e44a286d10fce14ec338909f114221c42a091771f76123c223848b116900ce183889b128a0c7c2fb8033114e20f413f81b3115520f63f3822d112d06ce0bb94bb05e500ce4a285f7063e4a842f987e700662134431883d10d2217c42988510a7619c413f884110b6445c0d9885690831a2c8aa41b3836621024a2c31711a124e60f98ffe925f17bc303862692231a147ca431792220c5c95d88ca862f244418b88ca917f5424a804317862e17bc183892f0c02226c18a88a7045a09fc6fa92330f221a243478767118a42ec45f4317860e24bc3008317114e08b47cf88a0925f1f9c44b491ba00e444a488cc770fce225c48d88bb1136244486188211ece40dc450491b98ee246a490c605269d246e3f3891b060e24146168897045a39aa48dc03f00820acc45082e11235247601f8041060e42944a7491b8d0a00fc02088c505da24147ca88a6920b0c4c453490184fa31b247fc68522e122be2f794ca90db19b489847e78fce22bc02184e511751ca602387288fcf23fc3f3886c90fb1a742cd86c48fcf22bc63d803f00864c7c3f3850509e613d432a900f127224841d5901f0bf225542cd914290db23fc4508043115e00fc98f8c7b10da24bc80789490bee24741d5901f0bf224144a2486d920220cc41c83b50e06403c43688af0bee010c01f931f10fa214c885885a90fb010c457803f263e246c33b803d02ea21f423f84b90a2e22460c481871a5521f6223910910f921b602188af007e4c7c49c83b5089213ac4368175112124162cd8ff892033d9463d48ff91fe31ec3498f7291ff22bc021803f263e20847b387d318f600f448290fb120250f488588fe92b3236c45f4911861e211a457c8c512b222bc47f8c7b05da0c74488495998f62314344917b108e0eac276817510e1252e1b985b0924b31dc45d48af98f617dc0208f85007a010ca1e88af129625648b48924915f17dc01e8043287a232c0208f85185a199c36c88211ece54a44574c7b8642234263bc04100861a04637c5ed0abd31b629d90aa98af121c9984c4d8bd644ea622c1a71c751bf628d86fc852f00fc0208df71d360a5c7554c438cc611fa620c64f08fd30d60bc83ab1f65246e27584ed08920eac48d4c3382f215de2bb84ea985f34946fc81891bd930b62f388ba8cf7199c95845f38cf617ca615c39525a909a611f826898530e447b14c2580f601fc9738fb8982703649c34c118342052465e4c0b9ffa06e25e8c45d08de19922bdd4f513fd017e34b857a80b7017c02d928326ee0f5c5e8833118212f4665980d71825017e02d805f00c20d242ec85c907c6483467980d91825017e02f8c1101a201841a4865f0c9611fc5bec16b129b14a40e2405f9822016c068894d26e6058c330853f0a8a192c02f812f16fa4bdc19a82b4929b304402d894d00be0cdc5bed30b18160364657494d80b603449b9493f87fa308a02fc03d0a8a150c49f405b9802016c614805f01ba27bc63280d117f21b2e03083490cbe192c23f405f80be30a45ff95191802034c4f780d100c20d2429f85410c461b2c3fe8337187a30246398c7b2ada31bc2438bd104ae31b48a9870f217a279a365c05f185227bc4a687fd0ca6188c32586cb17fe546493792df0a7e15045be8b7f16ee3094487494d8ffa0cc44a64bff8ca6197c5ff84b280bf017c6004c2980b60344acc8c10983317442e4952f0c4d30464f78c7c80b730044f7805b00be14b42938c7480bf037c67b405b9802037c329865f00b612cc25884fd184633da02dcc0113de304460c805f00b630f42958c4680bf31cc2958cfa80b7144406e80d313de016c02f8061185230246328c6f0c46094c19e84872ada0d9c3c687c9098530a62958d069833300406f89ef18e233cc28f8cf49823300406980df0a82150ca8c837d1822103c67a4bff872e4b925fcc16303892f8e0b1932893df2fe406d89ef01aa2f8c97f825727ae2ffa5fcc0d517f23062612c0610692336c2b18c9a984715042a193a297f3023c4f74bf784ae031a4f8c33d06c907d60fa813493df038465b406199ba01842328d069033423c3978c248fd3036c936920518451bfe1c19056843b0494397935080c3018466e853f0a86341c6e7821d07420d7423983bd07ba27bc11486ff17ee2064617819317f11bfe66e8d071b9e08741d0853f00c206bc7e2854326121bfc2c287e893df33746838dcf2a9d1fa64f787e913e12fde5fb81931859309e075957e984b32940534c2383124d7a60fc18702024c4a60ed5471efd305e62c8187186120667bf86a910312fd60d0815297e7055c0a48c4497df121c02c4bed8096012464e491f82aa3302487ccff189a33aa0a9c107197d0186030815318f9213e1158fdc83b30ac4942415399ba194c2e885c90c96054c0ec95a30742567c36483370c551dc628f8d0c8dff14fc2a183a12a85054e0a9839f8a5a566a0a9c46508da30a42e885d90b9215041f4839f0a46132c7af841302a5) (ReplayFast.packedGroup 6 0x1bd441c882b0b6622548f886f2912b20e48188b8090df2de48398b72908b2b740bb898a8c7b1a742cd90b3066644020c0c57705e218f40c047c582ee1f1210cc21928451dde2f7862a8eeb19f423f45738ae63eda3a3c353025600c23a2c12f0056078a14ec02f096a0d1a0cec19d053a0c4c4648039006e211444c866f113e09f43bb429d917a067418388c9108a229414e88cf0642225446c886e853b0a742fc8f9f113d0a762dc822d0dbe225441083211ece40c4467419d86320c5418388a5108a226401a8037053a1d1c0bb819c853b09fc01c80370eea1d1414e4cfd8cee136c34d86c899f734c46b884871ad533d6048817a92b3256440b4cef8b4a096a675c66f22611f9e269869f21b113562f684fd086a244c85a85a70fce13546484ce78d860ce2670c64305e51d1631b8635006a00dc0bb819d25ba1d1246cc035006e05cc7e388d8878b00d401d83c499bb00d401d85eb2405336e085817a98330a4c93c401980323062663c0192125330600c9564997b0064a97436f80320dba3efc0190fbd156e00c855a8c5f00643174cb38032474a1b8c01906e132c600c904a922b006448a4caf80324eda656c0191f45329600c92c8993b00648c1426f803209ba64dc01921cd326600c90e8992f006476f434580320d1255ac0191569324600c90869917006481a43b380320eca25ac019096931ee00c9014983b00647e04031803200c2042c01901092fbe0a68bee98271a14195832f183a042c609817c93e307cc4f84c13865e0cc41958c12985b2b5457a830d1305304e0138c2d18f6304c3664c7b88da4a242728c77aa2618b2616c2b5050605fa60ecf8b0566195c14286c718271694a894c11813e0eea5fbc65f29320182334c5e70cd240ca5ecc6d328a927c67ff8959a03243ea4aac1ff2332087c366494f8cbe195432d864d28dd252600c83a320f104d60a58134928b05dca7346ff80961bfa426c16b1099206606d88189283041c608492580964efa2d5c6690b55239630488e491bb177c46e491d8daa462248cc0451825245e1d28c1c921705740e2490582ba4ca21a0c5d50681240e2fd8f688017051c0054877820221da405c0ed10150ee61c089f080eb0ee403a445581d62fda1a8c45506a123ee2f694de91eb1a148c748f18d0a461a15ac68505690aee34282ba856f1a1415b489b889e226a477c0471cc123a60b281670d99239e04e817c91cb0ec4a1848dd8b9e455a3f2c68527d508a635292ae823f0534917401d80320e9c1148bd88023084c3f2400b81fe047a003c3bf00161c6405380070022007246dc10b20c5155634285548dff038c37f47c5861a44722a6c54d22251236186919087eb112424683f50f6a1f1246cc1732021234672f8dd9034a3b1a465ce5f034e3762462c1a31b2122ee0d08e5e916b05e48f2906c915701a400f8fb8914f171c2e684169143182c40182730b9e436a134c207227e09a244dc053009e133c34f84b2912f376c7df8e609113413421683b10c12150c2a0806126d60d2420b92832879104e00c904d219208a42168609076239b420993ab01d60e6c7e0864b0cbe194c7bf84d71d3a12c243bc18f262d0ae634282b890e3125c8cf486982be04ec0a084a90229104605b8411274d218e2249448808317c449088db0a82075c85992c3008249747ea92cc90bf167c838485b8322560242bc0191f4d214e87080cd0192111404c860b2759214600c935c909b40fc27347279aba35ec3568d7086cb1c9c3d680bf00220d92423c33d07020d3a41ec3890076038c0aa870a9017100406447eb81b6038c6b647b3889e1a7c3f545658daa0a0c96043f18aca1ecc1f847e78032070484346b588a605f2358c69f0cee54c22f9c0190cba420c822448b9c1e064c6b2431787160d3214bc0d701ba346213dc14d02963c6a019c1890065073e0a6813680eb08cc06280a080e71e4c83b87db105a411c27740718032021484882290d8d010e342832d05660adc11081cf03c901062f88605087600fe2ce8624806700d406d9348803b00ec1df838922b5006600c801d04f641bc342832728a10076450801d007e0a5c019401d807e249401990c310423e8402188270f4a010416480750fce00740fc866d294a1a3403886b08087122c3f388e9294a242a01fc03f0066403c492403f803201cc47d848b122e1a343f388dd062e246402082c900ea00740fc8033124a19b429d8685007e010c414882720ea1e9440593e3088e2b74a0985850d6a12e423f4041803200fc02082b3120a0064020803f05660c1c0198925107a17ca245c48b107a010400c803f05c20acc183890304f6122c01989250be719b4a3e448b80ea1f9c00e801903f200cc492866d0bce01cc3428317007e010448c88dd11f61a6c17086c70566161418388db15ba3ec485f4297861a211a019c033119506ce34c8449234d006600c8073863e2512038c3170fce23bc2c285872826239a00cc01900660c6a00cc019113600cc03888cb062e2474453831f11a101c6450827d00ea1f9c00e81f911b6010c2728041062e234444b895911760c7c0f9909f1d9e15247734019918a226c0398075128a0ba418f8019114d006e1678f1680331f9c00e8073003604ec03a81f9114200643f38071018e00cc16788cb112e21c41858e471dc6370414b823f0662)) (q (ReplayFast.packedGroup 6 0x17a60cc81971bf910de18e817e886310dc21880848aef498c7a8456b832235e22b4cd631c1a064c75b454b8a3e3cea2a4c5490301107634f90888697282c0ba897e853300ec01c80351aa506760bb84490aed004e339863d256a4454009819d04922bac5779031033a445420e91dd155a26043dd883284931a6c0edc3270d91067695a8327033a47740098aa90c7a2adc34b92b512f6107418386730d921a6c55e85f90de2284c419419da56a1074124867104fe14ec31e819d131625f434b9155130a0c9c868419d883a0eac9c8817720fd004e0ce87830b0a18f495a91dd222a0c9c0098aad155e2adc95090d115662034558419da56a0cac19487830d6e09242a391dd2532161431e88af222a0c9c0098469083a067418a83070ce609fc338856910921fbc41990d1108a1e443c98fa10e1a1f6c44e85e90532152c0ed834b117222c4190850f05e205fc71c856b2aee4bb473e48b9a7ba260a458c3a9116251ec4c548b1902e50741168a9e913b2b94575881715cd21be116941c90933df4422d2b5083a1e0c2c2863d222a0c9c00992a121a24e444c389851316260440689828ad3012c02488b1118221242fd85690fde1eee7be93908f074ad42f789170f7634da009d1dd0bde4ad4304801324864262009c5ef256a182400983290c4d004e45788450872149c00984e1197a22e442581b110e5004e95a832b002622bc2348dfe8027211421c82490a8e477494c85ef256a44543049459083a1aa4183832b00261e0c13f90d109c232f445b884b089206342bb478389c2227465e40139a8e35040a8820f052a0b6c3c1872f0eae048c0099286908b17bc95a86092a4d1e56014802f047116f6016802f05191656999801f26c515ae2b5815102aa0cac6fe456b9c0e0cac0a78eae85e317fc37890fb20621a4c5ba42cd8b6e13b2124c41d059a08b43ca81810b4a245c95a83070c7a05dc1789077049220ec568903115950b360c087950bde16943dd841d23ba2a5c54c9391049310740c085a5122e17bc3dd9077107609242de822d1f4a2a9a124c79120ea1d9c0c085a5122e17bc3dd841d256a18f40ce830723ba165455e8b0d11a62a9c34b85fd03e651c401e90bf049215ac16582cd1089165683b883b0bde06042d287bb0c7a16548188aa2908b035c1c3826c8f2b06042d289170bde1eec20e92b5060e18f44be89791322262c3ca94a48b2b1a4c83b883b2415109e2a4838d0b29107620e85a522564ad44578465064e1b3220ed2b5062a18f456e853d23ba107448b8427108a2d9c5d68b470bee1ac434b8671172645545d14845883a109c95a83150c7a2b7434791dd0bee1ac4818883510660ed44228b8d167a21bc5c44845875613a42248ad6884f245c95a831523ba190c2fb87b70756109c8148844922f4ad4194892e8f6f2d7c13e8b3c884f2d9c13e8b46883b107495a831523ba2aac13e8abe883b161495a83150c7a2b743398ac9083a109c36482c9157e1df454d44278c7a10742c292b5062a2b7434d8ae3206220dc83a8abf217e2a6a20ecac90b5e4ad42f786730da2182c40183270d92245c34f8adb064209cc3058585256a0c5431e8add254214245719031106e41d43db842703da0d7c132841d15a92b6e12f90e10bc52b2656d8273256a0c5445485850c7a2b742f784cf09c22b2465e90c7206220dc83a8ad595aa205c56b4adba56a0c5445485ad09c2324495a83151152138465e84cf0b0a18f456e85ef159240c4863883720ea2b5440b8b61217e2c9a564d2b5062a22a435b85ef2542133c2708cbd218e2b8c283904895430eac2fc901e94273df41da898982ee4f4427585c319c1222685f898a882710f4899418588262224a3c41819312061458481810fb62a8456d8a13257a4f9c5834aa195922a8458347e382f21f8a574c28503c92a865508988959306145848ae91311138e0e181c1159232f4271852d0c5d2b260e181c1194a32f422092ca954306146928b08830b06141908aa0830b2b245098185160a07cc6b68af1222e2be4224831f15b60a0483481791ad535b65098185160a2b2405d8d6d063e2b6a0c2ca13063e2b6c0c2835f15920a041168f870f221e3c3da87c329022bc488b8af90d3240320c2cac915b60a04116860d0d42284c11d93d50b06009c01581ed030a05e47c3878f0ef641a457c911715e235c405d8da29adb07cc2fe8d6c9ae3033c066802700f607e26b6c22d050209248f387629ad73e5c3bc4d2582ee0c347bd4ae982ee17dc57483ab09da1f6c0c04d198cca11e41a4806099ff079416e94348dd71ba4375864f241130a642b90d09703395c1df8d3091b3089411582b884eb10e413a80c3114e18aa467d49f08f9232615a828503f1229607f9316913f00d406e9056913303a49904895851632ca38fd361077e1c7a37ac1810de61bd43ed91f68ebf085461441f5840e1d7c39280bd001a003c0fa486f889231b2318c221056906060c08631108b20e48188793256a0c1c18a863d15ba21147bc463da56a17bc31e41818c6220e490087930cfa1b9c18a898d060e060456f864302ee0bba0c0c6e7060e0c5456f898d02ee0602318c839240221bc41586f30dea3d9431885b30db22e0a437c8391056225444c889f207a1bcc37a86310b661b64437489f907247f244cc8391ec9225641c8f651072) (ReplayFast.packedGroup 6 0x3946df503d95b620c26d6c0dd01be3c22245c48b1d71224685b88911b5a37ca4c9c993135d344e10782091da11bc668986f0a06b065c0ca8d2aa067053c0aa8e08802b005474c50299d2e38640c68d76a03f004c27d501991e205fa80ad5111d7140365d185e2a00f497c87c4ecf9d9e3b2a7cac6f91f293ffe06a80db1a39120e11684829ffb064c6ac41f59d5236d47f18e3d03ea3a8a6e8cdd11d7d3fe634d8677065e1b1a7f1ceb11c7a0b047514fe19d5236d47588e3d1f4e3a8a7eac1d103f13f1e0c381951d1932661d893c49877192c330865f1931301e18d8338980b30146034c09987630227e0c5f70635344e0708d129f7f11941f34fb7831a063c6b24dad832634fa68bc14902aa392a47bcd171b590a3617082b483ab23dc14681d504c9232e4658e969e373ce474b81911aed38be7638f3903163a5a6f1c0b3100936ae037806b09cd369e12b80b69b3b084c82c4d8d9b5636740d181a11b19361e6f18d871b460694716455d844a15726c3c1a303423652582cb051b4e068c0d08d869b4f369c0d38e2e80e303ac03848bb91763b1a619c4491865385678d8e7e917722ec74b4db192be25944ba928b12c1349e75f8e15030e3a42462cfb11d5104c66938131118a36c2617cc2f1d8d3ece70c8ec7030e3a5a2d1c5a301093ec670281871cfd3cde8c0927c9aeb35d40c88f369f4f052c6f44d4d8506530a69dcd4d1a7635840c48e889a77062c69d4f9fa29e1b7a75acfb715d60ae2738c5c90bb20f8a574c2b715d20aca63dc6610cbe31ea6f7ccaf056d37a616081f49bc3184ca168f9e9a67011c6f04d27826238a2617d0cd1bde06246934b0782da0ba2402c805160e30bc6998de897cf020c9304be5a17a2fa4aab8be5030e2f9a6fdcbd1054a3e8a69dc1971a75353675a8d4d032239c25c4d04f1711377e7d38ddf1bf53e9ea038197032a349a6efd4051a9936066ef8d809f4b1b4ca054df7830e37da7d1c167226d3de664584169dc7282c1858a189bef3b9c7f0926c983f053c60f475b83c61d6c7bc4de180963b8a6c0cd811bc2052c6fb4f9f86f253627cac3010cc90ede20a8399076d3e461cc910e9f0f124c2c14bf78c962fda1bbce2506ed31ee08d8c7a9c4b150c8574d9d9b3a069471243b78c26106420a83b706f11e0601d80e30f01345e0708d169b5b36b468b4ddf829e377a6d6c0e51b593dee04e80309ef3151433247818712256a16dc29305b51d763ae87809ed336fc73f81a71c893c7e7548dbf034a391278dcea903423912752c1df006135fe38e8ea529fd35166a28d7e9e3300dc97e4787842e1e1a2e9c6850b8e174c157855e9d4b0a1415d4dbb81c636ea6c0c151029e051c7184d7d997232dc3324d6d8e661c6c9b6497b809a25ea6a2cd45034606846be4d459bc2069c6c046f18de2369c0698d44922f35b448b4de39cea36d40d38e3c9ba337440d28e569bbf05540a48de281cf013407380849b7703546e84d179d4a48a46dd421d829e0872378c0db01aa345a2ccca9f0de10dc61d0833f185616641bb4347850a0a1c6578371068d1cd610982db82a21cd416d4d7f9afe37a40d28dde846708cc87782649b5b035c6d64efd87aa4cf2773c14f03713b8e0228d8e9a27035c06e8d129dbf03fc09c4bef808e2fba767ce63034a37726f2c1a51bc93aae0d28d2e9d3b098438e478787261e1a41ec72f10793a6e25381429cfb17c4a624e6f829e061c93681a126c939ae3f992112491399e0b084e69c8f00ec8ad4e39890e24ca710c6d30a111c7e1c4833d0e3d38362e485d907cd1cae39583b89a97352c0c88e6e9c0f1a1415386649bf318541924df58ac622f26f6cee5040e3bfa6e0c1cb1fc5366614983109b2f494405740bd8372428c05e4d93a4ae211a4a7d3ff1f7217d499f44a18942253a2bdc57b138936460aa95409a93086c0fc4d21a63a0b5a402cb07032e2012674c6a5096530be0c781911a412c1e6a48c2e83eb08fc0fa4015802a2c1c0d08d92802b39cc5838db2801b33a400680150e3d35ee7a78d77077e3d0a6b8cdbf07de3c1a6b6cd8507de384a6b5c20f04263b4a003c389000d245e7048d851be6379c701814b122d264e4ee90bf1325358e4908adc9aa70b84a6e4d47864225e26a0c3b307cd0a7614e80309a6f0a847e4455b8cea156a45ac3ab116934960b480f710a117ce33085f285471a141514ce1889e133423f4cc78216483a622c04d198d2eb60a580ff0526048a5d1c1cd03c52e4e1c781528bbb174c2ee8416971317642e8841696eb00dc92340bf8aae4ecc99e4001808e4e8405f80010e112d9e0749323081e4fda5a3c3dd24792cf62ab8fd696131c7410f88c8960f068c6224b059b32399c0d28e2095f31994406c80d0bc52bc63e991088f77009c3dd4aeb83a607f2572d3f101f504c60988db1034206946d04ae3868616f41bc4ad5830e386a564d57714c12ade0ba9012955b00ac097411f8582047a551d3a508fd2a7e349868f0d222dd252cc5131d21284e4608e989383144c70a497b81d6021248bc2c11f21234e0c68728918322e44b6817714b122e60bc8175138122c67588f1f0a263c6244ec557253121261a4929500c242ba422c3b10c1e105a406c1d504721eee012828c8f07014410f80848e1b386c0c38ec880bf09f402f401182aa004231ec469252d))) (q (q (ReplayFast.packedGroup 6 0x4d3e0b19136a01b4a6411285f520194d361e6847aa6973edc70752938b0a507c7ec467b9fb219ec40a85b725254d2633394be9ac70d7c1b18d62a66716147ec51cf8892473a998c7070de92c561868aaa932f265c187830d16294c8690c93091f652ac65588afc95774c7455d8b44a63b0c241878ae0a62f2c4c1878abca6170fbc21253098162530405952ff804e170a97ec2f9185d106630492831cda1062976c02f06f14b9e26d853693131a444c452e5a80650925a8c6670cde2d428dac699120142762f6862aa013081484e45bf8d3216fa558c30f15612f86300827d236a40221f4c43d0be20fa25adc66716b619bc5f052dd861e408a5c3c3ad07562e1a5bbcaed05da2b02319c3090c652626344869316ed18ce34589888b8318cc2e052d59d7235940c48e8c975335dc79c81991c312aee1848aba8d5f195423f46418cce1aba31fc6890d222e7a31cc86d1751170631f86390c821702905c68924154b2e0428c9110bd16d618685b4a56b3e848d14989889205dc95a905c8f1717dc1ae877489d73e843e98988859b05dc16684ea8b8717d496544eb8db620843e9817709da13ac2e186430f154b4e32b86c88b83170427747138d321c4a2dfc66f061e1b6c38988210b7e5062968c66f18994b2e1ad868127e5109606c842524554b261c9909ca56b09fc33585c0a09b161482652278ca6489a958c60b04e64d4a411c66d10452d4e337866d16a54abe0598fb91d4249f41e685f1012a0f8a2dac5b50dc10d0e353834298b34fec8644c17982e31d25fdcc7517f631628f8d30118d5245e7078eb9030e3a320fac91703e9353e86a8ea88e1b418497d45e98e1a3a622b4c5e90ad134a68f88f388bd317a46a781951a514a8e2348f38a52f3bac38e8ed6a50f11a47ad4fbfa5a617c47df5285850246827d3c0d71f4d49fe304911d24da50b4317526d8b9a175431252638d0a0adc32b86c6a4c319b48b95247aa46528291cd51f290d072604481c8a31700dc8c58876a46f08241098ee0a45f3ffc0698db49c1b01841a48e0c814308dc05052278c96198432f8d189bdf23d4a068dee94b3296473a520584264a8a2bbc5771d911c5e11281ea8b530374109871685ff16a42d38084839b073497b4031a4f60bfc11b811b0061216e42d8e98a1c34384310861b2751216e7888d791c363cec9028f228e2f1c5c42d520590ee481442d4ee39dc6281a8c4c2570649202e405802927053ab635f86b90cc93aae2e785d70c513a9ea0480271f9d379630d91889b7b37946c14ab39566261a68dcd4f1d56346a580c7bd2ab52ace580830f15652b664c38b01061a2b62001c14d1b7900069d080010e121c9400192269d4303cc9174dbd82b238c26d7cdbd1d4e36bc7568e371f4e3a82919c5091eb548be9bb918124a148a67aa8e5f090e3d22908c0e31281462631091889edf30ac7b78f5ea4131cc40905203828605ba8fccf3923ef3b1c0cb8d76a3e33b1c0ca8e18a3db042c0b751e7844202126ded1e701c203546de51e79d4e035c6d7478782b21e1a8f2c0f32479474e33c86571f15469e21c843310ae466636691918c460ce2899c9c5226627fa8c7c2650649460e33391ec932f265ca478b289523460c548443b887e10ec0424683839a088434144278422109a8c4c0f328012f6e5ed8ba4a30f17342ea862aa30753cc52f51718c4e431c3c14419a50602c49bb8095083145a621f80faa1232b542349090a2b7369c88d862aa2af3a646bc818d1c3544cea7a8a0297b744cc5ed51558c121dda7bdc5d10b92567c312485381da214a74ace5d28523a526cbc0f31b2d388e72a8e630ac6390230ec61d281a04447bd4d9b9c46366c0d28e68a29f0e9c1d18628a27f0e9c1d1862ca2770b3ca38513385da2dea1f5c5f107d544be010801f009a013c0be8be5225730144214ce587023392623c0610076016c6238047225501c60388c450c5544ae0a58107225d44760268053082944566eb81a31d2942a68548a04a21f17c43155105879218aa880c5f128950fae1f5862aa047408481186dca1f7430c0c050ef8bce0602704d2191aed37a66f48e089ffb3ff47644071809a01c23ddc7bb077543a626684d1269542de06a894095ab2b5485b4ffd9c36064c6bc484586e62112713c9e313be26f417689ae95ab2b5474c4367867a0e041b34de9832635726cfcffd1c09322e645941a9b1f363c6cf81a51c4d363e0d181a11b1d245e48b81871c5a3a146d18de91cf11fce3f983650e7d439e3a89536a1b705240dc50d9820e302c09b480d8cba2032866c111241d42f64b9897712ca0bb44b1400781be001a021c32900850f7e1ef8eb6a11346648444183813e060a13ac60b04e9336e04b8cda9033064c40c50bb8d2a4fd284cc14724fd2e265c490989dbf051c76f50af82c6565205fc225017d09a60248268a15719bcaba43f18bf60fc23afc0e50ebd0a6e337829aa14b3a8c72081a51b712fee0c48bfa85f70bec0bf50a3a91a43e284fc98d12fe0bb44be50998bb2174420c42fb8daa0bea849cea91b6a035c0fa4d6d81be35b2848cd731d2a062476250898e3a080414282b4a10f08840f55083a77a377a417c037105d07ae57481eaa0ff009c7dc5079a20a3b22838c0ed22a541be8828ec6a09f3b1c6bb81891d2d412e1708338a08f0404716504581b2) (ReplayFast.packedGroup 6 0x338e5d38da300062bd493d9197063a07e481f833119c636a42854ce386622bd46718c089b53182489391550dce17bc1fe864729d2189a6d1caf5174e04326cdc14b02b238da6c4cd890d1a1a4c5494d89949a1a245284d5fa29e399a643c6090bc60fe43154ba780060c54195832919c6321a324cba70c923e9c73c81891aad352e6cd8d4b1b52069c7184d4b834606846c44ce38a16432427d4c8795ea413a635d2f517d231ac0cc8c20813f027c0be48f991f231d257acd4b00c20d24001831f190e142ca1e8ce2955f2bd41878aae9a97000c6438d3999c61b5418f830319cb4ebc2854ce3a57a13ea66bc30f140d321e643900523f2321e17c800294b329647494917922e3e8c7438dfe975b033ca6080cc92970f5c3e7480d8c5a49a4315479b87020e2c67147458c561b9631686050b611b8e3978bac8c93368c0c48d1c8c2f084c1068ed48b4701ec03f92ea828b042c67a400380060cb40a2446f82ee2972213c0f517f10ba66af82019a96065c0c58d38828b000c0bf8145040209a61988329100908060a2800302fe09e405985f123023ee403a827706620ca471795830c4a080495786490cb6388487492be84035564365414580060ca40a2418da63a13ea0a2c00304f22fe403a818d00aa3ee405992831b5e009c01285f106362aec7e7812f0b4602040a2816719b24cfc030805b1912321c9138f7b1b9e335c85092df084d000e100800305d205fc8ca88908403000c193800302ca464c174818d82fe043681a92d480eb181c304850a80070434001807b00fa0ba40bf807506361b442f790c70a0e142c35183210c0e24bc8ad832b1efe30bc8b486e3089e38945ec87bb15f101d6086800305d20ce403a80f7031a1bec887410d800601e4097810d08a6015403e8201063617bc33e90c728a6141c28584690d463eec8a3420185d2000c03c812f021a00ac03d874501a201f40bf833901ee03a43168f7b031a1b4c30383210df2458c3bb8f3708c62f4455d8f311b8e3cb414c8f011ab63ba40ac8f2504d1063607b862d230e03a403d807d0a16142486394a10bda252a03ad2bb02fe0632001c2e9000601d4672817f063638a203ac00305d23a02001cbf900061be437d833906360ba449785ef0eee0e942fb946d27620fe4693832100aa0ce418d86d102fe11d4230820115f2301429f817f00e908062a0880d1f7501d63788055040216c47f0807f226e31740c48c008007142402a844f0a162fe419c831b08de33a46fc848507da1b44174817f0bde4554313840507f210cc1fe8bff0de2185c25986470dca0c94239823b00ea097411793f326ca16c414c806d04060a7407e8003160a3634135876d0f360ee46c78ebd1c6a0e2c9e5400382fe28440018fc0a1ab282c50d8a0905da285a7e0c6f1212643545d3826b284e4bba357c6470d5d3a060bf889097ef12d474042e997ee0c6c17486fb1f824ddc3bb4fc19f822fde91782e902fe2fdc9a5934d8da638bc37d948d230202cc93e864b23e2446455d4bf78da60ce437d80ef23024864acc935f17ee4d329afc6cb24f94d2e0779472a45f42bc6d78c2506364d2c19c42e982fe0ba48cb90af01de51cc4859363004e078c917928306362aec6e58e8d1ca243040d38a0685d3142c174831b22aa43249bb42e98a1605fc1748e2f2b064552174c33902fe2aec48b8165184a0ba29a5c16505d1451e227812f228e12ca0c6c4fb15760632674c37319d14c76a1e8473287d4b4652982ed1485097e12f83249a6b009489e8d34a45f17dc90c4b0fa63e0dc43d94aed961e2ae49688aec8eeb113c2fb946d0ee9434e01b803b1c2119ce34f8673219d40d681a94891ce940d60c581971a7d3ffe7588e85031235726f4cfff277a37a2802d4c9175137a66f48eb09fff434c7584fc7a7723c527d1cfc7031e39d278ac48b1d9b40d46a881991bfd3ace70d81951e753a267ff922f1aa1191622784b10c8a12ba743c18b1be53a061ad868108fd39ee90c90289813386474b818f1e712ab66048c64892b560c7d9420183fe080403f8aac88df1b4423784692b0a125273bcc3918be061c63f48f791ee31fa714cabb269537ae95d84fa9a4f19f4a2947758bde18b43138609295e11141ce877499cb0cac95d4cc38b9e4012623c609278e18aa5edccc319ca311a586caa715a207cc5864ba79c5a062469844eb95fe2f6c4108f6709d648045d348f798be06246014377894a127c1bb41f591ee360446281f51a4d36be2fb93089b1703c46c54da1889e4d7a6c5ce0b280135862ba954c892b12547d1441d80aa107258acb151d01356e78a8e810322356a6a1c2ff212d1266344869309312f6e57f920717b534d6365847f0c924cfa691c20d0426081c76641b782ca545a001c003036e36ba5bfcfd50b050bf636a82fc9027204c32041938326350a08dc4570516046a258c6470c9a12c20c6cd61031a3a2258ace291b4239ec7d38e7689331a3c5bf4491893212420c9c1931a4606246f541938326061c69a4abb95764c7458a400382ae000a6afceb31abe3a1a2d1c047008a362a2d0c5a10b453c961c783891e494db665d8c6a9abf06246af5365844a078a5c9c51317254d7e02a846909614d761c7805886ef0e6c1bb535181ae09a20cec28103393cde23a934e9c1703c479b418d831a382a9a5d34b1d19)) (q (ReplayFast.packedGroup 6 0x76e0ed8d0c8d6b409c532429f98e6053461e428b8092011c61f41db83b6146c14f41db8ca6192c364828b02ca076c33c8fcc8ca3327c1028c8c851701841a4865f0a09076e2ed828b0cc20c14325865303b50a2e329864b0516341c28e851b0d921b2caa780f10cf24bc22eed1f12602314c0c78c20879f08341038c8085170a2c0bf8bfb0a360d1c5f286530b92192c3648ff105560c6a1a3ccbb26da2fa40c88c52853f196426d92268517194c32f86610cb2192c28f85231a31039e049825f00061a1407386d5237621a447a40e784be024c8dd80e7122e044467a40e782fe46ec402409384be000c69c80e70c0e0a7c1458283060a530c04990fd1c510a2e69c80e70c0e1b4c14580f1016617c49fd428b8bba34e4073829f00061a1412f86e70c0e1b4c35a86510d46113c8f582a11c5e13ec1e7927d07ba024c755828b0ec20d1a328c5dd01ce181c88785dd01ce34e4941829f00061a1412f86e725f602cc03e807924be18bc19080b1004e458c27d81312a662b64a768a268bbb039c69c825f053e560c717429f8c0e4ef49fc8da285171a1414586cf053e49aa23eca1b142a3e24504438181e2382c059436b94ee29ec522435187023632073c47d1a72097c001868501ce1b5414183052506175c2f08ea10a12142c7e194a081cf34e400188cf01ce0d443688e210a1613ec1eb865b01e21a1413b928321fa1774874836b257e04b4aaf435181ce233c69c80f127fe46049d793c881cf233c69c825f0006326436886510cb61974710850b09f61c341eb910107ba0d4416e82df108a039c2079534908b196c34288450bba124c1b592bf0b620ab4637435186a20adc15a812b025a11a41128ce909660dac92285b101563a9271ac02926d53266001850904be1a143738d392506233c1929583015a01a428584fb015632641a88e669b1b2c146a58d8d0426316401d8f62919f097c717847d9a7205fc663847c8d6b097c19c447d84be000c48893bd11ea1b54941828301221a1435a847d277214242858075051615947e188a71c6d11f623e88cf02da38d2733ccaf1f8538de23b86289a73097c0868d3904be47e269ccd3902fd097e195825e984b17442e48c24962b17442e48b150c4d37ee037806d1efd2f6e8dd82b8962b5554315425f8006097c03085d10cc2172419383290c5655cc313953b040623646fd84851c6e0c8428191bb22b639646118bff180a11a45ed8b149c6f000c12f83292ae60c4c28585c90ba218ac2ed8405231d37ee283825f0b92174419490c91cb2516457a4dcfab3212ca12fc32b04bd340e303880c99f34a7c4064ce5a6d6167c60e4c4ba5c2224247bd1bb1121170e9ec9257083513ae8c394a08817102c3048405275218aa1f0c3ab22f9097e2e183e104be3424001831906260c1c23486d311ee560c6818c7f19f2144c275425f8006170c152825f0632312c001868508c2199437c8ce49897312c1f0825f275e413c6e7850a9897000c18c8c4b1bf538c630c94e29bf70f8400185c3054a0c4c18c86851c621be46fd866508c2413c74b93772a66230271ac48f09cd38c600186850a12142c27d8fc3209e4a0c0589377012a52826fcc14b02aa38f2324c6072139170e00186490b8637e4369825f06321bec93e84fa94f729541768a7a9bf3170c12f800306260c64324817f09f639dc93e8df90a15366e36986071b15363e0148c4899cb339427d4d8b8be244142f14d5f8bda4bda624c5ed0be24934624862c87c709e42eb85cf19220bfc312839d1f25097e2eb85df0b9e000c342825f25063a84a178d5f054a4f342f085df0b9e0f8c6c586f908c5362e2f085d70bbe142c8eb85089abf097c2eb85df0b9e50bc9e686499f660f86a8580028533105c286425f84be000c2ef85c3054a175c2e783130d0a1be47d2866508c2413a12fc00307c2170c15282b105560c4c194825f02fe177c8dd8d4f00061a1423486490a1a3f0c192825d08e60a62324ccc32a720e94234817f1a9e175c2e7800307fa04b4239917105330a646998fff18b21bc4109832504763d8c1c0864921250e066c6838b0702363c75e4c5982aa366a612c4971abd170e00183131d010f8682780030626175c2e785df013a05ec08594428517123c367400385160f8433085db0006170c18293f90ba217249de85410a7e43e403d807d0b6218a2375c06106924fc49fc8e708b87000c18f83e10516000c17c832b0652170c98490c90a15170e2e885c9182e560c31543e180060a2c5d385c307c21bac612864f223238da612c6d529860c142eb82372302382c9b194908b870f8418a800287c3000c18f8e35174e000c62c828b1c6249ec36a92832b064c2461283cf07c24f242e1850900ea5284422836b0b62362c3144e319c6a2e9c001828b1c62245c077959923020c143278663257d37b691b8dec9c6f486405993ff292138d600182f718b2000c36a8e31051601d493e4e3189f631620facd8703e938a62f886d51d4218aa62cc003063e31626e7c6070be23a849fd862a9b8f124ca504c5980061b541458ba72642142c2f8860918b1368e31585f127e12e9e145938f174d338e6638d28974f000c14582f9277a524487c4af5980231f40c48c5c884f11d489b428b85160c7c001428b974e2bd40018da319c6109c0b1812f22220a2c6d4ccc30609) (q (ReplayFast.packedGroup 6 0x182006c01d2b1600346fd805300a2013c2a08d01189e55a471c8cec818300346fd8053009e194c32f853f0a8212dc6d58591126a24c449985871a150286022801d001a097c865834680c3562c0068dfb00a6013c29f854110ba21ac43288670b0e243a022c00d003a37ec0298051009e194c32f8541008a12dc03085270b221c8a030c01d008a14dc23484f325f644ba022c51d001a00740378f7a803b3434022801d24de0f3a00ec0450662011400685c90c9601847ba8c890736188caac85dd003a176c3308fc50d9603041828ad919a2333c62a80a1068e1d6a050d3ff25060ef460688b926150186022801d001a0cd4aac825f0c463f144c34045aa920184022801d0c961b9c234832b001a17442e4862b2a7601fc8ee8fcd0ba200342e4862b2a7601ec12f91dd00aa2ffc0508c0512b901860228061003a058c2e885c9222218aa060c01d0af20f5a030c061001a2c5419c4061803a0114006825f0ba21724aa4862b162a0764234953b2afa24fc38686eb00f601fc5f6879b1cb2560c1f88061237617442e4862b001a5524a9d807b17fe02840958c96814310149ad406180c200ec02a831b025e0c744bc8025018e301482c8aac808b011497c8045003a003436586530ba219642e4914f184a189c7bd8f7f2b0601ec5f38775080a396461d40458d9601140b5801d0ba217248a780a1222218a2050c00d232e3dfa022d549008a1b2c006853f0a820e9c9a18338808b552400686cb074e3dfc33088d9003a30942ec959f1cb231ec18d9583063a4f5c050401d803a1474686401d84a61dc400e91bb0d95007600e80450d96553c937800d0cc20f3cacf80811f9a016e19682b4808b0a7c02d80c1003a17742888061069214fc2a283472a9e558c3fe828b2b46544c022884517e2083c5f540c18ba217242799458808b011410281bf0eaa1ef42148650808b018401d806712b61efc2148c70803b396400e954f06661ff493786eb15ea018467b8c01107e001a00ec4f30ba21724a2b400d8a860034022852d003a01c60358069038901160388061069239c400e804d0a862e240ed804510c2216442a842119e501c60388543003a11a40ed86610a7e0aa47c58e330959007600e800d073e551c006801d01ee03041d18856818300340b4801d01ee214486f401d8a860034329864b0182553c00e86c68183030400645438c96194c15486c887af383427d42a9865e0032038c32b0019011600685231a090036022807105521984ab8800d00d60084097807124620aa4006804503b612b2006c00d09c201c4329864b05521b1c00683a719210f3e030853f1a22152464942a9865a01c6aa4804519ce0032022cd07001a11a415486530c961b1c00680450b5e133c1d181db0ba219642e48e5909c201c4ac1919f07ad01162a18045079e1b140098061069217642e493bd07ce13ea362c4db00190f3e15483cf0a8717442e4926f0c5501160ed82a9001a1b142a08543099e535c022806118fa33dc6498c3718ba3324107883d26551b1615483cf83b61aa4329865f0cc2192c6be8c37199254fc39a42a98a82150c00684cf29ae1b0c15481db00c20d2429f956b2ad2559c4f942538a363432006c00d2a8d0116022825317d900664d189a520d6269a006c6cb02ca561c68386cb02ca0034ab58ca700921c3c329864b0d8a188c65b83cf03b623e419383f100c200ec42582e10032469c02a80ed18460a7c602879b20b22ab47b148f9a60a0094170913c801b3f1400681db130d1d6e03083490bb217241f389cd15b23332154c6530cbe196429f864b04460aa43ad43f193de319406e8be8801b551c00682e7083e076c32985c90a82192c36285850c4608ac85a843d1962219cac5885d10b2215434a836307520fc23cdc79b00c100363258653001a1b22422c06100761c2c4ad908f18e2314c9bd8be8840b31841028c62907f324c1028ca6801b00342ee851105c21c3c3548061007615042a2805500b60a7c971828b107e31cc630900918c520fe0ed86a900c200ec0df895b0ea6429c62d8c8f040a3282006c511001a17442e4883f277a18aa41fc6a90a2231f403092f31a011c363868c83041a321214fcbf3053d1bae422891f18e501160258045181d17760308389071633c2006c0611a020e2c0ed86a900c2340467b8c37001a30021ebd12b1875076e0ed83d70bba05ac88883d70bba05ac0ed954f01ea07122eec5dd17f60f5a2eec83f0dd631ac2ee93b919a631d40ca8c308dd71bac5139583107f20fc1eb8a7b08d2341241fc3d70ca6192c47c86c714f62f94170883e97cb2f9453dcd0d11f21ac453d86530c9623e43638c1707ae076c0bf85070a120c8c9888b88982f0c9c2ee4bfb88d2341a47ccd0d07ae23e45f2883f0b92059c1d385d108d204ac5fd862b23f20be40bd801f192120fe234883e97cb0f5c0ed8061069211a4a6a8e71241a2e2247cc8f914f731ac513ce5917c923e61eb86c321a20f5c0ed850725062e22467c22505690f5e329864b0d92233c329864b0d921b2c1eb82e11f910f5eaa383d7064e0d1a1ebc659244e1b2c0b286530c961b141eb80610692174432f85c905c234d487e954e87af0f5c07992fb10a1233e467807d00d203dc66090de919f076c329864b28e61b22375c8f90dd6305a422c15902ae31a2386cc831955) (ReplayFast.packedGroup 6 0x2722375c6eb14011d6e8c1898c8e1f1804a78459993a6442c4f44411863a25e4300859880c319dc0eb8061089e1a7c98f90d10ca21ac21a2d4ab12fd01863b8800d03ae19dc030844f0d3e4c7c95490d080c319dc43e8061140627544fd8aa113d50bc6178903113b90186006850f0c1213944e7867710fa075c387831d00c225e44c886010b3220cc1da87010abe0c1c64e8505068a1b3421483390b0a187c18284110bc24254314c9e7221627422afd0c30db619bc4d1425b8bda18a202fc25b00be14dc27e855f143628645069027141d157e29b84fd0abe1d6c22787e50d0f1efc006830f061a2bcc56f8ab902ea12ac47887db0d0e45e23adc75b0fcb1f9434483e187c22ed40ba84ab0fb620e48e18b6c8ffb12ac3ed883928c50f860ba83e08fcb2f2c0ba94e509551d6e3ad87bf8d12199c7b893e68eb71d6c5d9817509561f6c41c879ba3862daa3adcaf30c7305d48108c4c8abf14dc2af85c989fa4c5c58983072ac22bdc6a6831d0aca0a0c5539089161a4fbc05d8da5032e34522afcb11162612b63338aef0bd61efa1a1c30d14150b36006831311e20a0c93d86a7060a4a7c2af425b80be0d0c0bf85370a1e096c29b85c9059a1e6c54842cd8c7e18e425686bf0cce45d47b882cd14ad1afe5448a6b10da2a0231fc30d15ae45d456f463982ea3ebc412863f22c22e3c31c8b9e8b932c4cab090fb10421f4c35f85c908922a1212dc5ed04b642d42d38c910ce22aec18d86588ce348b409682df2405196648b930925a90d0e02f83430cb21d6c33887e5152a29b45458a83147a12b422491090fae240452747e580be1964589879b93121dd60ba917b0ee91d6e32c805f068614dc3cd83430eb51dd62768fed07562eea3adc17116260c7457e84491fda404c3eb8b19166a46d4590465980be0d0c29b850f0eb61f943388775060e19643fe90b50bca460c50b47fd80be0d0c3f283290ee9196632c8a6e8eeb19c464e8775198618b419c8305036e31023f2c75b00be0d0c29b81710f361f942569161142d1f96537931716b631323adc5370a1e017c3ad83430ce21ff41838329216a17943f289892306179455c8f7322b91f965ad87e48ffb1dd43168339291a06dc6f14775a7fe0432338c28306260c149f2855f83d2016c6614343801a1b5429b850f0c1217b494f825b0d024b5c2af840b0b4e0d0c9f98ba327ca19c42f143438d021b54916828303be0d0c7bc475b8daa14dc287805f27be406c3ba879b0eb51f9685a85e50f7f1b6c41087d30d7d1d6e18e800d0a6e1efc0b886d50a1e182481d85bf0eb6244c85a88e70b3a324419691ec8eb717948c18ab9061e19bc626875a8f7f4c5c35f87db105643ea3cdc00d27be143c91682830626027c83181e92942244415a846120320cb435385710c591dd600686090bda4a7c12d868127e6102c9b5922d1ef1017e0eb805f0d3e450ca6e8677089e194498f405f80be14dc3b8c50f0cee21f43cd86b986361f94192459187e22a5202fc7750ee214dc28780610cee21f4272831d0f7e164402f8a188ce30ca48c34591801a075c2c882e7066614149a386b90c59017e366858500be2cdc0ba8f9b15f9017e5eb8bdd17be2e1459d8b5d089219c402f47bf993a1414984810c868b00340eb8165268e1ae4a7c40618c1219dc43e93df203601847e485050caa114c1a2914320c64daca5040618d9a01849b5810b20c63de229dc3a90bd64f6c3ff853b150d1dd629b84e50a1e1dd43df867710fa0c6c2df87e583ae09cc31683390b5a1ae442b8ae304e91efe29b879b0a1d1ef6096816e8f37182417086cd00c216b40968ca51922330c192827501863f6c13247758cee21f43b884e50e691dc6272870e8cb31964337866d16ad1cd618e85bf8e6a16fc3b887738cde19b45a44771953e1d6c0ba8a69146628845218a6508922f823adcae720262a722dfca6f177a2dbc5e08b4b02ea179c2df47358e6a19bc3368b1716ae2d3c55b8a368e6b1c8c39a830f15622a5c55b8a068e6b17ac8988c4d0db605d4410877314fd1c8e98b8659a2621964626470f862619e417093e503d24a32386c9d722ea272a375c66713ae44844f646cb8a0213fc4e4905d13951b160ba8fed095613b41d58bb08d7f05d47f684ab09da0eac5db84fd177919865d78bd51706466c59c42a5854a0c841eb92e1175a361a152d22d0d0a0f5c0a18461001a1b4c6c386f9241a1994152810c8b7f11242df465f82ea2b2232cc1751509194e33b86d30d36451467e8651801a05948af8eac8c97003436a88f1226d17766a6810c8bb736f46fe45d993aa53444f545d194de4b9451f45c9a21229ba2c8c327193915e66e98ec08a93369c6c34545a7fe22422a1ce2b1a5e062471d4541947e2a4c1678a508a7f2dcc5a682cf179512de34494ee895b1a243488a8087af224490683d68853193c96943f194f22a0c5168a4f13e22a3a1e7d20d079e00521ebcd87079f0504a108142868f003435f88688553491c20a429f830e4d9a145d11d1915094ea3b87e4840b173445f40bd81aa02f20f4ccff03d1076e1c28bee83b30c3c85540c1a10638ba050c1951b31018633b8aa2801b00346834045886a143c299401d886a143a006c01d00d201ac022894d0019011600e8069003e01142348fb9225d011600e8045018201a400f8fb90142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29dc52286670a9a53da29dc05f0a3a159418985dd2772406c78a91bb274612ba256c44f02ea1efc1eb853b1766546c256453b875613b43ed882b284a2ae21ebc00d07ad13a650d82e509d22bbc5ad8175262e3132274c00d089e0f5e478844308820f5c238c2dd05be32c2172c2e508e213a48ba8a1689d31ad453844718f7e1b143ed883908e112b63cd8bb288e326247b2946316e10b962da800d0a3a0c4c17288f1088611041eb958305ba3f742b4441d8cee0184238841d161e1ac2238c443088221f442b831d0d9a16942df406185c20184366445f886a017a1ebc313054a0ce4946812d23cd0b962308c9d277215a2030c0610626412c0968cac836f07cc85241938be24b0a02fc4f3036e0f5c02f81b703260b942a28537131e14042e5847108be12b429d89cb09d227a229dc5010a76199c345844922461b2c4dd8967228226b229dc9df0a7625ca2a2c1b70da6017c238869b228a0b9422f84730fbe111c424453b8b3227e44da84490fae1a548df42e5863e06de0c982e5036e14ec29b84fd13221bcc4ff89c513c225d4344870e8a7706dc17281930a761d6c2bd4411a7d2270a0dbc05f082214dc27e81d7036d104629b805f08e611c4172887d088e1ae428742e583260b943ad898e85cb14dc02f845f08e21b541b881b708e6064c22382e5082227544f589b7134e1a44224827d22121f5c6368cef13e910460c9805f08e2117c36a837108e6111c17281b710fa33bc3f28a9f082220cc8e883b50c6a44243b942e593da280c4eb89b913521a64224910b0cde09f43eb94150f8631b44fe82e513ed14ee4f68a0313ae448c50043d789fe14da0c9c05f03260f5c0bf84731122003430386d328b20e046c780b0895b1a843068fbb0b0650e4190916487af0c7c0c9436d904a28821a9ca6b147633ac540428999ae28620fac35303c9064e0c98536836f117c23883710a1d064e256805f0512064c256805f08e617240db84fd063a0db47f288910a8a483405880b30c5a009403c948d28d604ec0fa41b78daa143c1eb889083271b5425681b700be11cc22f847106e221f428783d7063a14ec4aa8a4f151e28b40f98192895b4fc402f84731cb23c520dbc53700be06dc0bf828988e60c94144867087af0034304920d28b20e047b788a6851300a40588890836f017c0db84ad051213f4589831d072a0db61b6929f0d4a0d74615802f2a1d0e5624c83e0851311c422f84730a1e0a24615839507ad0a2600686d50bda4a7c2058f5f0d4e528433285e105122252256c1b700be11c422f86d510fa0dc45898bd30ee90e5680d92950c5a309c15441b780be06dc22f84710daa0dc427e8473072a1a1c25685c902ea15fa2e4c3131a9a2012256c171095a15fe3df8aec895b0c4c1528911017e53e21cac5c9095a2c420dbc50f0c12017c238845f08e614ec32983d708be11cc9ef901b036e0a942bf82df072a32447b741b782e206dc5a88ab10f7e31345dc41b7836e196438392008ce309cc62488028cb305c480b8f9b104216cc2fc90c322ba2d5494f8b588ca7194c16685b48ca7143c30493df2036194c1ca8379253e30aa329c57f0b6b2d6c3918aee8aff0034189831d11e2244491c86a7267a15fa29dc87d19de018439a41b7860e3b340db94eb29222d1a1b8c00d09fa1a7c86886b110d20dc4259444785c21b34211c67905c2195c05f82b8854b0c4c47a41b78626353478a40618626474a02fc061131e01844ae80611302018402f82a508460c7c29b85010642181ca518447130a25e44c686670d42442c89887d9060e0d143da868529020d7ca1c8583161206dc6bf444793be199c2234423a9460c7c27485370a020c8421144e9a2462612223c9d9135e06cc4de42a58bd614dc28084e50ca6111c8a285850cee21f418f91c106420d142af8829104241d43e990ff1325018603087fd14310186030805f0a6e1404a51831f02fe0c8415284a194a6290c8ce8a2088a300343698f9480c3018402f85370a02528c18f817f094216d422886590686092429d832109d114ee301883d0a751966a5186590a6d114630386a106420c9c196862d0b3a1ffc0db847f0ce211446bf93e08fff0c9c34284750ce34d3440241b788c206dc1508fba8b6b181c2f68649225a169ca2c8279066651d440244a180be0c7c3fe834300be0c8403085370a02528c250929f049213a435f86670b6a44c452b44a1864205fc50788250c0620f429d85ed094244b229dc5eb0d7e199c36d88290a762082250c6d30c0e1ffc32485a70ce2324423084a102dd20f61168a0a8ce3003436986490b4e31bc64886710aba47ca412ca2b224628923ffc00d0d0a11d418d880507020ce23fec05f0a6e528c18f865982fe1404152406180c2017a329c6530a0913a6512886d14510926280939d10da29d2030c677063e09248e0817f1576196202fc53700be018427484fd0dde263a387c1790ff91bbe37786f31321108e4e9897313be270c4ca89f90bd614f421146f38fca263433386d910423d9ca948e268ddf1f944c886ef204a2722377c98d0d12199c88988211ece1c3c37744e980be01843ff89d5075627ac22484e90fb620e450184b70de51ffe02f80610eb51dc63ff870d8cce1dc4a9488330e02444c38647ff896e27a443189de8eb726443ad87e58bd626023b8c9d92246) (ReplayFast.packedGroup 6 0x21d2379c879009e0cc4194804d20291bbea92804d009e00f480a888c8c7b25448a88c90821f043c31e42018a3e146c10046eba1720ce2370c04f21ad0bee17d869b0d3e142235fc115028519ae7d481808c930184298463f89f648ca250c6fd00c1033e8c284a1019d18a634f8677089e0f5a28bccb1192218aa13ec2ed133101de18f807704fa2b7403b827d064217644f38449136652b4840897084fb4a842f792a50c0e1b44350917706420ca42ec877710be141c41883fd16fd01de29e91dd0bde0c7c00985f7254a0c8418389790bb209f428b8077136244ec4d045178026263203bc53d0a2e26644d6866b00ed145ea3894a5059e1e4c28b899c84fb270c4d5899b137626fc13e866b1081176618f86a3222e113c2ec45178fb6442a28ac7db0e061f1c7f685170a2a484482845d98c0e1b4c33e85f723ba17bc1eb8e250f7620fa2e8c71d1191172627983b107d213cc1d885f10c12418485a92b901e2417c26e81c10825135e342869f05c219e436384d719790d161a2898e87a737f46c181a31be10f1e1e983c707c10d9606c83ef06c9157e33390ec8a83018426581d8879f05fc74c836baaee55e2132ccc304c90d4e1d3926d28590b3628d806083b3018428d836b063e149c22f84dd09e611a422c84d9192218bc2af81d90c520b344c485850972490c19c830706a6199c40941d9863e0f3c528897714de2a142e485eb0892490c2e88a3f0a8209f438981d918cd157e9ef82e524860c4c488857b0d4e4a7c0f443cf863e0f3c84886ea86d70184293851b08be1b5c26e84f308d213640bf8c910c5e176431f86bf06d641248bb86490cae157c9a188d9180d0dae549897714de2984333830d0bd655dc1b546bfa33e005419291770abe01ec04d463f864243540bf8629a33e41e22ecc4b9233e1bb419289890dda18bc2c288030bca17b42ec90bd0c7e1afc3338f9e8bb305fc83c45c1a33e0fca04dc0cd018e00a404d8de087e70fcc83c455fa27e340a2a1c2111dad117e26d8060851710d422f41f788ae07dc14544b78d1a47d2250c09b07c111be5bb8ad288bf140429b406189ea01821b6c17508dd0d767e3891680c3018402f820108be0db428e90490caa191c21e84350c0e528c22091770da60c8488d84a1002a46ec0a18025005600b4871847f06ba17b411c83e0894325d44b8896512d625a44b3896312be14f42fd822d0bd60ea4400893888bf0db40bf4411a03630421b6c31f00c10806100805f0a3a018418f88548403117c02f851d00c2107c190911b0822110ca51831f087a02cc0bf84b70abe199c62585d904020eb45328a57144a0c340bb85c10dc108062af86670bb20eb482e87d909420db489885430f6a180c7ce82008bb3298c52a8a230bd6487a2afca4d250a297225bc17f18960052208c05f0a3a4f4c03043f3a2a6225a1cad11b04c61a52172c2f90671018617280611406017c20f84f313aa0eac2218441086a27841ca8c2913fe1a244ba870f138a1bdc05d94f0872b10d44f085ff0bb10186279806105ca017c28e83f3072a110c220843518521bca1f9c395086a1c341f98973096e10421f9c4350882110c33b887d10ae0c94a4186cd05e2182c19c93530b0a20cc18389cf076a208c31489db12de240c4f2439582fe25dc4e381791d310186172805f0a3a10d403083c30ddd018621a841f072a1dc421a8441088619dc030887d10ae0bc43668833232216943808307139e157a1cac9d712ee278c4f6910b0fb21ed41f994f085cb13cc1ca82e500be147442ac17f1d32102e0ba817714bd0036006840a870300341c04853801a38c2424c00d1b1521160068d9a884f0034213483f801a2be2049c00d0125039e00680e6906300346434825801a403217ec00d05f912460068490901f003470547ff801a4d3a3fec00d255d1f960068eac8f3700348704775801a381a3b9c00d1bc91d6e0068ea08e6b0034a33461d801a1872391c00d1b2d1c1e00694fc85f7003417d46cb801a40f2362c00d20311ae6006942e8ba700342e942a3801a0a8a35ac00d129d08ce00682328d2b003456d4687801a5002338c00d10d10f3600683cc8ccb003448e465f801a538232cc00d10a5194e0068bd88c7300345e845e3801a4fea2eec00d299916fe006940a8b6b00346594599801a511a04ec00d0139118e00684628aff00349d7457b801a23c21fdc00d07f5093e006824e8a9b00349a34545801a492a157c00d055d14ee00692cc8a0b00348f54115801a0452274c00d24f912b6006925089570034418410f801a043a056c00d0159123e0068fc28847003424743f1801a239a1f0c00d0bc50f5e0068664872b0b9402f8423086a286402f851d07e20f8422783d7072a1a946d095831ff90f864c483e087e319dc1e1887d063a2f4c1f083f088470b9402f841f152a05d421a8bcd09561f643da83f3063a2cea172c4f305c90f0e00686d521e10dae36d911f10424ad459142e580be147420f82e502fe108c22f84ad07860dac74c8177204e294a1e1c1750f7e39cc4078b8f170e2e5c2f584ed0fb21ec41e181970c7112b6172865f02fe017c28e8e9888470b9402f842308861104a418857180d108e33c82e10caa1b342218cbd025a108c282441d84a61ef2172c05f0a3a117c20e82e509d212b429d854514664b745314545a04e)) (q (ReplayFast.packedGroup 6 0x9040f687a7048645ac30190e5040a298c1248a7284830d0450a41f19b720b046ca40b5861a2572021c0b506420cb417a801b0136005c88b8329063e0cc40f88043083a4aec771826714224394122862322ee0ff4a1c404386620bd40f880b506420cb400d809b002e010c194831f04ce059c0d48240848b281401e8a1484830a0436991771f06061432386570dce0adc5068ee3215241dc4168241007a28ac8d48a2c84832a348d48a8e816b0bd419880b503e3137414540b5865a0bd400b80430662324405a81a981ce257205ac4330c260d4c2bb8a10802f0bd419680430662005c18f8329254a171c25b40178c0e0c842db8331063e0ca419682f50036026c00b80b503e23fec0738978816b099c88b86a3050208b48ed87910f1e1d9c3bd91ad035207c45e38205048207cc5e4860d236e02d425042418502099c8ed878f0ef608b43c88767235a08145e5868d02f20b1c12081a502fe3992102cbcb0d1a07b42e8853f058507c627f84cb0a6506a6116828123b61e443b391ad03522f1c2658060835308b414091db0f221d9c8d687930e9a1f6c0bc906d0b7640040bf89e1036239a416081a8802f005c2a482050c2616dc00d809b05020c8418f83310da607c41228b31179e476c3c987db23aa2b9c162925f0be21c1ca1f42c5885a54ca122c17905021a6409984491f2e1de43e082c5234a198422486ab097a505c59941f1866206da00bc2f50662005c26e8060802f15242db801b01360a04190831f03e2005c33041f196662f3c0f7c17923b23fb200bc5490b6e006c04d82810642099c17484bd098212fc598893b126e08b48ed90810f221e4c225844d0ece1f6c83685bb075e400412281ef03e2005a174c549040a184c2db801b01360a041948321063e0cc436986331662476c3c987db23aa2b9c407817f13d61bbc23482e88c67026c346801b050204cc0bc905108923e5c3e0454986620ca4102831f0c2612da27bc0031d3112de369928f070205fc0868076840b08148cf831f066205fc2a4420585ea0ca418f8331040a141c030853902fe12dc27b807726ee34ea25bc31f02fe0cc419085b70136006c194826702f2198434b84b7165e2cc44bc8633163112de140822d096e3f4a34bc2530a910816198831f0642081419080b70662225c81d82f50a660c7c5094205816e1b4c288850702fe00540a18141233e00ac01280810aee3d6c3118607040a08e429d44b78f221e3c3b3877b235a2f145e58b4d026612da1a2cabb0689137626e84d9192116de00d809b05020c848d08979076f0a0411690810c6a05e47b68fd310421e4c36c87db0b6e41b204dc01b0642026c1db8a99159a08b433387c512f9159e08a8c78876f1a6c17a832d0c790df619690d0813709e400d82f506520c8419882670ace1444a51837d1642293c5bc822d02f2112434b8b73273e10d4145929b01360eda34bd1ad075a1f543b1437d8c0e0df22b3c33106520cb417a80430ace0cc400d831f149e2dec0bc86970df226dc0bf91ca8d2f0cb419882f50086412407389b680370c7c00d8abe8acf1b9c323856720911286311953286fb1b9c9478647094106de21a85010a6902d68bb860d1f0d006e17a801b065a010e34d863c80370bd41948321063e0cc405a804315ba006c8bb81b701ce25fa0dbc6a10c0e45dc0db86eb0d2d0d0635086070da6504c2c183410b3a0dd43ca885280370c7c52e804315ba1a8413b82790c0e02d436b832d06520c8400d85d12826160c2cb8c1d025a2ba200dca311dc6006a021c31f141609e405a82f506420c7c19886f32946010c593813306fa0fcc8cf853286fb0c8418f8b270ac20bd419483310a021bac592854906c650341be8e5480871bcc2b08fb50c0e0bd4190831f0da607cc77c8501016e010c56f46f3863e2b7c37985611f6a0cb41948321063e2a6c0f98ee5059e2b5c555813304a63902379c60705ea0c8418f83310da6445c94e80b701ce2b7c4bc80438ac23ed4196833103e63b948758db9214a0b3c05d91bb0c3a2cfc2f680428a67018429946eb89fe076481d8e2f12fd174610d85d0816b0c7c05a864706521b9c57040b585ea0ca418f83310dd602d2377c329066238bc1c082688dd7412443886eb0dde528c030903b1c5e2712377c0e713891bae8248607251e12842b3c0e700ed02d6198831f06420ca405a8add22ee18340db82f50ace297c34bc17f1b0d159e3069177251e1284049897e836f02dc07580c7081e009c96c40b586520c8418f80b525762ca205ac31f15be17f40f9832d06520c7c19880b514be3ea452d93e30fee1c1441e86ea816b07cc2b08fb506420cc413381b7016a309c05b881d1f0616142078ea31c46068473c42f586420c7c198804f009a0144a9282f515ba237c43d81b711f90bd6196832906420cc437788a32a4a159c17a830d12f20144026804f118606dc43942f58d2e0bd495d88ec8d2f4aec4ab42f5845a0a0434b81f30bfa1bac3b287630ef6400c7be82c71fa60bd4449888f1f524f8c44542f580a2013417a456785025494028804d0026159c4ab889311da1a5c0f985fd045a1bac3b287630ef63df41638fd305eb0bd40d38da48acf0c344bc830d0d3608b4379869703e617f437587652006159c2c290f28de7549443346ef86520c8419882670de6013402786ef202a) (ReplayFast.packedGroup 6 0x25c754841d26963bfc0a88e45036a0bec781834105823b8465c85550e3a3fa42b9831d0642097436490bd031e3c3c73f84e926d10d0607f81350dc61cea17dc09706563aa20dac0971d5210740b58f0f038a03bc6ac84691c0a25740cc844a822f302c98a4097868239fc17d8f0b012e494c722409785f63c2c78784691c0a045c6ac80db0942025c08cc1b51dcd045e9418f0f1b7e0d0473f82fb1e1606bc65c93b91e123c449078119022e109419c85490a7e1aec36083d68a9310741f693b51ae110961a084248a7f0d0473f93b91e120bec785841d012e3c442328f0507124cd472284691c0a0354803848509261fcc78344a1868239fc17d8f0b1e1e11a46cf853f1e210d0625080db01aa0d02250cf0f05f63c2c23480971bee38121a0c3411ab10bee17d809712b9109672c8e7e85f73c4425c81af083a10946ac8d4f0942065c781825f274a0bea212cf0f1e22107429f8e7f1f62062c781825f2b063c242308424881b15b4206925a884b46ec72292831b7e3c4404b841d0a260e3c5c988c1090a1424283869b07da15ec21283bd261114fe20e920f198e046470281951e06097c17dc67705f514de605932e8a3b121486c451b8e5e1d4477344d3873635842ba92ec896f072c9b744a19ab23aa46cf8d4f032e4d047814451880a1962225c32b1e05054620e81511e1203dc485415186564e6473f91bb1c0a05740d7841d1e061fe477f815110ee1cb43c6813b242e00ac2428f11094e125c7838f0b00960e148cb81c5207e0344074844b23160da49ba8dec88970fb46b88f11027e129ca90441d883a3c3a16ac75305aa1f3220ec4a1083a391402784b90896018220ecf0f083a3c2428e8f10883b1144785838f096e36fc20e8ea9012e3c3c288806100a63c1c24387af197d11462288f0e896f1074787804d08a20182250cf0b08a3146c788444d8106080c1ba833b1c8d112e28f8f10883b3c4428f8f0e87770ef41df93691ab10ebe36294c886a70ff42e541b58ea21cbc92440c9a13e264204bc1af0192385478f80972506236c6cf40979e1e06bc0648f1f0776032472281af1c2a3c7c78888db1c0a03fc1388f09036a025c1d7804706a63c4c20e94b286a703240d78e151e3e236c1a98e0486e300bc9e1435386a606bc0648f1f1c2a391478882711e12025c1d7837101fe49243978751037e14442898f0b02da1b0c7c884651e0e4d5c782441d8422082c7698e9d1dc10d4e06481af1e3e10741a98eff035e032470a8f1f083a391478882711e1206d404b83af009a011c1b885131e163c3c2348e591c0a37bc78188a50e6611ac82b8ed325b637b220ec03507774a0c6ac43538192391478881af1e3e385404b83af06e23bfc1388f09036a011c6c88ed312b63a746f641b5871e0e0c1c48f0b1e0e3c14084c40f0926172a064cf11035e032408491bb118a483c6cf4109819206bc0848e7f2292396419c4109877604242538f070952121406481a31b7e452420e83531e160e14025844b036a307a225cf0b070a0404992441d9dfe080c6f682171ad6072c0fe82611e2615bc96c4109828603261dd8f0b035e009407e81090222231473f81a31b7e0ebc0648405081e3c2478385130096107495681411c0a3c2c03c80c704c237b499b441d9e160e3c0848e0501fa1072064c1111cfe068c6df81af0212231470280fd004a0eec78580c900f203b47848513071e050420ec48526490eee4388f10875f034407180c9080a3c221b8c149029e39141a9d1bb1c090d069418dbe85d33c2473f93b91e1d0b9e34385ed249d0b1e07f846b052a531a162c22b18390b0e14982091e310a2e233845908a1099e4e08e16849306bc6e8851328890916a5886e68487183c81783e1205a3f52102c1c3038202120d4c6230a71064e09882f927f9010e269869f03261fc432691cd0d9a010c31684410886215a021c1a909a6064c36682270d3e1fc432691cd05ce018465880428353134c0c986cd066e134c0c9862d0a4a09120c9c7e70d3e134c04d81d70cee5374227819318560dc43d94193889e19dc34f84d30ca21b3a04dc1a9040a026c21e81d703261a7c35b82410486143c29b42418be218242f190c88327064c26d844f0481091637084e2832713cc0c94243840a026c0e080ef0b5a16bcaae41938be210f40c984db0a5e2044472843d09b614bc0d4850e8483081404d81d70cee537432892be840b10f427983e9230e005c21e84f309b614bc2f8940f040a226c287420589b6138c20941a98c0e005c3ee405f80be14e204dc09b09c6521421e926d09e60fa4035806d00de557a04dc43d09e6136c29c40438d9a0cdc29c403d8c2a18447f24017807a45dc00b809b00360ca4190831f04ce4aec122895d0686286201ec01705ea0cb419886f90c7a00f427f81a8807b00f417a80430a0e09dc196832906621374030841d196214e201ec32925761be417a832d0df6010c00b809b00360c8418f833104ce3b8c01e82450c7a08143698341290e4974017802707c2141c26e84130775081627f800312b900f618f801706524aec37c82f5065a18f402183210bca00f427f80031b6100f600d801701360c8418f86f9065a0ca419882671dc6281401e861f040a09043d39487271a00bc1ba42058bda17c431082811dc642a43c7877b0f221d9c133822d007a))) (q (q (ReplayFast.packedGroup 6 0x32b212ec01f193905f600f826e82f7007c64d411f803e2ad2049c01f1921021600f83b280e3007c25a406f803e0212034c01f10ad014e00f847302563502028ce5b1c7a144c72b404f8a1612ba026c35d1a51007e0378069003e14942958f5a803f01bc034801f0047148c2948f5a803f01a403788a100a6013400f851f00e1007e037801f0086014c49080511dee16d42b6401f80de01a40298051009a013c1978331003e148c28f852504ba00046f680d71e9e3d5477b8f491cbe3c841f7811e803f01a4198806f012614b43168585114212e4029804d1eee007c011952d1256249c47086890c82488c905409380d201bc029804f095e024c29585b5116d024e029806f009a01c67bb8053009e12bc026952d0b6e248a037c07100d3432c034406d8d4e15ea035d48b2a0901a6026804f1b0e21ca010c3072045007e0358069009a013c00f8021038a432c6c340218042007c0bd884b00d601a402781c501250086303802310960c8418f82f510ea21e443d9353045a0a04ab7888a803f05eca92884b00a6008400f84ff0a0205f418f806d111a221c440887b06c605dc747406d803e00840be804d009e361ca92817b0c0e01b403785250a461be417a832f29b620320bdc17b2946014c0268f7727a6181c01186d706420bd43ee84b082f701ac03481c52a561b849e9952500a60134027817b002a156c508888d111e12f47a38881068e15720bdc021003e0c7c0bd42398c0e0f82011c84b00d601a40298021003e008c036806f04720c744668013062a477489386e7025e3ee4323864f2a1e16c40be830504d254e211cc2390026233211cc8cd0ade47744258069003e3ee4011806d047200840bd806b025e17bc368806f04d20c94a928607125e16c468183e122b23ea4403832b15a915be19088d5119a228c009856e8ab70134027855a8b6f014c0278f57270a3d2a2b7c8a905da231a258c8732a4a12c44ab8929127a15bc85d44b1915a22cc02684b111c6448c47545b580a6013c9144581847e00022b7c8ed12ae07cc486456d920e238c0f989328acf182c132455da0c221fa2adc015110d12c605d825c89531f94a8b448991ee41e2204ceaf1c9206847414229a3d20e9c817821f0d4a183c3b0844f279e05840428409082a030c1144409889e4f3c0b091e90d4a183c3b083a7205e087c21c808486a31a0420e4347897a442c3eb87d30f861f84a1b8488868352a436e43358a3e0b32117c4af0962113ca4b916683ab0cac739400da542003428583210bb1003603a92bd089e19f400684a507fa10248ee85ef0da2200c41f400d8a06349c95e844f0cfa1b440ea83d70c52108c25480750bde13e433e86d10dce477412f86b9001a42f4699832b06520c9c192862710621bc45828d4b047608bc1a8821318b209ac9b284730eda3514398812124924eec0808e1e83ab01d42f7844f0cfa195c37381d5207e0cd48cb8777218e24546e741d58da217bc00680751a4e13e433e86b90dce140c32b834123ba000c95e8347089e156c25984cd08d2134419483271a8a189c8b88b050de236042ae8d23064a08ec13581d50eda03f4904455b8cae045419481d506490d1e03a855a8683113c36884cf068212cc1a386728ab7195c28185ef089e16f42b38003099e226c2ad45678bde113c42190bd099e156e2ad90c52b221e2a2a4c0e917f114fe85f901d134913a63ec88371f1d0bf617e87348943393c0d08eb688c71b442f785b487a700548dd83d2889739cc7458195032e37c469e91bb25060052212c31f000605fc509441d8ace12748cf428d86260a0c14643bb8c5214221a0c6b10a110bee153846285d30574143d1bb02760a1c15b42c39b26048212ec8ab04ba371419382c31b6a34746e5819710950b0e12e832f1b890976028804f03e2228a0dac6090f9d054615692da812f4a0c0864001812e3aa40a88e45083a00040da8f691cfe0cbc77f814b1e2203a40238cb9207e0cac5fc9599250611447818e051e1635647848dad052600dc3c3838f1e26462c6f68d6b04c2072c8b141b59e223c3c04b8ea902a2391412e8e05028e4f7c20e919702fe06d478382c301ee4ee4ace827128e635647858dbf1dfe0a940698385058e078c76942c3812e3aa40bf8f0905860c7496742c3836a3c1c1c180971d520544722825d1c0a051c9ef841d232e05fc0238cb9208a0cbc195937f086e0c0477f82a51e0618a40fc8ba705863b8212ec1b51e0e025c75481511c8a148446d847308d23c247828f0b1ae20eec62b41b59e1e025c75481511c8a10749bf8e59086e465c9ef84850926129424f8f03065e3c2c1d78eff03f205347028ee11bda0a4c1608d211dbd000604b8ea908963c4420e80971d52097470290af1ab20c1c4ae8f0f17f203a40b19111032239fc23a8461036a3c2c784838f1b7e03448cb81511c8a0534023817f27ca0c7432586f90ff207e42858eff1dc237b41f682c10001097604b8ea9083a06d478581511c8a0bec781825d1ab206644b682e905260cbc77f42e9823a25842c091d3097a25ca12ec2fb1e0600dc04b8ea9083a465c0da8f0b02a2391402380ef26964a0c77f829306820b04770907f04ba07e478986cd063a0c843c390bd208a063c174425d812e3aa420e934b1dfe0bec781829301de047412e82b312c243e40c78e7e84bb) (ReplayFast.packedGroup 6 0x3a3492091bb1c1d09be1cc8e8d011607ec16a8f1700ae05741098217043a3c0c79e80cb04de3cba1ccd39900ad0b56197805683f7015c8dd8e0f1d1a30247db810181de2412065c71f1e4d015e06592ad00ae114c4ae4057819640ec75c805710e2439466c8e8d0346372c3cd833880af032c95682d51e56032c75c850508a63c5c0aa81fb1e660d9c1cc840f2632202c91a92e11e4e3cbc6b2810100ae001a1ccc2d51e5607ec79983671d72032c282845300124b8408041fb9d723c5c0aa82d51e56032c2828453266a3a340fd81bb0e9e1c841cc8dcb24560fb424d439987324c8c016932683f74cd4746839901963ae40d1932703f6372a16ac87101964b8479983851d72012c065850508a64ab4080ce0f02023cca10ecf17041e105a080ceb9006e055c4ad8f171d72055c0df82d50439032e75c850508a6121424b84a71e663cac0ab804b070a46ec70780370aa604046b280cb1616016220bc4171dad032e799838500963ae40ab90e50aaa3ae479990e51e2e383c0ab80010196084c44f82710e66490474645559e2e383c01b8f330c463cf4a2d821723fd04062a98f172376383c01b84971e66129c795838500963ae40ab84850a0a114c2aa90e524ea3ce46e593b91d1a04040d18d9d1e06188ca2d8cc48aab383c7998385090a4c9407e8101241e3a322a9c49708a63ae42a990e522963a344ae81a32292372c012937c8aa7114c24b8f3900c2261a2a2d0e52b063ce2282c0e301b603547978d6524ea372a229d1bb122e433478a43878d520a3c0014367871e087c91f8f2e8197372c75c8f170196068c80a8f3b1d1a04449938f331d72000404480350426038474d8f2b124a1c6405240cb811200040aa80e103721d4484780a480cf05342438f271e7a0e1c01a804708a63c0c282884725d21e743cc878d06ce0ee42b085630b160fb477580cb00cd14160238f3d1e4e121c0a684531e0612e41c380350a0a1e343e484c528b6163438480db066e3ae2282c4531e060e1c01a8367077215842b185870b120fb477591ff0197032c0698dca88a70e1c01a80dd042a1c2c38491ff0f3e1e34423858706cd10be07180d51e723cbc9838dca882f3c5c10482171dd62cf479e433f8096002498c8f2a855f154ca89421f870a0e2c795833f1e4d045679e85730396155410f8cd901fa151408a8e8d1ca20abc22983d715d6490c9b7856112863ccc79583f702d2068475c42af99b215cc22982ae882b35b4920435785ba50d415a40ab87621a041ad909720860d5c055865b08fe50f421685a508324a0c28294a11f72124c71a40ab815601e41ad943d230215fa151c5f50d020d6c96b82a31f0902ae2fa868106b64b5c7c280ab05472e8c2bf40ab86b617d484b868125ae10bca1d928306ae410c7c283b103be0a8c055839b19c2105420b86130a1102ae1ad85f5212e1a0496b842f28760d5c821806f015616ec3618504885f0e94217806e854717d4340835b25ae410ca1d82a3207e1652151d0970b4e0d6c2fa943b1f0a077c1ab868125ae410c84b806f2abe02ac2dd80710a0a1adc15183388a0b17d4a1d92830762497c6e3841886af17d4340835b25ae0d5ca1e85050b6e557c863461da07e0ce2282c079025a4bfc7dc449d893a141228ac3bd017d11ee0b1806e83eb00bc0fa42e787aa0e7407981b505cd0fde9979265090e0d9a0e8c33f07fe49cc9b7857503a20fdc1f041fb805a4c8a031c22d061a43da007c4fb08f5002e023820f052a2dd400580630e66003c0fd44f19a6234740d28d50857f199c2788fd90b0a187434584bd0d661b64413882b239e1f0c15f851489e3199c40a83b50e0213c482d461d8bd6179c4eb909713ed13fe4c686670dba20847d0832112f252944be44ef8a560182267c43d01361b943ee43f580262ae2082c105020213ba1bbc4fd1f0109d61d8866482673cec70d81991af1006e0998fbd003504ce19081328037006c5d24133953609d40998b6484eb4f4c34d86d304cb13fc1bb41339732297c05d8ba10d3204cc6b183f480374f4c1ae8bab0d361b4c00d8a5f16ca09945cc911721922e845c8844922161f5c3e191b5234a2d1425c91c084cb14441f6837684b7169412d40c3876610e406182751fb6099215fc2bf20a112ce351904923ba000a1bbc6770a0e113c26786b121a221f433884b30cf20dda30aca3105da28ba0c7c18f1d6d16d607686ca8a2f076429c403f807e18142da807b0a2d00fe3028441007d184666185bd2a71183e27e82288c1b275403b89d684530dcc11446038bae173c07684aa8be709e41d945e58b361a748a145e390423d9c37a45d9802e43222e8c6670cf50cd600b862a803f007c19a44dd803e1372166c01f059914ce00f853280bf007c02f4205803e0812231c01f08c5171e00f86488403007c1004541803e150226bc01f09ad11c600f84708a2f007c28b41d9803e0762030c01f00c1117e00f845e87c7007c1f145bd803e34922ddc01f17ed168600f85a08b6f007c6a145b5803e4b2a018c01f00610bfe00f82fe8adf007ca3a443b803e10ea2b6c01f0c390a7600f829c8863007c21844e3803e138a2aec01f0e8d135600f84d48ab7007c2f94501803e252225ac01f10a112c600f884e8767007c65e4363803e18ba1aec01f0fbd0d1e00f8cb085eb007c657426f803e)) (q (ReplayFast.packedGroup 6 0x42610a83371e05040602b8e5107362d9c6e581a71d1a4dfc79c40fd85a23c5c19b810881eb015c728802f1c1e03fc98d81af00663ccc02b8e51090e3cac79d90150342103c7468101227100ce02b8e51005e383c07f80330a2203d475c824f01fa4c6c01980f5005e34a400f8f3a821300041038215041a3bac79e84b71dad03f601980f51d72093c28880571ca200bc7078147006e011c80a81a104aa3a34613800101fa256c07a8eb900ae39440d08e8d022a3cbc79d901507060e2479581091e4d03f6103820d1dd63a7476b40f581fa00ce0198f3a81c70b04105403380663cbc02b8e51005e383c0a38037038a0b14071816b259e372c79c932927be465c07a800108ca3c9c1c481f926a23baa071c2c5038a00cc79780571ca200bc70780ff028e00dc75c80e3202a1ee489c82550002103c0908f2b0e661bfc103820d252d038e0198f2f058a00bc071848b1a524a0c6e5813702fe0a2c28440e380663cbc75c80e302190b160198f2f00ae39440178e0f1d1a0b1475c80e31cdd0b1674681c500663cbc0178e0f02d60b144ae95951f6d0b1602b8e51005e383c07f8147008e069c6e5931124260cc41978d651f6e103c0008f1701be3cac109954a838b015c72882c502d6071421b8e8d034e0c8a0e2c1c512b90c8e8158dca838b0b140178e0f038a3a346048fb701de2df20e2c2c502d600cc79781c501d20c8c09b8dca858b00cc79780571ca200bc7078eb901c639bc74682c51b96405409b832382fe0c8c28442c580ae39440178e0f1d72038c11d80ff028e095409087330ede095c13080011dd6081c1354255805e076e941848a839f00dc989905700061ccc9bc413780ae39440178e0f01fe051c2428493026e3cac39f838306c900ce019959b1d7100ce0198e8d1e72560c6b2802f1c1e1fa41de8dea827f3a340178e0f027e3022019d59b0065046608c8d64806700cc24280571ca200bc70780ff028e045409b87390e9e3ae408c95371ac904669dc8f38822b015c80a82711e7500ce01781190066073c08a8f3a839f0e8c00992548233566c026411584e2015c728802f1c1e03fc0a38eb9202a141406840339e7609c402b959d1d7240540198f38821b015c728802f0232383a068c51b024100ce0178e0f277213ec6b283bd1032439a017c033005e3cbc07b81ce805f043408a8e8d03b6034401980f5000203a46e580ef1aca00d49518f33071e09541f6807d07de3cac1ba802f00ae39440d3807b058a347c99d823b03f23baa162c03303b603bc6b2810d022a3a3406880f5000203a46e5803525463ccc1c7825507da0fbc79585cb1e4e0efc03e837506761c943d0831684ab015c72881a7020e4ce4392873d27964cbc10a82071e56084679e820b9fb63baa0edc033039f3ce45f18f3a82cb150c79e41019b4e09840808000822b3ce4019810d26fe3cea086c033021a4a8c08a94c90d0a459c2a5803302c6045408692a329921a148b38151271e113c0e280e91e7605fc1d7831f257a129428584fb114e50ea0a8c52b2221045679d8033022a3a340b28f2b1e72129424f80571ca2041c0868f2725463ccc1c584850066058c66c842702a21a143ba81cf091e3b5c39f82a11e2e11ac0688bf882cb3a340868f27067a015c728810725463ccc1c5814d090a00cc0a881cf197e0fdc39d873f0e861e7c3d687d1062e0d3c1dc84c5077a161c1f684211e7a3cbc07b946c82a300cc02b8e51034e2fe40748dca822b147c79c403380664a8c799403380663c9c086c4731e7100ce25c8eb91e76141401980571ca205241c5810d1e0603c408a81db1e2e05940a882c5096a3cac8728487067a2fd49b88e8d077a48f20a8cf3d0422082c76b81511dd5076e01980f119b2085c10782091e7a3b5c77581cb04aa1ad47eb410d9d72038408a8213021a3c5a08ac4b900660d9c79d854500ae394401d81db14223cac9c09014821b085410682071dae3bac1568115227900ce79d80571ca23ae40a48d6501b63ce423484731e663c9c1c5839921ca0d7c746810d020e06841e583d9006614dc795403380020dec0198215040e3cf42ba8eea8067015c0198e5087b30f2c79c84690732439479984731e4e0e2c75c8d6501b60d9c79d80571ca2052402380f907b2121c79583fd072e188c1ba856f088a3cf419d8f17077a085c72343d987960d7c0868984879735941af8e8d1d72015c72881a1021a036c0a4851c86bf3ce4234839921ca11cc7938f331aca0d9c79d805711b6372c80a83cb0a0e0d7c4ae43cb80ae39441fe939307950d7e79d8f3908d211d41b38cd906be3cac2478d3721a2039a1afc05706be471434f80e687970fb41fe93550e563caa1ccc36700ae0e641b3810d130d0e6646d901514210d9e79d82cd1e710d4e1a98f26867f0d5c037424f81c6093c79742d581b610bc6b2426f8ac63baa127c0db01aa093c6b28dcb08564832127ccd901c2036c06a8f031aca372c906916f07960f64127405780ae3cea0fdcfb71d1904feac18fb68203081c77540fd8a523ce202bc87100ae03f40808d6501ba0cc478140fd81fa3594080c05702023ce207ec2d51e2e3ccc0ac839903f63a3402b815d04de3cac2538367027e4b8401680fd1c1e48fc7978415077e3c9c19f821d262509be16a8f171e6605641c28035009609bc82b87330732) (q (ReplayFast.packedGroup 6 0x121c0748bf90a22034a071c0e92052058c195805700ce46ec019832f1ab62fe429784310802101c25780cb0b6a121c2e7830501c6089415a928f15623cd2071c0570d9a35d4356836c81bf03a40b1832b00ce031431c86470dd22fe42968523065e1364102927f044a0ad40978025018e0c7455d8f34818b03a41958067237600cc5fc864f0cae198c3ff8d53220e15ec192836b018a037c236852d07ca35ec23740df85ea193c2888057210a032c1c2848701a705d40a940d181d2058c5fc82612426031c0138025025e034432b8283220e0c92068c32b2a29032e79481911ad1019e5fe819119a901960bb834a80b31a7c86740579ade06447984033806634b201ec3a70f0500ce0c88e4c805f00bc01982d51d7100ce0178cd90066372c06c80d301ae3cbc6b28f031e72186c1c04033a50600bc6b280df1e5e336479d84050a4a40fc32c402f80663ccc02c803d1e5e3cec1c7851100ae39440178e0f01fe051c0238065090a121c25e8f2b00ce0484091828f0006034478b86cd0196038c41740d180b200cc01e832f21c9032e019802f059208248608429103e3baa033c0331e66015c7288065090e3cac242803d1e5e3cec1c7802f1c1e051c01b804719b21ccc82b80671e2e0b1c1048213042e3b5c7758f031e7a072c2ba8d61081a0abc7b0824b07c1019e02b8e51008e00bc7078037028e00cc799803d1e5e0e3c399905700ca121c795848500b2439419b8001042a081c108406580663ccc02c803d1e5e3cec1c790e50a22015c728802f1c1e03fc0a3804701da019439687370e721f4476f84c505a24852032c0571ca2011c0178e0f028e03fc0198f3300b2144401e8f2f071e3cec07690e50242048c14780030d5213143e487391dbe0b2c90a403d9e7600f402b8e51005e383c07f814700ca3ae480a804d01a1019602c851100ce0194795839700663ccc02b8e51005e383c07f8147008e336407b8445077a032c24284bb0b960dd41bd8fd11e4e0cec302844d1c8e0d34037879902d21cdc78b8123042e0a3c86088251e79032e0328f2b072e019c02c851101ee11141de803d1b96015c728802f1c1e03fc0a380cb1cd604840d387331d1a1c6c9c481188197016428880f700663ccc02b8e51005e383c07f8147008e03d407694731e2e084c10b8f030c463cf2032c067007a016428880331e66015c728802f1c1e03fc0a38047070a121c79d80ed019603dc0328f2701fa04041de841b0b861e7c14787cb00061aa4262410181ee40fc22240fd80663ccc02b8e51090e0e140178e0f01fe051c662927705860ef42c6946d1e79032e0178e0f00ae394480a804d1cd5019e01e805700663ccc72880671e56121c1f68dcb005e383c06587f3202a03dc79d80590a2203fc0a3804701da019479383b90f521e3439787c90242048c1c384c481db00dc8ff86a9039d032e0198f33070a3cac033c3fd1e7500f601e8f3a80cb0e74076403d80b214440198f3319b200f41bf838f08a23cba01ec059006600f479580651e5e43940338437259d019e07480331e66015c7288487005e383c0a38037008e3a3406583ed2506359407e810101060e840338f3d018e009c08487090f1a07e413783688213042410e410181fa00bc70780571ca203b446940cb81d2015c728802f1c1e51749099235010e35947db80cb00ce1ca4076c203043a05a403740678476015c728802f1c1e051c01b804707423cf43af82571e0501960198f3300ae39442888cd9080a48d42288d65073a0e94033403d80b200cc0178e0f00ae394403280ed007a3ae487282711d1a0684735403d80b20194207851119b203a49c0889928ba43746b292131d1a026401e839708a100f602b8e51005e383c07f8147008e33647978f3901fa00f41f083db185615442ac8165262503f602b8e51005e383c0a38f27077e1052076c065081e14440198f3300ae39440178e0f01fe051c24293191e4e0484399871b0f4603b479790e5270251746b2808726c103b607683972706111419d83bd062d01960198101022a439202cc0331e6600bc02b8e5100ca016479d84871e5603f40ed8115805e383c9c0889903f50406138813e81fb019402c848500ae3cec07e8dcb1ca200bc08a81a71d1a4dfc0804115805e019479d80fd1422007c086cc0902034e3c5d440fd805e015c80a8d29059a284202cc06500663ccc02b8e51005e383c07f80f500b232fc07e832f202903f6017825525063cec0748ba90a3e51ca02cc06501ea00cc79980571ca200bc7078147006e011c02c8f1700663ccc02b8e51005e383c0a384c30f921f2c39c872f1dbe0b2c9ec40f580663ccc02b8e51005e383c07f8147071e0e2c1c98385043e3cbc7938f3d1e5601342de8f1701ea04e439d872f01fa430484c40fda67a3bf41e88ba881eb015c7288cd905820744775406580ca00cc79980571ca200bc70780ff028e336499281211cd60e3c1c58393070a087c3968f2f1e4e3cf479592730e720ffc76f81d11dd60b0478b85b50b7a4052032c0331e66015c728802f1c1e03fc0a38047090a3cec2438f2b02421ccc0329337261e0d4c797406580ae39440178e0f01fe051c09087370fa200cc79984871e563cec2428cd900ca132407a8eb901fa4c0c0808f1728b6084c104839b1e063bac7e884d30496214a080c1011e7a) (ReplayFast.packedGroup 6 0x37c19c8c1309c6006c11d8325054a0a0c0b183050213444466140df84760c4c00d83248153166c316406780820c4c825401b80260c841ae831f036616142cd8067003602a44bf831f0366166c009832106ba1614033801b01522a6c55f81fb0fde0ed47c640a98152037c4bc830d153206043a5848c81bf43bc0c0866d22da25f40cd898a81532a9406f80a9159d037e4db819b13f502a60b98ff50f261f6c7c6401b8366166c2c2831f0642004c4ae801b0152293c5168a8f0816254a054c01b12ba019c1de831f06ba0c84009830d0242042400dc0670366257418f835d0642004c54d801b1482296c2f581fb0cda1fbc38083430db5019e06f84e30c0e0c7c34d8041002602a400d811514a617c431580f72b3219e4033411581be06cc18f80a90b5e0cbc34d8607008206145af85f1022a18aa0c2c31f01520c8454d859b03f62b743f787f50fee17f40f9870120fa1c14569831f002602a400d83211536037c271869b0c0e0d7402090c90be218ac20f80f72b3219e40c28b95068a430a0c2c0bb1fed02a606f832f0d36181c02081850151066e140822d041502a60cd8281035602a4116835d002606cc2c2859b03e22744105c5fd03e642fc4a9877f0fee069ca5341f1850208b40b98953178655bc5df419b835602a41ae801303362db45b4866d0bce45b44d641b39ff2037a0d5c0a9045a037c271860706ba1a6c02080130356293c5218a490cda17c42f3862b01ee56644ae86791f5609fc51741ab815208b41ae80130502066c5368a670cda179c7d5895c8337037c197869b0c0e01040c2c5f1296e18ac2d7811592a210ea054c321002602a45168a1f02130a048d0895c81530c840098109050202a459691a112f102a6084828101be138c195832f035e1a6c303831f06ba0c8402080130be252dc31590b30b5e16b4a3580f7122a56644bc867902e6265c1778e430f261d243a6819b0356037404492990c2e02a43b5826a82130d74190804100262c6c5908b1f2192179c58e83ad128a25e206fc185063e004c084801b06ba037c08a8b6303e219b48988b60822b061418f80130212006c06f811506422a6c0d9820b0afa20a483a90f503f716142cd951c83670c7c0098109003604540c2832115360d7434d86850d8e16142cd8add217e1fbc38090fa81bf037c18f810915a504560c2831f0026042400d80df05920b840d9841f15a6082c2be811503f5082e1ae8b4303e219bc8988b9c83f70d74877866d0afa44c441487b107820d240fd81f1168107ee14d811d263e2b5a0d9c2e105920c7c19081091536037c020862d0b0a166c56e81b30f6e1df45af41b3864e0614020862d0d864394170831f0026042400d835d03e2145c5cd8b532261042618f804100260424183904b0689061618f8041060e412c0098344821306cc0c2810901be0c7c0bc81fb23de1e4c3ed84ed03e20eac57341fb863e0c8400981f1166106ce08480df064205e40ce8faf2022468c58d419d8bd630d20c2c01306420d7406f8109030a067432182810366120c59041b3833a18dc009832106ba037c0849131030906766198108830b06145b6919b165906160c2945f16350616a2f8b2b0cda06ca084c0df063e0d74190801302120484505828103e206140ce41f18d3641240eb850304c9067653e8a83144a19b4a3f418580260c841ae831f01be04240908a0b033a2572090ca4f143e290c5208a49045a19b42f590c321620456410864315e1042618f804100260c1c8258ee281bf010430385f10c5610fca5b85ad00d20ce434d809b2092432418f80130a0e135c18d4067863e019a020c01704ee09cc1be81f10082037c1988279065a04240eb80130a1206140668329022a07ec090820b0d9a17cc0b7903b15663adc6e481a31d15082e8cf8ab307bd04862e0812083f7004c2c88f3b19ae257208cc0ff1831045619481fb04f209cc0eb81f106fa0cc413b832d021214240c280cd01be045400992e10416284408c812084170f7c2348577156507ee13c8277065a188c0fd41f1822a0cc413c8277065a042480f41db9b0e257206fc32d01be07c4198827904ee0cb408480130232076a0f8c685022a0cb40eb85f103e2082c30d862307a20f2436384e507c2195c0e682b8841709dc19681f1054a075c1be833104f20424284811503f618641c0811902fe15dc56a898683f7046436641f1865a037e13b8279025a046406f41db888e003a0e8c0ed12f9073e98b899083974bf46ef4137887e04da018c2f700610716845873481eb1a0407a41b5a94612ca0d4c3d5036905ae00f84fa82cb03a45f141538bbe180a0a3c229255504fe29384ee8273096c67c413781de3efa018c3030061048e0f88dc4824346642bb411f95d21694931411989be13840374115866209e413b832d02120df49194109823e01840d486cc81fb2b3c554830b157d03d61ac82ff1f2503b655f830d159d038e2b58e9881bf17cc36640d3a3021ff2068c64f1885032e1a2802e818b04ec0a084570226194a033c6d71dc60c6c0174033a5063a5c019904e80af101c34a860307f500ce814803301a203a40b1832b00ce0cc45fc921328ba0c841318029004a08cc097868500ae148c062405780ae03166b981911e69015e2878c4922cd00ce814832b237600cc06280df00ae038c20780cb070a))))) (q (q (q (ReplayFast.packedGroup 6 0xd401b802d1a56434c9ff80af87ba3862016c035007200ec057802d025e359c6aa8185056211cc4c3833123f1061601c8035025e355401d8d67015e227423686cd0e4e2bfa097c1e7015e00b401c803b025e3b649ff83dd1db504be34280f1277a0ac4153918127fe00bc182911915b102be01c803b015e0ab476c82ad025d02be0578fc900aa0cbc50892831b0d02be01c80351aaa0ab401d8d6708e6261c1978fc9209d00b601a803b0422359c0c280af005a155c10a8163222218b210ac211006a02bc02a8d31142213c46a881a11a7e0b9466d4211815e079e5089283215e01546638d86830b02bc01a80391aaa015471f8a11215e4a0c74f81a51b6d02be01c803b015e3b64097c4731db502be0578035007200ec6b38d5505620ce40c2812f238e472449692e11ebe33ea097c0350076359c0c281630072355415382b118062bfc39383a10aae08942d882fb025615c49c582e919f624b2016c987005a079c57f8003025e3c8a0f3c46d25321b32097c8f3059e2422016c035007200ec6b38ed9130e00b405780550006284494190af112d02be15890af067100b601a803b1ace00e476c802d056242bc825402d807600e476c8cdf015e0af40f388e9025e153401693450d3a3cfc45e41e7807600e494c8ed8815f084401d80391db2079c05782b10c3908461ce83a10c59079e15680af806a00dc041808100fa079c013802b025e434c6958355015d07268dd8fb2838b05fc1b68e98831f06ac67e4189a93a133a0c1c3712679001e77a8f0d1ae607241038dd720e2001a0b7c89712b9001e72e8d731e823b147a68149000d024e0b38093074e09dc280827906de13740c482a9250e005c286412980820cc404c818309ba039a060c6d30471026604c827700820cc40c180e70a72188421e93770c360d1c0608129024e084413b83310082060c07380990a720d1c310843d26ee186c0608129024e0c4c0e2904e81830cc40608c2f0666422c0b78111013e0bf2094c277066201040c180e7013214e41a3861b087a4ddc3108129031e084669d908b07e1063e13b83310082060c07380990a720d1c09492a10c3610f49bb862106361b541f8904e83073d6c04cc18301320cc4020820d1ff9062626884cd0125060e1988041041a4ef42f4809981320cc423480611422010410685770662010410681832b0635e474c81891d91060e8458099066211a40308a1108d2042c1988041041a15dc310861b00c20ca40c7853b03060f249f2841108c613ea0c7c303038902661988041041a09cc13c809923760fca04cc09906624ef41948f14830f17c49ef908b021611cc91d80850a760f9a04cc3310082083404c801523760cc41948916816f112c1e98187031d0266108827304f24c4406380b7004e009404c8463031a09a2108c33109ba0182106c01f01cd060e2bb81830a75082e8d5831083f723d4149800c83e30cac60441b38a463d6a0d5c4e30336110c22080688337018429c405f89b6017a0c2c4691aed051e0a381850042263a0c2c14700ee2642010c991063e00820a3c147003206140c0835b1cfa260c948898d0d1252d44c590970b0a199ca948959106a26143d2844f0ed1061600c8547030a22bc4c790ef0cda45cc812900f130a260c41090731ece40c44c54185a13e00640c289830daa06ca0c2c5ff131a128c4198701201e263c95e909e828f17dc4c740198032264418f84f9028e263a0b9c6670ba24acc2c2909721dd051e00c8021932225744bf832112f20edc4be401992fa008400c81851306051c877817303010616812929121dd05ce336921c804325f400c8693213e26343338f7120ca05c42f881730462182c13a855b13060084182417392f240dc90e883721de41d484b94b50b0a222200cc4f9131d003600683f50032066a006c019133606144d4800d133e269c8139025133a179c4d1929104150066a78800d133e06144d492bd134e0064813899c803300344cf818513524af44d384e9204a41d42f389a325222ae4a948835212e52d43d2858502e5003600681ab133500360c289a9001a268422486911fd6208400c899d041a269c8ba900f04222ae200cc185135200344d0844922121f6c41c8f65133100360c289a9003225740d5899b02fe1f8c00689a6835707ec0c289a903e21b5495e89a709f60ec432f897903564782108c9a3028f419c0554019830a26a40fd844f028e269481888331efa0ed44ae81f1133246c44cd92bd09f602ac00c41fb83e213d410889a103f6266c0c289a9134e45fc4d2868f288108460f882111572004c10a89a6842306144d4917509ea269a0fdc211030a26a410a89a100862ae410e89a303f619a44d2421d842a13544d04215830a26a48ba9173157219b467789a284234af44d3420d830a26a4009820b84fa2ae20f8cd0903e107ee8bf89a10bca2ae489185c9133907c60c289a90dea06ac69389a683670904a1f41ab90661c04807900b13460a8c4ce419b830a1c544d4418580ee0c844d3895d12f20c7c4cd83b7133105ce29f8998824307040e1833105fe18b208ac3bd0cfe04540d78173022a06bc8278121251d05ce9f88daf1f65045608a8e9700cb4af403241159d8e19fca648115014605fc18a8ba882430c540bf4115877a382476340cb8636032a066c0cd0c1212aa06fc2e10082) (ReplayFast.packedGroup 6 0x2ac33282428133004c5678099017f2b343df897c8133004c5679025204e026487740af95a2004c567917522e62b343368181252218ec560408380262b1456780bf158202bc5618173010502fe0098acf22464484566866d06ba0602057cac50106004c567904d0ba1027e807920723f606045668099a5222b02009d2a1002502460a3898080af015c1ca408380362b3203bc62b24ce13ba039d39924a614ca038c6dd0dbe18d431b85b900e60bca036c28317b5019e1c793ca80cb4cb43b9853b0c420f54341405b829e045a00cc0190027019c95e817f00b64774009808280b701b495e805b00ca17dc968406d80ca01b495e86ed00264352036c06d116a0192036d2bd157e01947b28833076a3e34033d2bd00ca004c84f406580ca2644033806d00e201945814071a57a4774009851102fe01941b584f680cb004c0388077257a4774001817f00ca3a62038c06700ee01b627a811480cf4af403680670bee01c2041c17509ed01c603b807101062e347d48a53002644945c5800302fe06c40ba81d4810701c40418181060e016c0099125000610940bf9177064202640488a3314d244ec5104099948602460bb81b103a9020e7d48b49061200ba038c3190cd501b603380770a8e016c00986d123ba17bc3038129036a189c3bb83a50bee2b9c9508425000612f48bb8245209216c49a1832b0b6a191c03f8be7018a15e45218a33059e3c72033c5f725421b5c306801323ba000c95e83ce80b7004c4c692bd00264a848ee80030389006600c84fa809f136c299404d89fa0dcc307944f095e4a042e3403f83c203d4037400f800e00fc007804d1986049c16f87bc801f001c01f819b063e0a0c026862d00da330c182918723be01c402786050aca1674315923300de17c49f8816b01f6016c00782ba80b7001c14186850daa11841eb857129f6027a027c007007e066c0338283009a330c182862d23be1a1436a85b100fa0e841cd805b009e11848dd90f907ae0fac353816b095d013e141804f057501c601f8283000e013466183050c5a461c2f682ff0c56431c2cc913901f6024404182b70576077c2ab80710d5e174a041c283000e01346618cc7060901b6041807b0132236201fc067000e013431682830d0a44fc01f816708ba026403d806d1f76340a036c283000e013401f8cc3060a042c831806c813f0c7489c406d809a00fc2348f5b0506001c66183050daa18e4342842300d9026603784b1119d01b6316850f203649c4275403f809a44fc0338283000e330c182862d230e1a1436a82b711b205b48a5806f007e497c211849129f60c7489c816f1d663b2201fc283000e01343168cc3060a1a1436a803f00da14d422c901b24e20f5a036c283000e013431688d9007e132c89f82bb081a04e4027d3e503d100fe18e8d7f000e0134661831f09960a0c31688d9227e0adc0b6806f00ce0c14027801f007e195428786090b06203201fc28311b20aec342806d090200fc0fa924c809f0c748c3853529f613cc89c8ae4809b013c096832d009e46ec14182b5025209e418e91df000e1a14026830522a6024c0cd8099003202640b5816e813354cc4c3405ba2ce48ca027c283065a0ada026c3e30399001e34286e7063e013402d8007085a18fa003c31d2236013418f801d04a60a0c0038305009e03dc198832f2a7223d415a83a5044a11ea027c02f1d923a640c5816e800f016c026831f0d0a1b9c1418099000e0b7c21d863e800f016c026831f003a1a14373800711ea331cac7923305ca061c0274099a32e0d5a02dc04d063e0074129831d000e0a0c2888435088210f42388533027e446c15a8331040a23bc90c8203044a3d7472f8f0d1ae63d4c7ac814d052e00d4964401d803a1422027c5332071013618f8007009a0a0c182804f088610e421f91df0132426c28584fb045d013e04c8283009a0c1484d8007009e0b741ab88f50a4244440a88435045d013e04c8283009a0c1484d8007068e01bc1cb8433009d013604c82830d0a08d402680af07c6079402d404d8506175c2e780990256013407b832f00de233ca9c404d850602640268357068d01362eb82830132173c342817b02561a94026807b013d01362eb82830b9e08d409586850dce08dc0268007087654e419c9343017e0aec2ae8c6e817f0ab4007c0bf001d04ae1d28626813f0a0c19f8099813e08c40a9800706060b7c152815b02c60ce404c81da813f0a0c18286d505be0a940b182e5013e14ea093c283060a452c0ad88f4813f0b7c1528127013d013602682e311ea058c033404d85c2013400383b30d99013607b8066800f0a0c0038f8b07460a0c00382b702da0aec111806f01ee31141a386850daa139c211849d009a05ba003c3a305061a1436a8167030604bc234818500de0d1c07b80f32b1211b40958423093a124496081a9060a0c748448d731e6a3b140cb80068353178411b823505390616141928906ad060e0578500825f4a2403340af844e18c204bc0971b0d00b601b8035005a434c69580af006e00e40168e0121a6060c2ab8559025e00d46958ea70c5a189c1ce81a8830704bc01b8039005a380486982bd1c0606140c18c2b1c3a20246fa8e12830b00d401b802d1a5602bc869412f825e00dc01c802d1c0200d469590d3187200ec8ee89470a9e155c173862c825f)) (q (ReplayFast.packedGroup 6 0x14447588ccb0f3637140d18e850a16100c0a386210ad9051e7258eb11f5a06846138e84820b0cb41988eb101b6051c0df8751211e04120a3d0332376345a082d30d014a3a140448c271b89038e21a8241241a311a051ccc30c0a212202fd28300be201446d928301c5013601280c6808b0f34a04404386560c1201dc12903823394316401382ae06ec58087548023004c0088043007629ac0db85eb02b6283a008c95d0026004402281b7141e056c2f58a0c808b29bc7ad912301322a12008c66700261a244ae91bd02e238bc7d98011209d004e19880130b9a17547ef8f5a80273424009804507d22832009c1b306622574026843d23ca004c0c3404d81de14bc0bd921901a643240d84045809a06cc022404d877a0cc44ae804d17524da4604404d877a01346bb93690025013601783bd0146064474b817f20365324003818f0c5a4a546bd40459eaa0cc400081af060e47ec414882b0f621d2466e94bd008a04744ae91bb1cbe0cbc0cf804704f63c8406e921a808b3d5428883ab23f620843e98e19020a20a43d894bd077a3dac8858171030e4c92021c0430d52051c022403b808a010c549803b027e15040908a890bce403c8128821141e3d9c0269031151900ee01d895c808b052454984e309b6117c0224149833a04fc00f85410292048457d92611511067650b84e309b601120adc15b0cce0c7ca51832112ba4acc52b8a4728c228920adc147063e0eb40ad8a5c831f02fc1898007024106268c39129031105e6094895c82df06144ae415b928a25720a3c4db031d01c67f78070827b18b4157862a824f23d400640fd84124152064c14705da03f2034c0691309023604680bc81074454762406980d204f406440698106049c0bc843500d1049e09e89908107049c0ad812f131a020c3368979256206020adc16f12f2020e0938987027a25fc0978083131a071406f815a82df049c4c3813d025e020c4c689910d264ac487791d0824f04f4354816f22ea049c4c34069890a06f4271804102f21a74220844300d20ce4183811701be25e495882f110661c0487d812e82f3010431681bd09c61adc0cd414989c64b9a09ec95d12fe04f40958281064207bc4bc413d9a8e04f44c380170c0e1f744ae897f029226b40b9819c8293257400b897f02f225741168ff3035a1e3c3bd858120d104f64ae897f0a22121409e817f039213fc0e685d901da05247ad88bb081e213491441cd860e0c2c129800c829303b4465413d827a25fc0e4814909fd04f64ae80bb07da144411d848502fe141c6ed813d242641e20e4c69b03790716a529077105a20ec861903713ee4a448fd89d6837b04bc0de8985258a032a0dec01b037a07144fb85e712fe07244bc80cb05c223fc807801b0b3627f42c2860b090a01044149075102e254406189e28393037c945800c838b006c4dc804112fe19d495885a528ca25e436388ff13fa0b240a39470837b25fc8fe88331efa1c048078181256216944bc88ff23c600320d5c4db035506d6342841c8363181c28741a9a7f2510a0bac2f9001e3f32031c17512b90136031804c808b010c022819a834f3a6473081a71bb5049e09382bf140106360459204830f39ec7d94013802600ee04c8f5a80274b8490688cb030e4864008d3771d8e4ffc000920d001214447a78539002611b47a1803b0712004479082ab0b462c1a0c3d2191c5d06161a180f48307181c19a416d874e05b4037417b813214ba02fc4a11d15004e009805e8197004c065417580260a220b9c01303a103f600980fc82df004c899416b802608020adc0130689054e00981ce829f004c0c6414d80262aba0a4c0131859051e0098ca28263004c4ff412f8026263a095c013136d049e0098a02822f004c18d411580262a9207ac013143103b600984fa81b3037460a40c5aa0e330a05fc313001d02be01981308133004c27e82010a22026405785250a46396405f90cd23762ea205fce59015e4e5c00493df02fe397c7aa8dd91e9e053406c938f090a2ea46bb94c9006a1594198935d0002080c10381fd1ded02be0578e59005d02be1838ce323ed026600980af0132080472f80bf0026121405782010132397c74b8107006637642888ec701aa4bbc0a481bc817f3a5c08384850a2214942918f4f1eaa0e3c65f40af80260264100809f8066232a04cc013040207248dd81f080c70ddc817837309fa07da027c01301062b1c0318ad1013217fc56184350bf22b2c2d9804f159e09cc31685850b3616742cf8acd040a1a240cd84b90abd02660278083158e0264a458ac081330264562806329a22b4204cc01300c62b440418ac7159e010c56686670d12026448d8ac08133020c563948b009f018c5688a990c02020c5638a09015e027c5618099159a010c287804e815f004c0418ac7159e138c05f409f8026020c56384351412018c5688acf0a8214d427e8ac51f3605d44be40998026018c5688083158e2b3c8ba9027158a2b04265841280c725f418f8abf1412018c1908a9880c7004c0318ace8107004c5678099013e20843e980828133004c4be8099063e03b2041c083158625f41238a088107026488b80828133004c5678ad101ea2084807818114121f8c55f80af158a026456180c51582402c818944d159503d60098acf14121f4c9f3897c818b0ec436a86810bea) (ReplayFast.packedGroup 6 0xcb401b91bb064a07ac6c288f505263f3c016802b18f2375201bce8900ca36ea016c03700121e1c6ee85571b9a0e2c78c4013807209cc0208c51009e011c0828041008a39041048049066238f40098d3101b600d462882731bf200e40948d95112e361c016870b12b6423c2889389077a0144311805b1cc60e8c1cb8e5b1c461ab42c9405180a22e0472984651cbd016e07c84450c42186c1fc809d0a760c0ca86402d84e6005c1928331008e361c0208e3d002634c406d81051bf200e4110812906520cb41818067211e1d440df805d00b6374413c802c80b7314407c862300b6398c30d83c7071a394a02ece5b00ba0922033c331008e361c18180411b2a004c6988039044204a4194832d27120ef413c802d00b6395c72d805d8c460e4c731405b912e3144110802d1cae1fec29d4047808231441398039008e3654027c0eb018e03340138d5e808f0cc40208e3d002634c406d81051bf204a40dc8751211e019a022c2730e3a00e2020c27300721c7408280450412085c02e8041002600e409483311df6355c3118ef1008e42946dc90db01121d448479361014e14547764047820a01141048273042e3bec65480eb0c3e186425540458082004c19881051bf200e4194832d008a440c7eb9087009e0b046ab8047034242946138e78808f036c01a80470072088409490db29361d441bf908f00b636e4033c0890149016e096897a808b0104023827300260cc40828df9007208840948329005e09e42f6804f05821c746ab803501b6011486d949b0ea20dfc397806f114a380c0b38ef3071e0e4c77886231df5011665480cd214901061398013066204146fc8039065a31fc036804101d6011402d85ed0199016e075833122063f5c97b828f1d46009c0e3875d05ad01061988039020a0104022c2090e3a3a8a020c3311aa200d474480411d7e36d40448047007204a40828329005e04646ff80451d96016c1c783891d8611b475d405b806a1c2c388908f051e4d8444e8eba808b0cc475f8d511d1200d4082832d0b0a0e447f3913508d23b1a020c04702520414194802f065a0cc43118ecb042e04646ff80931d8644d41c98fe6805b0dfc1c78391071201bc72d8ecf1ca6059c2ab871680270cc40828df902520cb407880a1002608ec12c824d04a2095c07f8123005a010416081a5011a4ef473c404180120cc46fc8e411cae08240928c5101aa06e405e8755010e4e1c0228e52805b37e40168c51095a1c8c91e80871b0e02f2016c2c1034a32a405e80870e45004e050803902520414194802f065a023c06480130e3a048c0168cb500c900b606a80410662016c16081a51de2436c3a887530e5e2294701809303363bcc289802d15fe0b44033405b80120cc46fc8e410412016c02880931bce4ef41498e2d1b0e0a7a02dce57253e17b42a381bf0f021d4c72987ab0aae398c31283910c12163c7f28e22802700e404780c90012028419881051bf204a4194802f0026365462880d500ca395c94f82191c82082402d90550f020a3c729835b1d4d016e19880510126379c9de8293208e49e2009c039014204a408280c9277a0cc46c3810700ca36ec4a0801300b6024c6f940139b762504748833101fa0a3c7498a591d4e0ef400940658c460192083cc1b216e317a07ecdbb253e250410c8e7914b203f2064c0f120fe4bda050c331020a37e401c832d1c7a01b407f808f019236d49de8e751b0e041c09a87410f1202848818fd7051e3a8c10482d68143041409a873f00720cb419880a126b244d42ab86231d76246475f40ff865200bc18e817281930cc401c8129020a0ca4017832d011e024c6ff908701fe3064050c21704123b2c7518597043101b66e08fe2807301b41968329066200e415982b5050a521c05091bb1fc50286194832d00da0ad41418173005d01b6082833100723a7c194802f052204a4006403982520414194802f01420a440068329065a0ad4141801701920c94194832d056a0a0c159806d014204a4082802f0662095c0ab817d237605141bf803881930ca4196812d056500e6004820f0072055482c870b019213c20abc25702520ca41968331056646ec0ed414985060ad2036c0db00da095c04787eb27ae35e2036c17906623a246dd80d5020a0284194802f052204a400b810300da04969de8d8680db0cb4036800c8207306c19282590eb503263ab908f05223f2c05240a1802e028417580c904a20c92064ced1020a344c02782c11c7e02841758129020a0ca40178017065a46ec1598e0101920b6a050c129020a0ca40818ed1009e0b0471f8155005e46ec700829301421e5c398812482070cb410d832904a223240f68c95020a0554094802f002e0cc40278d4903fe074c0818e0102b605ec93d8c2702ae05220bdd57b1555056e196869d0c72536a081c29304162a5c55e80ff020640dc34990ac82af46ec71f81a512b905260178db705220c443cb8759029248840e394871b710526148820f03b9051e00b8324820b0ca4017832d06623ac40828de91e42062c0cb8e851aba46ec9dc8469028e22c40cd8a10820b257419681051aba0cc4758808f1b8a068c742832d0662051c08290cd1ab904161968ccb06623ac400b81050a2225740a38f2310e222c43cd8dc503463a1428583f902920c0c29d414986620cb44588f23002e))) (q (q (ReplayFast.packedGroup 6 0x349638018801b4a0c00c8011005600c4023800d00be04bc0ec906e801b004400c85c7064e14d40ec84091122003409582cf09b604c2023c0310032467c2e340318056032c0238019027e41bc008402b803200ac0188531250630bc034828300ae173ca814047863a011a018c02b0d0a004420e906e8057004483c8019036a018200cc019005600c48dd85e880330064015804b006246ec7ad8069130e032c34280ed089e11fc1e885768097006406586850056343c20e4019863a016c18980311eb600640258f5b003200ac0768031237639b4941889080b70c7c18e805b006200ac0088047246602dc00c405b84ba00c4002927b0056343c8dd805b2292057c08983c300c624442bd81b50aca48b40f4847724b2425c0764063860a175c2e7825d0952189a02dc013006300ac8cb8331207e057448a8031065604ec0898da8806300ac065832f06560ba2015c0550056032c02d803122220e7c0968169056e410406883d101d900c602a805b065e0cc46619187232e00ac06580110062152403185f100cd018e40180c1064900c615b8ae90cae41242f6803080b70cac02a403190060c92015c01120f200ac008832b24f6016c018959900c6046c032806781da3a52032c085026d018e2348e94806300ac1958005244a0c14018805d82c60422018c44f0c8a00c202dc32b207e465c18e80e90a925664063805d27d900ae008802b00b6005402f801920dd016e015800500220cbc02d81a680bb0cbc00284292082034407683d106b60f6c3a2405ba506152442d402b86260ca418e832b064e00aa02ad079002100ae008907900023c8c0a18047028200ac01283d300fe01e40fc81e31f7243ac244800d12f20a5411f8db680a30014172404f9f925324172404b809e2eb4025404f8022012c02a889680973b242f48e591d65001e17c8006809301240068979009602ec4c1404b9b860a4c6c14049829a414c01cca97061e0452016c50b0132143a00bc67708f100460168049002e00e407a8011005a0124a51831f01ea07644ae832b009500b6024802d063e032a026c8310a1501260248a1a805b012450d802d22ee257400d831f04be012e0c2802e805b006c18f80f5009e445c507804b005a2972025c04f222e283c18f80f5009600b456e404b809a013c1909117141e03d43338a11000a0004346804b00a21a8c18f87ed141607cc00280010c0e0c7c369868505020d0447d83070306189c2df9089074a161473c8ef70efa16a44a58d5680a30c7c07a802d1535012e2fd853d0cce17ac8d483a9221a20a441385c5097e13043d887b50f4a0f147cc92a71e8a0374025823d20f5013e026831f142203d40278a0f0642014402d85eb23520ea49a4882914ae29fc4378a2480b7283c190860700a20014000831f0da6016c52b8883110a29fc5738a25050217c4a5b81f3019e161492d946b1b721df477780b905a20b4c1b0826c80b703d43338607000a12f402d8a69144216ac49c8a6720ea17b440d93330c4d016e07a86670c0e0014a5b85851fb2206c83a88171429014600d831f01ea297457d8a8d145624e43f78f7d016a5292027c01b142e0014864804d063e03d4333868d009e29fc56e8a690502473c889404f800a01343038a11009e001486480f500a2174457340518d1a03d43338005000217ac889855f1052209c41584bf097a130483a87a50e06220c44290bf20f603840728518809b181c00d8005142203d45258a4d0cce013c0288a47009a3f64507881521921c048d48a4280a30c7c52080f5222e283c016c02d12b9013e2c285870c4e17b40c0404d81ea006c52686670c0e00149a48a43252652da024c049266203d2024c0f5016a05bc18e8a050092037c183804901ea01340278a5d22ea295a027c0f50dda362402781712365013e0038283000a36a2026c30702de03d43768d890aca0134336866720422a2450780ab0c7629aa026c007063a0a0c00280f50dda46f40b883051d56161423e8a04809303d4024895d0bc646ba024c06301ea013451b90c310423d9c3368049157245cc8119031146a283c8398a38809b012455c92b1143a03d4517903710661c0486191fb146e4a4451940498c2a03d490388211ece28bc81b831d1439011e0a0814300f20132022c52502010106271845e8073181c3ee4037845605b2005c14b001500b61d6830d02ee01c49e8402788ce1072009c005067100261528324800b05e40098039002e0ca4196800508aa009c8c491bb11ea3f3a002c03900260ca4196803706620ca401781050252004c1398017065a00148dd832503f637fa002c329005e04141398005023a0a4c094801706520cb40938324800b004c00480052376385a004c105002600e46e082092376380a002c02d03460354082815506620ca40948013007200240208273065a01146f98e1b0222051c47a909b20763a6c2428e13070a01240df895b098e1d540238005059e02ec46b404980f2020418182671c32201c29d40478ea61d543c2930f05b2384444e8e1c808b46ec009404198fe068c846403782c231e414394ce805b00e40098dc1044204a40828329005e005c19683311b6a306c6dc8155041200dc18e91bb03d6361414983511baa00b474481031b7500de0828039002637046dc8209066236d40aa8c1b044204a4194802f002e) (ReplayFast.packedGroup 5 0x48ab4035804600142eb85cf1fbe0052011c0050bae177c2e78001006601dc0118cc28067039c00a402f81de4602000c02f000205ac00a4001805e00542308001041a00d4285802f00664a0c0a7403583ae1a6c234867729b60f5c150810e806700448dd8d8700030054008802f02c6054481f8001019600cc00d836308d2471c2868609006a0c92019c011000240fc0178469232e058c0a88331002a05948dd8cc306c600cc42280ec8067461c192860b0ace200c406813908b6229c02591c50a1900be0178033215e00ac019802f002a026490c85c90a1d00ce00891bb015d00b600a80990056004405780330a4a18b401684eb1fb6159c0008324805f413c1958f1a80471d6c617401d81da061a00bc117001700040084007922e46ec00340098042054c01c814d09324e52003c021012e0042000c005063a0cbc1958017000e0524000800927324b3c9c794c91bb63c8c6bc8e610266386c76e80d70015002600b8014800f0c7400b801d002a4b3c9ef802103860704195832f000a0c7c017800700120434024852b188d001e002804f000e00fc63b401d803a058c8578017000a00548cb93df009e44440f28f5b01da17d4029401d863a0cbc18f8009002e00548cb93df03c5005e010801700460cac19780430292007400140438042008c00b80050086000c00393df00ea04f2021c32b000a1494090862d27ca544a011c0210086026490b80228087008400b832f000a000c14182a500ba010a025c6a50ae20a62011c16b013d005e0258015065e0c7c00b90d10a11005e025832f063a0c7c0e0802303864e9421486cd0042005401680430b42007c292809911ba3d7c00b404b89c60c0402586d50c51012e025828d2992008419592b7271e04ca025d19700960cbc18e831f00aa00240f1405598265322025c32b27c9011e01093112272072c86480ec804300840974037800a00dc0094021804218ec04840378a7244fc316803703122b9201dc525003e06a4138801f237614944688010803b0014015802d01961b54181857f0132007400f901b27e20c7402781cb03864b3c01d84ea801b05fc0064035818616b40be403182fe0052015c31f0022528c369817f019601a400a8685003e1be435f809e804f02bc0084019866e184200ac00d002a46ec198832f06564634012936310b50056006832b005e00440d3800d065e3c8c0068331000200540ac800d11de3a641098019006a022c0c8818d01b208ec1c78385242645347a84019a50635e200ac00d0032008c7ab400d9a1e00642998011001a020c008800d004e0052006c00d23760152006c02b001a006409f94928057)) (q (ReplayFast.packedGroup 4 0x1e0038001000a0b9405f81cb0356428a003c001006200ec065944300024a0c9f8806b006d0006003832b0002224400e801503ae005c05980d3013601d200bc0070046032c008801d0032005400b9283060e01f403c80f306c6009c35e819b003602c407680250276064a00dc019000e007400a8017003601e4079802700fa0d8c35e819b000a075c2f8804c804f001c193801d0036005402c802701361422013c01d00f2075c2ee8007064e016403e80f306c6166c00d8005002a4a0c058802906f213ac28680410059008e00e81d70036001400c928300020b849cd83250c1602b4a4a875b00f602a475a4017a43203bc9b185f101360254060801709ae142200ec01d0656001a00ec01d0066066c011853510e2009a011c20d0029007601180010929001e0008007100a005400c802f2372001419782b705661974142801d006a0c94305813d0a4a01148cb88310bda2ba200ec00500320004015801d108a40a2003c015003200bc8dc800724324d8c2f88095018200d6192948b28d2142a017c0010196002c48b40198bae177c00c875b0189006600c80238002224200cc023000200bc1958018805f002c065401989c6465c00c811e804700040028023006a00bc12f800319861844a9c80f7056e0acc38b85572b320342017c023005e) (q (ReplayFast.packedGroup 3 0x1418f8002800b002c000c17f0001000e00082f9001e0044003800900060144002804f063a52348a5915300190026004800105f2003c180908b0022001c0288005009e0c748a583bb001b0f7c2ed8039032a15a46d9841901760532004c00105f2003c0038c27009e0c740234007800e007c006800100c204fc72c800f0012309c316924300250026003801f001a003c22f800100e6422c008806108d204fc0b885db07be06640ca8d1b000a0c749f880e301460022003c001000e042c00b801529a5005e0038001002e05140188325290600ec2b3862d01f6066c0b3803c802f001c00ac00102ea059c299803b0335) (ReplayFast.packedGroup 0 0x210002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30140 : (runProg 6 (evenMask 217) (s30140,get4 s30140 0) p30140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h22 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s30140 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R Z4902 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2010,(R (R Z6026 u64 64) u128 128),Z2010,Z2010⟩,⟨(R u53 Z2821 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4080 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1248 57),(R Z5026 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2187 106),Z6350,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7349 u46 46),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4326 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1485 95),(R (R Z5176 u22 22) u86 86),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2435,(R (R Z6686 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3331,(R Z7648 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z4756 u22 22) u78 78) u86 86),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1822 4),(R Z5501 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6886,Z2663,Z2663⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z4925 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2032,Z6110,Z2032,Z2032⟩,⟨(R u120 Z2901 120),Z7176,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z225,(R (R (R Z4130 u22 22) u86 86) u91 91),Z225,Z225⟩,⟨Z1317,(R (R Z5067 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2228,Z6430,Z2228,Z2228⟩,⟨(R u121 Z3036 121),Z7418,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4506,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5220 u91 91),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2485,Z6733,Z2485,Z2485⟩,⟨Z3382,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z706,(R Z4790 u78 78),Z706,Z706⟩,⟨(R u68 Z1860 68),Z5557,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2700,(R Z6928 u46 46),Z2700,Z2700⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3974 u78 78) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1150 u31 31),(R (R Z4952 u79 79) u91 91),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u120 Z2073 120),Z6190,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2927 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z304,(R (R Z4171 u22 22) u86 86),Z304,Z304⟩,⟨Z1349,(R (R (R Z5090 u22 22) u86 86) u91 91),Z1349,Z1349⟩,⟨Z2261,Z6514,Z2261,Z2261⟩,⟨Z3094,(R Z7480 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4650,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1698 65),Z5331,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6779,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R (R Z7812 u46 46) u47 47),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z803 96),(R Z4819 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1945 u46 46),Z5697,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2732 53),Z6982,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4024 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u95 Z1172 95),(R Z4978 u79 79),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u106 Z2169 106),Z6294,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2943 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4212,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1433 96),(R (R Z5113 u22 22) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2284 106),Z6630,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7577 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4735 u78 78) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1771,(R Z5422 u91 91),Z1771,Z1771⟩,⟨Z2613,(R Z6844 u46 46),Z2613,Z2613⟩,Z3503⟩,⟨⟨Z905,(R Z4857 u78 78),Z905,Z905⟩,⟨Z1970,Z5872,Z1970,Z1970⟩,⟨(R u117 Z2751 117),Z7038,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4906 u22 22) u79 79) u86 86) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2014,Z6042,Z2014,Z2014⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7127 u64 64) u128 128),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4098 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),(R Z5044 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),Z6370,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3000 57),(R Z7358 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4341 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1506,(R (R Z5182 u22 22) u86 86),Z1506,Z1506⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3351,(R (R Z7677 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z654,(R (R (R Z4762 u22 22) u78 78) u86 86),Z654,Z654⟩,⟨(R u4 Z1831 4),Z5523,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2670,Z6906,Z2670,Z2670⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4931 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2056 u56 56),Z6130,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2908 120),(R Z7184 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4136 u22 22) u86 86),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1325,(R (R (R Z5073 u22 22) u86 86) u91 91),Z1325,Z1325⟩,⟨Z2234,(R (R Z6448 u64 64) u128 128),Z2234,Z2234⟩,⟨Z3052,(R (R Z7433 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u106 Z470 106),Z4548,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5233,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2493,(R Z6745 u47 47),Z2493,Z2493⟩,⟨Z3388,(R Z7750 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R Z4798 u78 78),(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨(R u53 Z1874 53),Z5574,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2705 120),Z6935,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z3979 u22 22) u78 78) u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1155 u31 31),(R (R Z4960 u79 79) u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z6222 u47 47),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2931 121),(R Z7245 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4181 u22 22) u86 86),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1394,(R (R (R Z5096 u22 22) u86 86) u91 91),Z1394,Z1394⟩,⟨(R Z2268 u42 42),(R (R Z6530 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3101 u128 128),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4666,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1712,Z5357,Z1712,Z1712⟩,⟨Z2576,Z6783,Z2576,Z2576⟩,⟨Z3456,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),(R Z4838 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1952,Z5745,Z1952,Z1952⟩,⟨(R u117 Z2738 117),(R Z6998 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4038 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4997 u79 79),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2175 106),Z6306,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2948 57),Z7296,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4242,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1444 u91 91),(R (R Z5132 u22 22) u86 86),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z6644 u47 47),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3207 u128 128),(R Z7593 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4740 u78 78) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1790,(R Z5448 u91 91),Z1790,Z1790⟩,⟨Z2636,(R Z6865 u46 46),Z2636,Z2636⟩,Z3543⟩,⟨⟨(R Z915 u86 86),(R Z4873 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1974,Z5970,Z1974,Z1974⟩,⟨(R u53 Z2759 53),Z7053,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4914 u22 22) u79 79) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2023,Z6078,Z2023,Z2023⟩,⟨(R u117 Z2845 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4114 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1299,(R Z5054 u79 79),Z1299,Z1299⟩,⟨Z2217,Z6394,Z2217,Z2217⟩,⟨(R u57 Z3011 57),(R (R Z7387 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4374,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5191 u22 22) u86 86),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2454,(R (R Z6710 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3357,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z660,(R (R (R Z4767 u22 22) u78 78) u86 86),Z660,Z660⟩,⟨(R u4 Z1837 4),Z5530,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,(R Z6913 u46 46),Z2690,Z2690⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R Z4938 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2061,(R Z6154 u46 46),Z2061,Z2061⟩,⟨(R u57 Z2914 57),Z7191,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4147 u22 22) u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1331,(R (R Z5079 u22 22) u86 86),Z1331,Z1331⟩,⟨Z2238,Z6474,Z2238,Z2238⟩,⟨(R Z3074 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z493,Z4600,Z493,Z493⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5283,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2502,(R (R Z6763 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3415,(R Z7759 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z762,(R (R Z4804 u78 78) u91 91),Z762,Z762⟩,⟨(R u117 Z1900 117),Z5654,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2716,(R Z6942 u46 46),Z2716,Z2716⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u95 Z1160 95),(R (R Z4965 u79 79) u91 91),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6232 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2935 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z334,(R (R Z4186 u22 22) u86 86),Z334,Z334⟩,⟨Z1403,(R (R (R Z5101 u22 22) u86 86) u91 91),Z1403,Z1403⟩,⟨(R u106 Z2272 106),Z6546,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7500 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4690,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u106 Z1743 106),Z5387,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2598,(R (R Z6792 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3470,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R Z4844 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1961,Z5802,Z1961,Z1961⟩,⟨(R u117 Z2742 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4050 u22 22) u79 79) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1216 96),(R Z5003 u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2179 106),Z6326,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2955 57),(R Z7303 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4258,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5142 u22 22) u86 86),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z6654,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z7622 u64 64) u128 128),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4746 u78 78) u79 79),Z599,Z599⟩,⟨Z1805,(R Z5461 u91 91),Z1805,Z1805⟩,⟨Z2647,(R (R Z6877 u64 64) u128 128),Z2647,Z2647⟩,Z3550⟩,⟨⟨Z928,(R Z4887 u78 78),Z928,Z928⟩,⟨(R Z1998 u47 47),Z5986,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7065 u47 47),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4919 u22 22) u79 79) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2027,(R (R Z6098 u64 64) u128 128),Z2027,Z2027⟩,⟨(R u120 Z2892 120),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4125 u22 22) u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1310,(R (R (R Z5058 u22 22) u86 86) u91 91),Z1310,Z1310⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,⟨(R u57 Z3015 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4418,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1539 96),Z5206,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6727 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3375,(R (R Z7722 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z669,(R (R Z4784 u78 78) u91 91),Z669,Z669⟩,⟨(R u68 Z1853 68),Z5540,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2694,Z6920,Z2694,Z2694⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4947 u79 79),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u120 Z2066 120),(R (R Z6168 u64 64) u128 128),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2920 57),(R Z7198 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z291,(R (R Z4164 u22 22) u86 86),Z291,Z291⟩,⟨Z1338,(R (R Z5085 u22 22) u86 86),Z1338,Z1338⟩,⟨Z2242,(R (R Z6492 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3087,(R (R Z7452 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z517,Z4614,Z517,Z517⟩,⟨(R (R u96 Z1658 96) u128 128),Z5310,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2506 u128 128),Z6774,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3422,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4812 u78 78) u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u117 Z1913 117),Z5677,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4008 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u95 Z1164 95),(R Z4972 u79 79),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨(R u106 Z2163 106),(R Z6278 u46 46),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2939 121),(R Z7284 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4190,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1419 u32 32),(R (R Z5108 u22 22) u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2279 106),(R (R Z6568 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7545 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4722,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u106 Z1752 106),Z5409,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2605,(R (R Z6828 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3491,(R (R Z7849 u46 46) u47 47),Z3491,Z3491⟩⟩,⟨⟨Z864,(R Z4850 u78 78),Z864,Z864⟩,⟨Z1966,Z5838,Z1966,Z1966⟩,⟨(R u117 Z2747 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4064 u79 79) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5010 u79 79),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u106 Z2183 106),(R Z6340 u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2976 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4303,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u95 Z1476 95),(R (R Z5159 u22 22) u86 86),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u106 Z2391 106),(R (R Z6672 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u95 Z3256 95),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u45 Z615 45),(R (R (R Z4751 u22 22) u78 78) u86 86),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1815,(R Z5479 u91 91),Z1815,Z1815⟩,⟨Z2659,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2659,Z2659⟩,Z3574⟩,⟨⟨(R Z964 u91 91),(R Z4895 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2005,Z6010,Z2005,Z2005⟩,⟨(R u53 Z2817 53),Z7072,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z4903 u78 78),Z970,Z970⟩,⟨Z2011,(R (R Z6028 u64 64) u128 128),Z2011,Z2011⟩,⟨(R u53 Z2822 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4085 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),(R Z5027 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2188 106),Z6354,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2981 121),(R Z7350 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4328 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u95 Z1487 95),(R (R Z5177 u22 22) u86 86),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2444,(R (R Z6688 u64 64) u128 128),Z2444,Z2444⟩,⟨Z3337,(R (R Z7651 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4757 u22 22) u78 78) u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1825 4),(R Z5506 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,(R Z6898 u47 47),Z2665,Z2665⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R Z4926 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2035,Z6114,Z2035,Z2035⟩,⟨(R u120 Z2904 120),Z7177,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z228,(R (R (R Z4132 u22 22) u86 86) u91 91),Z228,Z228⟩,⟨Z1319,(R (R Z5068 u22 22) u86 86),Z1319,Z1319⟩,⟨Z2230,(R Z6440 u47 47),Z2230,Z2230⟩,⟨(R u121 Z3037 121),(R (R Z7422 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4520,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u95 Z1594 95),(R Z5221 u91 91),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2487,Z6735,Z2487,Z2487⟩,⟨Z3384,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z707,(R Z4793 u78 78),Z707,Z707⟩,⟨(R u68 Z1862 68),Z5558,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2701,(R (R Z6931 u64 64) u128 128),Z2701,Z2701⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3976 u78 78) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1151 u31 31),(R (R Z4954 u79 79) u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u120 Z2076 120),Z6210,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2928 57),Z7228,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z317,(R (R Z4172 u22 22) u86 86),Z317,Z317⟩,⟨(R Z1363 u31 31),(R (R (R Z5091 u22 22) u86 86) u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2264 u42 42),(R Z6518 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3098,(R (R Z7482 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4652,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1700 65),Z5334,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6780,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z804 96),(R Z4823 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1948 u46 46),Z5700,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2735 53),(R Z6989 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4026 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u95 Z1175 95),(R Z4991 u79 79),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R u106 Z2171 106),Z6298,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2944 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4220,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1436,(R (R Z5114 u22 22) u86 86),Z1436,Z1436⟩,⟨Z2285,Z6634,Z2285,Z2285⟩,⟨Z3203,Z7578,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1782,(R Z5425 u91 91),Z1782,Z1782⟩,⟨Z2623,(R Z6845 u47 47),Z2623,Z2623⟩,Z3538⟩,⟨⟨(R Z911 u86 86),(R Z4858 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R u117 Z2752 117),Z7042,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4907 u22 22) u79 79) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2018,Z6054,Z2018,Z2018⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7133 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4100 u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1280 121),(R Z5045 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u47 47),Z6374,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3002 57),(R Z7359 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4358 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1507,(R (R Z5185 u22 22) u86 86),Z1507,Z1507⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6702 u47 47),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3352,(R (R Z7681 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z655,(R (R (R Z4763 u22 22) u78 78) u86 86),Z655,Z655⟩,⟨(R u4 Z1833 4),Z5525,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2675,Z6907,Z2675,Z2675⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z4934 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2058,Z6142,Z2058,Z2058⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z7185 u47 47),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z258,(R (R Z4142 u22 22) u86 86),Z258,Z258⟩,⟨Z1326,(R (R Z5074 u22 22) u86 86),Z1326,Z1326⟩,⟨Z2235,Z6450,Z2235,Z2235⟩,⟨Z3068,Z7434,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z476 106),Z4552,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5252,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2495,(R (R Z6747 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3390,(R (R Z7753 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R Z4799 u78 78) u91 91),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5575,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2706,Z6938,Z2706,Z2706⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z3980 u22 22) u78 78) u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1156,(R (R Z4961 u79 79) u91 91),Z1156,Z1156⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6224 u47 47),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2932 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,(R (R Z4182 u22 22) u86 86),Z330,Z330⟩,⟨Z1396,(R (R (R Z5097 u22 22) u86 86) u91 91),Z1396,Z1396⟩,⟨(R u106 Z2269 106),(R (R Z6532 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3102,(R (R Z7488 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u4 Z554 4),Z4682,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1724,Z5362,Z1724,Z1724⟩,⟨Z2581,Z6788,Z2581,Z2581⟩,⟨Z3462,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z840 65),(R Z4840 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z5750,Z1954,Z1954⟩,⟨(R u117 Z2739 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4040 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4999 u79 79),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2176 106),Z6310,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2950 57),Z7297,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4244,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,(R (R Z5133 u22 22) u86 86),Z1447,Z1447⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6646,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3208 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4742 u78 78) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1796,(R Z5451 u91 91),Z1796,Z1796⟩,⟨Z2639,(R (R Z6868 u64 64) u128 128),Z2639,Z2639⟩,Z3546⟩,⟨⟨(R Z916 u86 86),(R Z4874 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1976,Z5974,Z1976,Z1976⟩,⟨(R u53 Z2761 53),Z7055,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4915 u22 22) u79 79) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2024,(R Z6086 u46 46),Z2024,Z2024⟩,⟨(R u117 Z2846 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4116 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1300,(R Z5055 u79 79),Z1300,Z1300⟩,⟨Z2220,(R (R Z6398 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 Z3012 57),(R (R Z7391 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4398,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1527 96),(R (R Z5192 u22 22) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2472,Z6716,Z2472,Z2472⟩,⟨Z3359,(R (R Z7687 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z663,(R Z4773 u78 78),Z663,Z663⟩,⟨(R u4 Z1838 4),Z5531,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2691 u56 56),(R Z6914 u47 47),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨(R u117 Z1065 117),(R Z4940 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u120 Z2062 120),(R Z6158 u47 47),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2916 57),Z7194,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4148 u22 22) u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1335,(R (R Z5081 u22 22) u86 86),Z1335,Z1335⟩,⟨Z2239,(R Z6478 u46 46),Z2239,Z2239⟩,⟨(R Z3075 u64 64),Z7448,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u96 Z1643 96),Z5296,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2503 u128 128),Z6764,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3417,(R (R Z7762 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z765,(R (R Z4808 u78 78) u91 91),Z765,Z765⟩,⟨(R u117 Z1903 117),Z5660,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),(R Z6943 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4002 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,(R Z4967 u79 79),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6234,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2936 121),(R (R Z7271 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4187 u22 22) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1404,(R (R Z5103 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2274,(R Z6554 u46 46),Z2274,Z2274⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7511 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4692,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u106 Z1746 106),Z5397,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2599,Z6798,Z2599,Z2599⟩,⟨Z3471,(R (R Z7843 u46 46) u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R Z4846 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1962,Z5809,Z1962,Z1962⟩,⟨(R u117 Z2743 117),(R Z7028 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4052 u22 22) u79 79) u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5005 u79 79),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u106 Z2180 106),Z6330,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2973 121),(R Z7304 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4285,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1472 u61 61),(R (R Z5145 u22 22) u86 86),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u106 Z2385 106),(R Z6658 u46 46),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R Z7626 u64 64) u128 128),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4748 u78 78) u79 79),Z602,Z602⟩,⟨Z1808,(R Z5462 u91 91),Z1808,Z1808⟩,⟨Z2648,(R (R Z6878 u46 46) u47 47),Z2648,Z2648⟩,Z3563⟩,⟨⟨Z935,(R Z4889 u78 78),Z935,Z935⟩,⟨(R Z2001 u47 47),Z5990,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2784 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4920 u22 22) u79 79) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2028,(R (R Z6100 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u120 Z2895 120),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4126 u22 22) u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1311,(R (R Z5059 u22 22) u86 86),Z1311,Z1311⟩,⟨Z2224,Z6418,Z2224,Z2224⟩,⟨(R u121 Z3026 121),Z7400,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z436,Z4478,Z436,Z436⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5210 u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2481,(R Z6728 u47 47),Z2481,Z2481⟩,⟨Z3376,(R Z7723 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R Z676 u46 46),(R Z4785 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u68 Z1854 68),Z5552,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2697 120),Z6921,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,(R Z4949 u79 79),Z1129,Z1129⟩,⟨(R u120 Z2068 120),Z6170,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2921 57),(R Z7199 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z301,(R (R Z4166 u22 22) u86 86),Z301,Z301⟩,⟨Z1339,(R (R Z5086 u22 22) u86 86),Z1339,Z1339⟩,⟨Z2247,Z6494,Z2247,Z2247⟩,⟨Z3088,(R (R Z7467 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4615,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1659,Z5312,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6775 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z780,(R Z4814 u78 78),Z780,Z780⟩,⟨(R Z1919 u109 109),Z5678,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2728 53),Z6976,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4014 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1165,(R Z4973 u79 79),Z1165,Z1165⟩,⟨(R u106 Z2164 106),(R Z6284 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2940 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4196 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1420 u32 32),(R (R Z5109 u22 22) u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2280 106),Z6602,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4732,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u106 Z1755 106),Z5416,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2607,(R Z6835 u46 46),Z2607,Z2607⟩,⟨Z3495,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z879,(R Z4853 u78 78),Z879,Z879⟩,⟨Z1967,Z5852,Z1967,Z1967⟩,⟨(R u117 Z2748 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4068 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,(R Z5011 u79 79),Z1235,Z1235⟩,⟨(R u106 Z2184 106),Z6342,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2977 121),(R Z7339 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z384,(R Z4314 u91 91),Z384,Z384⟩,⟨Z1479,(R (R Z5162 u22 22) u86 86),Z1479,Z1479⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6674 u46 46),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u95 Z3257 95),(R (R Z7632 u64 64) u128 128),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4752 u22 22) u78 78) u86 86),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1816,(R Z5492 u91 91),Z1816,Z1816⟩,⟨Z2660,(R (R Z6883 u64 64) u128 128),Z2660,Z2660⟩,Z3575⟩,⟨⟨Z966,(R Z4896 u78 78),Z966,Z966⟩,⟨Z2007,(R Z6014 u46 46),Z2007,Z2007⟩,⟨(R u53 Z2818 53),(R Z7078 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4904 u22 22) u79 79) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2012,Z6034,Z2012,Z2012⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7117 u64 64) u128 128),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4087 u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),(R Z5028 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7352 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4334 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1498,(R (R Z5178 u22 22) u86 86),Z1498,Z1498⟩,⟨(R Z2448 u109 109),(R (R Z6690 u46 46) u47 47),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3339,(R (R Z7666 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4759 u22 22) u78 78) u86 86),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u4 Z1827 4),(R Z5508 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R (R Z6900 u64 64) u128 128),Z2666,Z2666⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R Z4928 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2052,Z6118,Z2052,Z2052⟩,⟨(R (R u120 Z2906 120) u128 128),Z7180,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R Z249 u22 22),(R (R Z4133 u22 22) u86 86),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1320,(R (R Z5071 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2232,Z6442,Z2232,Z2232⟩,⟨(R u121 Z3039 121),Z7428,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4542,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),Z5224,(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2489,Z6738,Z2489,Z2489⟩,⟨Z3385,Z7743,Z3385,Z3385⟩⟩,⟨⟨Z710,(R Z4794 u78 78),Z710,Z710⟩,⟨(R u68 Z1863 68),Z5570,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2703 120),Z6933,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z3977 u22 22) u78 78) u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1153 u31 31),(R (R Z4955 u79 79) u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2078,Z6214,Z2078,Z2078⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7237 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z323,(R (R Z4178 u22 22) u86 86),Z323,Z323⟩,⟨(R Z1364 u31 31),(R (R (R Z5093 u22 22) u86 86) u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2266 u42 42),(R Z6524 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3099 u128 128),(R (R Z7483 u46 46) u47 47),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z546,Z4654,Z546,Z546⟩,⟨(R u65 Z1703 65),Z5338,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6781,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3451,(R (R Z7817 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4824 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1949 u46 46),Z5723,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6991 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4028 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1178,(R Z4993 u79 79),Z1178,Z1178⟩,⟨(R u106 Z2173 106),Z6302,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2945 121),Z7294,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4230,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1438 96),(R (R Z5127 u22 22) u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2287,(R Z6638 u46 46),Z2287,Z2287⟩,⟨(R Z3205 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4737 u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1787,(R Z5429 u91 91),Z1787,Z1787⟩,⟨Z2634,(R (R Z6847 u64 64) u128 128),Z2634,Z2634⟩,Z3539⟩,⟨⟨(R Z913 u86 86),(R Z4870 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨Z2753,(R Z7050 u47 47),Z2753,Z2753⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4909 u22 22) u79 79) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2020,Z6062,Z2020,Z2020⟩,⟨(R u117 Z2843 117),(R Z7134 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4104 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1282 u91 91),(R Z5048 u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2215 u47 47),Z6378,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3003 57),(R (R Z7361 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4364 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1510,(R (R Z5186 u22 22) u86 86),Z1510,Z1510⟩,⟨(R Z2452 u79 79),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3353,(R (R Z7682 u46 46) u47 47),Z3353,Z3353⟩⟩,⟨⟨Z657,(R (R (R Z4765 u22 22) u78 78) u86 86),Z657,Z657⟩,⟨(R u4 Z1834 4),Z5526,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,Z6909,Z2681,Z2681⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z4935 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u120 Z2059 120),Z6146,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u120 Z2910 120) u128 128),(R (R Z7187 u64 64) u128 128),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4144 u22 22) u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1328,(R (R Z5076 u22 22) u86 86),Z1328,Z1328⟩,⟨Z2236,Z6466,Z2236,Z2236⟩,⟨Z3072,Z7439,Z3072,Z3072⟩⟩,⟨⟨(R u106 Z482 106),Z4593,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5256,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2498,(R Z6760 u46 46),Z2498,Z2498⟩,⟨Z3412,(R Z7755 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R (R Z4801 u78 78) u91 91),(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5576,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u120 Z2709 120),Z6940,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u95 Z1157 95),(R (R Z4963 u79 79) u91 91),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6226,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2933 121),(R Z7253 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4184 u22 22) u86 86),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1397,(R (R (R Z5099 u22 22) u86 86) u91 91),Z1397,Z1397⟩,⟨(R u106 Z2270 106),Z6538,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3103 u128 128),Z7490,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4683,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1734 u42 42),Z5371,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2582,(R Z6789 u46 46),Z2582,Z2582⟩,⟨Z3465,(R (R Z7837 u46 46) u47 47),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z843 65),(R Z4842 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z5752,Z1957,Z1957⟩,⟨(R u117 Z2740 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4042 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R Z5000 u79 79),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨(R u106 Z2177 106),Z6318,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2951 57),Z7299,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4248,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5135 u22 22) u86 86),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6650 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3211,(R (R Z7611 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4744 u78 78) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1799,(R Z5452 u91 91),Z1799,Z1799⟩,⟨Z2645,(R (R Z6873 u64 64) u128 128),Z2645,Z2645⟩,Z3547⟩,⟨⟨Z917,(R Z4875 u78 78),Z917,Z917⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7058,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4916 u22 22) u79 79) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2025,(R Z6092 u47 47),Z2025,Z2025⟩,⟨(R u117 Z2848 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4121 u22 22) u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1302,(R Z5056 u79 79),Z1302,Z1302⟩,⟨Z2221,(R (R Z6400 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u57 Z3013 57),(R (R Z7392 u46 46) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4400,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1530 96),Z5194,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6718,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3372,(R Z7693 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z664,(R Z4781 u78 78),Z664,Z664⟩,⟨(R u68 Z1848 68),Z5536,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2692 u56 56),(R (R Z6916 u64 64) u128 128),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4943 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2064 120),Z6162,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2917 57),Z7195,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z281,(R (R Z4154 u22 22) u86 86),Z281,Z281⟩,⟨Z1336,(R (R Z5082 u22 22) u86 86),Z1336,Z1336⟩,⟨Z2240,(R Z6484 u47 47),Z2240,Z2240⟩,⟨Z3076,(R Z7449 u46 46),Z3076,Z3076⟩⟩,⟨⟨Z514,Z4612,Z514,Z514⟩,⟨(R u96 Z1646 96),Z5301,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2504 u128 128),Z6766,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3418,(R (R Z7763 u46 46) u47 47),Z3418,Z3418⟩⟩,⟨⟨Z767,(R (R Z4810 u78 78) u91 91),Z767,Z767⟩,⟨(R u117 Z1907 117),Z5661,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4004 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1162,(R Z4968 u79 79),Z1162,Z1162⟩,⟨(R u121 Z2123 121),Z6254,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4188 u22 22) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1409,(R (R Z5104 u22 22) u86 86),Z1409,Z1409⟩,⟨Z2275,(R Z6556 u46 46),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7512,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4702,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u106 Z1749 106),Z5405,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2601,(R (R Z6805 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3472,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R Z4847 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,Z5814,Z1963,Z1963⟩,⟨(R u117 Z2744 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4056 u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u120 Z1218 120),(R Z5006 u79 79),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2181 106),(R Z6334 u46 46),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2974 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4286,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5146 u22 22) u86 86),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u106 Z2386 106),(R Z6662 u47 47),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z7627 u46 46) u47 47),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u45 Z603 45),(R (R Z4749 u78 78) u79 79),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1813,(R Z5476 u91 91),Z1813,Z1813⟩,⟨Z2649,(R Z6879 u46 46),Z2649,Z2649⟩,Z3566⟩,⟨⟨Z938,(R Z4892 u78 78),Z938,Z938⟩,⟨(R Z2003 u47 47),Z6002,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2785 117),Z7069,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R Z4921 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2029,Z6102,Z2029,Z2029⟩,⟨(R u120 Z2897 120),(R (R Z7172 u64 64) u128 128),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4128 u22 22) u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1313,(R (R Z5061 u22 22) u86 86),Z1313,Z1313⟩,⟨Z2225,Z6422,Z2225,Z2225⟩,⟨(R u121 Z3027 121),(R Z7408 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z440,Z4486,Z440,Z440⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5211 u91 91),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2482,(R (R Z6730 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3378,(R Z7724 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R Z677 u46 46),(R Z4787 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u68 Z1857 68),Z5553,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2698 120),Z6924,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3895 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1132,(R Z4950 u79 79),Z1132,Z1132⟩,⟨(R u120 Z2070 120),Z6174,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2922 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z302,(R (R Z4169 u22 22) u86 86),Z302,Z302⟩,⟨Z1340,(R (R Z5087 u22 22) u86 86),Z1340,Z1340⟩,⟨Z2248,Z6502,Z2248,Z2248⟩,⟨Z3092,Z7469,Z3092,Z3092⟩⟩,⟨⟨(R Z541 u79 79),Z4616,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1663 1),Z5328,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6776 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R (R Z7768 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R Z783 u32 32),(R Z4815 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z6977,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4016 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u95 Z1166 95),(R Z4976 u79 79),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨(R u106 Z2166 106),(R (R Z6290 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2941 121),(R (R Z7287 u46 46) u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4198,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1431 96),(R (R Z5110 u22 22) u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2281 106),(R (R Z6626 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z4733 u22 22) u78 78) u79 79) u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1761,Z5417,Z1761,Z1761⟩,⟨Z2608,(R (R Z6838 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3498,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z885 u22 22),(R Z4854 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1968,Z5862,Z1968,Z1968⟩,⟨(R u117 Z2749 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4074 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),(R Z5023 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2185 106),(R (R Z6346 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7340 u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z387,(R Z4316 u91 91),Z387,Z387⟩,⟨Z1481,(R (R Z5163 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2432,(R Z6678 u47 47),Z2432,Z2432⟩,⟨(R Z3258 u128 128),Z7633,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R (R Z4753 u22 22) u78 78) u86 86) u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1817,(R Z5496 u91 91),Z1817,Z1817⟩,⟨Z2661,Z6884,Z2661,Z2661⟩,Z3577⟩,⟨⟨(R Z967 u91 91),(R Z4897 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2008,(R Z6016 u46 46),Z2008,Z2008⟩,⟨(R u53 Z2819 53),(R Z7079 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4905 u22 22) u79 79) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2013,Z6038,Z2013,Z2013⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7125 u47 47),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z175,(R Z4088 u79 79),Z175,Z175⟩,⟨(R u121 Z1271 121),(R Z5042 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z6362,Z2198,Z2198⟩,⟨Z2999,Z7357,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z398 1),(R Z4336 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1500,(R (R Z5181 u22 22) u86 86),Z1500,Z1500⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3341,(R (R Z7672 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z653,(R (R (R Z4761 u22 22) u78 78) u86 86),Z653,Z653⟩,⟨(R u4 Z1828 4),Z5521,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,Z6905,Z2668,Z2668⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z4930 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2055 u56 56),Z6126,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 Z2907 120) u128 128),Z7181,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z250,(R (R Z4134 u22 22) u86 86),Z250,Z250⟩,⟨Z1322,(R (R Z5072 u22 22) u86 86),Z1322,Z1322⟩,⟨Z2233,(R (R Z6446 u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3050 u91 91),Z7429,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z469,Z4544,Z469,Z469⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5226,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2491,(R Z6744 u46 46),Z2491,Z2491⟩,⟨Z3386,(R (R Z7747 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z716,(R Z4797 u78 78),Z716,Z716⟩,⟨(R u68 Z1864 68),Z5571,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2704 120),Z6934,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z3978 u22 22) u78 78) u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1154 u31 31),(R (R Z4957 u79 79) u91 91),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2083,(R Z6218 u46 46),Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z7238,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4180 u22 22) u86 86),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1367 u31 31),(R (R (R Z5095 u22 22) u86 86) u91 91),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2267,Z6526,Z2267,Z2267⟩,⟨(R Z3100 u128 128),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4665,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1706,Z5339,Z1706,Z1706⟩,⟨Z2560,Z6782,Z2560,Z2560⟩,⟨Z3454,(R Z7824 u47 47),Z3454,Z3454⟩⟩,⟨⟨Z811,(R Z4825 u78 78),Z811,Z811⟩,⟨Z1951,Z5736,Z1951,Z1951⟩,⟨(R u117 Z2737 117),(R Z6997 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4032 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R Z4996 u79 79),Z1182,Z1182⟩,⟨(R u106 Z2174 106),Z6305,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4234,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1439 96),(R (R Z5129 u22 22) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2293,(R Z6642 u47 47),Z2293,Z2293⟩,⟨(R Z3206 u128 128),Z7589,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4739 u78 78) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1789,(R Z5430 u91 91),Z1789,Z1789⟩,⟨Z2635,(R (R Z6862 u64 64) u128 128),Z2635,Z2635⟩,Z3540⟩,⟨⟨Z914,(R Z4871 u78 78),Z914,Z914⟩,⟨Z1973,Z5966,Z1973,Z1973⟩,⟨(R u53 Z2758 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4910 u22 22) u79 79) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2021,Z6074,Z2021,Z2021⟩,⟨(R u117 Z2844 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4112 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1288,(R Z5049 u79 79),Z1288,Z1288⟩,⟨Z2216,Z6382,Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R (R Z7382 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4368 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1519,(R (R Z5190 u22 22) u86 86),Z1519,Z1519⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3355,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z658,(R (R (R Z4766 u22 22) u78 78) u86 86),Z658,Z658⟩,⟨(R u4 Z1836 4),Z5529,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2689 u56 56),Z6910,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R Z4937 u79 79) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2060,Z6150,Z2060,Z2060⟩,⟨(R (R u120 Z2911 120) u128 128),Z7190,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4146 u22 22) u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1329,(R (R Z5077 u22 22) u86 86),Z1329,Z1329⟩,⟨Z2237,Z6470,Z2237,Z2237⟩,⟨(R Z3073 u64 64),(R Z7441 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4594,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5266,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z2501 u128 128),(R Z6761 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3413,(R (R Z7758 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z758,(R (R Z4802 u78 78) u91 91),Z758,Z758⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5584,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u120 Z2710 120),Z6941,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,(R (R Z4964 u79 79) u91 91),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6230 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2934 121),(R Z7254 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4185 u22 22) u86 86),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1398,(R (R (R Z5100 u22 22) u86 86) u91 91),Z1398,Z1398⟩,⟨(R u106 Z2271 106),Z6542,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3104 u128 128),Z7491,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4688,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1736 u42 42),Z5384,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2585,(R Z6790 u47 47),Z2585,Z2585⟩,⟨Z3469,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z845 65),(R Z4843 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z5800,Z1959,Z1959⟩,⟨(R u117 Z2741 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4049 u22 22) u79 79) u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1213 96),(R Z5001 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2178 106),Z6322,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2953 57),Z7302,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4250,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5137 u22 22) u86 86),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z6652 u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7617 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z595,(R (R Z4745 u78 78) u79 79),Z595,Z595⟩,⟨Z1802,(R Z5453 u91 91),Z1802,Z1802⟩,⟨Z2646,(R Z6874 u46 46),Z2646,Z2646⟩,Z3548⟩,⟨⟨Z922,(R Z4883 u78 78),Z922,Z922⟩,⟨Z1984,Z5982,Z1984,Z1984⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7064 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4918 u22 22) u79 79) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2026,Z6094,Z2026,Z2026⟩,⟨(R u120 Z2891 120),(R (R Z7166 u64 64) u128 128),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4122 u22 22) u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1305,(R (R Z5057 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2222,Z6402,Z2222,Z2222⟩,⟨(R u57 Z3014 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4410,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1533,Z5202,Z1533,Z1533⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6719,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3373,(R (R Z7696 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z666,(R Z4782 u78 78),Z666,Z666⟩,⟨(R u68 Z1851 68),Z5539,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2693 120),Z6917,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4946 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2065,(R (R Z6166 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u57 Z2918 57),Z7197,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z289,(R (R Z4156 u22 22) u86 86),Z289,Z289⟩,⟨Z1337,(R (R Z5083 u22 22) u86 86),Z1337,Z1337⟩,⟨Z2241,(R (R Z6490 u64 64) u128 128),Z2241,Z2241⟩,⟨Z3086,(R Z7450 u47 47),Z3086,Z3086⟩⟩,⟨⟨Z515,Z4613,Z515,Z515⟩,⟨(R u96 Z1649 96),Z5305,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2505 u128 128),Z6769,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3420,(R Z7764 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z771,(R (R Z4811 u78 78) u91 91),Z771,Z771⟩,⟨(R u117 Z1909 117),Z5662,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2724 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4006 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u95 Z1163 95),(R Z4970 u79 79),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u121 Z2125 121),Z6270,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4189,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1415 u32 32),(R (R Z5106 u22 22) u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2278,Z6562,Z2278,Z2278⟩,⟨Z3158,(R (R Z7530 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z564 4),Z4704,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1750,Z5407,Z1750,Z1750⟩,⟨Z2602,(R (R Z6817 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3489,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z859,(R Z4848 u78 78),Z859,Z859⟩,⟨Z1965,Z5816,Z1965,Z1965⟩,⟨(R u117 Z2745 117),(R (R Z7031 u46 46) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4058 u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z5009 u79 79),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u106 Z2182 106),(R Z6338 u47 47),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7328 u46 46),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4291,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u95 Z1475 95),(R (R Z5147 u22 22) u86 86),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2388,(R (R Z6670 u64 64) u128 128),Z2388,Z2388⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z4750 u78 78) u79 79),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1814,(R Z5478 u91 91),Z1814,Z1814⟩,⟨Z2658,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2658,Z2658⟩,Z3570⟩,⟨⟨Z956,(R Z4893 u78 78),Z956,Z956⟩,⟨Z2004,Z6006,Z2004,Z2004⟩,⟨(R u117 Z2787 117),Z7071,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R Z4922 u79 79) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z6106,Z2030,Z2030⟩,⟨(R u120 Z2898 120),Z7174,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4129 u22 22) u86 86) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1316,(R (R Z5064 u22 22) u86 86),Z1316,Z1316⟩,⟨Z2226,Z6426,Z2226,Z2226⟩,⟨(R u121 Z3028 121),(R (R Z7410 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z461,Z4490,Z461,Z461⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5216 u91 91),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2484,Z6732,Z2484,Z2484⟩,⟨Z3380,(R (R Z7726 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R Z678 u46 46),(R Z4788 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u68 Z1859 68),Z5556,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2699 120),Z6925,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3963,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z4951 u79 79),Z1135,Z1135⟩,⟨(R u120 Z2072 120),Z6182,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2926 57),(R (R Z7214 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z303,(R (R Z4170 u22 22) u86 86),Z303,Z303⟩,⟨Z1344,(R (R (R Z5088 u22 22) u86 86) u91 91),Z1344,Z1344⟩,⟨Z2259,Z6510,Z2259,Z2259⟩,⟨Z3093,(R (R Z7478 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z543 u91 91),Z4649,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1689 65),Z5329,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6778 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R (R Z7802 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R Z784 u32 32),(R Z4817 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨(R u53 Z2731 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4022 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u95 Z1169 95),(R Z4977 u79 79),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u106 Z2167 106),(R (R Z6292 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2942 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4200,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1432 96),(R (R Z5112 u22 22) u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2282 106),(R (R Z6628 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7568,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4734 u78 78) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1765,(R Z5419 u91 91),Z1765,Z1765⟩,⟨Z2611,Z6843,Z2611,Z2611⟩,Z3501⟩,⟨⟨Z899,(R Z4856 u78 78),Z899,Z899⟩,⟨Z1969,Z5868,Z1969,Z1969⟩,⟨(R u117 Z2750 117),Z7037,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4076 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),(R Z5024 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2186 106),(R (R Z6348 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2979 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4322 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1484 95),(R (R Z5175 u22 22) u86 86),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2433,Z6682,Z2433,Z2433⟩,⟨Z3317,(R (R Z7642 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4754 u22 22) u78 78) u86 86),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1818,(R Z5500 u91 91),Z1818,Z1818⟩,⟨Z2662,Z6885,Z2662,Z2662⟩,Z3579⟩,⟨⟨(R Z968 u91 91),(R Z4901 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2009,(R Z6018 u47 47),Z2009,Z2009⟩,⟨(R u53 Z2820 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30140 ok30140)
