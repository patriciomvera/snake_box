import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s36847 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 127557308317728) (lf 90117)) (node (lf 7046766629) (lf 119852807864364) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 1044959917515800588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662171752) (lf 7969786150348663422988) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1384593) (lf 139646432804869) (lf 1153024869840420902) (lf 1384593)) (node (lf 62125695688745) (lf 9298140893534214635566) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215052822) (lf 846761398985261082) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 140747018321934) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243006692703223812) (lf 1144016568389681157) (lf 972891881070067768) (lf 1243006692703223812)) (node (lf 466969) (lf 981886979388588090) (lf 466969) (lf 466969)) (node (lf 8523604055) (lf 114361021259824) (lf 8523604055) (lf 8523604055)) (node (lf 3260685) (lf 1153042460818767892) (lf 3260685) (lf 3260685))) (node (node (lf 14832607373) (lf 1144034161046044762) (lf 972891882009591878) (lf 14832607373)) (node (lf 1630279) (lf 131948912345166) (lf 1630279) (lf 1630279)) (node (lf 1080992019110232232) (lf 1022439174492110918) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506491) (lf 1153018271965249562) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3449251) (lf 8560081973902582349860) (lf 1335431)) (node (lf 3154485291) (lf 1144034160575987756) (lf 3154485291) (lf 3154485291)) (node (lf 131955422757064) (lf 1022435872199081998) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057660081) (lf 999876089398935564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624254603) (lf 981880385204600878) (lf 1153049059096592422) (lf 13624254603)) (node (lf 450611) (lf 8486340043499488362550) (lf 450611) (lf 450611)) (node (lf 9076798002144061571270) (lf 15234220064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065690716) (lf 6789077440436839301140) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14429905047) (lf 1144026464464650316) (lf 140750105329724) (lf 14429905047)) (node (lf 9224218816401005428890) (lf 9371927876426256826426) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585318752055656480) (lf 1022435875017654328) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3277079) (lf 6936723451720333836310) (lf 3277079) (lf 3277079))) (node (node (lf 122056126677134) (lf 1144040758115811430) (lf 140752388227166) (lf 122056126677134)) (node (lf 4899528773) (lf 1135024762163855446) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 17181925584) (lf 1958125) (lf 1958125)) (node (lf 3227975) (lf 792723697592205344) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1351813) (lf 3473791) (lf 990882084149510180) (lf 1351813)) (node (lf 59926672416781) (lf 9297978763947629002798) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134467) (lf 124804502372372) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 7231790287708884205582) (lf 679987) (lf 679987))) (node (node (lf 9731956875) (lf 918834388467810358) (lf 999895880608235568) (lf 9731956875)) (node (lf 3825508373) (lf 1135007169977630774) (lf 3825508373) (lf 3825508373)) (node (lf 51133398278171) (lf 1022418281489170468) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457101795695841518534718) (lf 936838892378947604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416393365) (lf 131950455947342) (lf 8191327249606954909756) (lf 12416393365)) (node (lf 1432213954964701238) (lf 1144026463994495052) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1892455) (lf 1022438074309378108) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 7969840199041750106134) (lf 3227941) (lf 3227941))) (node (node (lf 92370051022980) (lf 95662746484780) (lf 92370051022980) (lf 92370051022980)) (node (lf 8560262142083443769540) (lf 9372081016405773746266) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194661) (lf 936826797213990924) (lf 7584194661) (lf 7584194661)) (node (lf 3490135) (lf 972874282441244704) (lf 3490135) (lf 3490135)))) (node (node (node (lf 204817) (lf 102258474057735) (lf 1153042461892509732) (lf 204817)) (node (lf 91277957943849737030778894) (lf 9298077843139431333934) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443285653) (lf 846759199962005526) (lf 16443285653) (lf 16443285653)) (node (lf 1728691) (lf 6936723447322287325198) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 102263507501114) (lf 8560289146082511536176) (lf 14027202705)) (node (lf 101717107957927) (lf 1144014369366769718) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 846767996055027750) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227907) (lf 1153024868632461332) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 1135024762768031830) (lf 999917870841004094) (lf 14698111123)) (node (lf 5570650179) (lf 9298194953222417596492) (lf 5570650179) (lf 5570650179)) (node (lf 1908841) (lf 124809334456382) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 1044949472826425366) (lf 3244337) (lf 3244337))) (node (node (lf 100617059360931) (lf 1144014369366392876) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 124803965255692) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751535) (lf 114358604791820) (lf 8523751535) (lf 8523751535)) (node (lf 3424613) (lf 999902477677985824) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 999920069864292384) (lf 155659)) (node (lf 11342766245) (lf 138546787237932) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 1022399588314824718) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921200) (lf 936849886958518284) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1646761) (lf 819750798618968110) (lf 140748628934694) (lf 1646761)) (node (lf 11215841098488869093392) (lf 1135002771931299886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 1022435873004388378) (lf 119311441748119) (lf 119311441748119)) (node (lf 206716105719896) (lf 1153030365788028942) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 1237015) (lf 112159112151116) (lf 140751448506424) (lf 1237015)) (node (lf 1531963) (lf 1135009369000886330) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 1022435874480783408) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 936833394954944534) (lf 3211535) (lf 3211535))) (node (node (lf 120958896783500) (lf 126452897726564) (lf 1153040265150922822) (lf 120958896783500)) (node (lf 98531217785703672605851654) (lf 1135033558256894030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 118761215254616) (lf 909421) (lf 909421)) (node (lf 3244351) (lf 1153024869035114522) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 3219847) (lf 936849888569131044) (lf 1597579)) (node (lf 3154468899) (lf 139646433263660) (lf 3154468899) (lf 3154468899)) (node (lf 131955422724240) (lf 140752723230734) (lf 131955422724240) (lf 131955422724240)) (node (lf 141303419117745) (lf 990906276626792460) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7453250302387237781643) (lf 1035923578652311559) (lf 8191183127821809025072) (lf 7453250302387237781643)) (node (lf 12550856883) (lf 918834384776822838) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061472918) (lf 15235416096) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050138345532) (lf 936833394820726804) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214797335) (lf 117656670355534) (lf 1153029269363392572) (lf 2214797335)) (node (lf 8389107771) (lf 1144016568390025274) (lf 8389107771) (lf 8389107771)) (node (lf 1859683) (lf 1044959920468590648) (lf 1859683) (lf 1859683)) (node (lf 3195163) (lf 1153012774138593302) (lf 3195163) (lf 3195163))) (node (node (lf 87650737709102135901454371) (lf 1135039056419192944) (lf 1153043564893814872) (lf 87650737709102135901454371)) (node (lf 7047028805) (lf 9298239994716249522262) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 140751984681048) (lf 1941675) (lf 1941675)) (node (lf 3375437) (lf 114360215437344) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 8926117895) (lf 8117450188125295378468) (lf 188423)) (node (lf 90673421238057828838834188) (lf 7896044228741662457902) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564352197) (lf 138002669142036) (lf 14564352197) (lf 14564352197)) (node (lf 2007267) (lf 936831195394785294) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 100064484425782) (lf 8191246178216592326704) (lf 1187857)) (node (lf 1387139474911428628) (lf 8486466144289054965814) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 104576584825608357357961242) (lf 1022424878559035428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099734106334) (lf 936839991890591764) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269787) (lf 139646433083399) (lf 1153042463503122492) (lf 1269787)) (node (lf 17248526521) (lf 8855401037858544992332) (lf 17248526521) (lf 17248526521)) (node (lf 108203214755541699262988326) (lf 1130525564877914172) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227943) (lf 1153024868766679062) (lf 3227943) (lf 3227943))) (node (node (lf 30239724216359) (lf 1035923578652311596) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107553867) (lf 1135039055815114852) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 7231790286609372577804) (lf 8389501029) (lf 8389501029)) (node (lf 3473755) (lf 140749299908640) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598041) (lf 119855693643820) (lf 6936768496512700645414) (lf 598041)) (node (lf 131403519221903) (lf 1035923578652573742) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098997070428668052) (lf 138002669158422) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974951) (lf 6936768483318561112078) (lf 974951) (lf 974951))) (node (node (lf 1812111379) (lf 981886982408585274) (lf 936852088934596664) (lf 1812111379)) (node (lf 100617327796375) (lf 9298239977124063477814) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810651) (lf 1022425978204897318) (lf 1810651) (lf 1810651)) (node (lf 3514795) (lf 936856484565254164) (lf 3514795) (lf 3514795))) (node (node (lf 12550627475) (lf 1144031961552699399) (lf 1044957166320730174) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 981902372551442510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047274569) (lf 124808530001988) (lf 7047274569) (lf 7047274569)) (node (lf 3391797) (lf 1153042460952985622) (lf 3391797) (lf 3391797))) (node (node (lf 6715398561535624495238) (lf 981886979388424236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124504285601153036) (lf 1022418279878557708) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449927759) (lf 6493992581253686394892) (lf 7449927759) (lf 7449927759)) (node (lf 3408231) (lf 13959151648) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 140753058463776) (lf 548883)) (node (lf 11879653541) (lf 1035945568885194796) (lf 11879653541) (lf 11879653541)) (node (lf 61028197523471) (lf 1022413881966198798) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419363537) (lf 846753699920838668) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812045835) (lf 837765192095219719) (lf 972891879862108198) (lf 1812045835)) (node (lf 11216124826914660876304) (lf 9371981913024715604014) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415303) (lf 140754333941786) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 1044949472289554446) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044238889312262) (lf 981896874993221639) (lf 1153043562746331192) (lf 10256777044238889312262)) (node (lf 94905178124558541550665754) (lf 8486466146488078221370) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587355) (lf 140752723509296) (lf 17114587355) (lf 17114587355)) (node (lf 3195157) (lf 990874387567869974) (lf 3195157) (lf 3195157))) (node (node (lf 14966546583) (lf 139646903238756) (lf 990910679236706392) (lf 14966546583)) (node (lf 127008023060679) (lf 1144052852273938510) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 138003474939996) (lf 909411) (lf 909411)) (node (lf 3547567) (lf 999913476821073946) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 846766894060372004) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1135039055815114796) (lf 11745452171) (lf 11745452171)) (node (lf 5839151123) (lf 1022401787740766228) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464107209818288) (lf 8117540246923703418892) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9887797121270329483268) (lf 1135002772535476270) (lf 936852088397725744) (lf 9887797121270329483268)) (node (lf 12550824083) (lf 8855355989767643299894) (lf 12550824083) (lf 12550824083)) (node (lf 5973401625) (lf 124809334456352) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 846758097832902676) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825410069) (lf 119855827861582) (lf 8191246184813662093372) (lf 3825410069)) (node (lf 16980091067) (lf 9298239979323086733370) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 882808887701962812) (lf 811043) (lf 811043)) (node (lf 3211553) (lf 1153018271696814102) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 1144046255204073479) (lf 1153049062854688862) (lf 11476983971)) (node (lf 14564270279) (lf 1080983764853358682) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 140752723869788) (lf 1958059) (lf 1958059)) (node (lf 3408207) (lf 828753594659684384) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1237127) (lf 139646903238663) (lf 990906278237405220) (lf 1237127)) (node (lf 26941189349391) (lf 8855274920576303972398) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832836805) (lf 140752723279892) (lf 14832836805) (lf 14832836805)) (node (lf 2023651) (lf 738668406630514702) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1135007170716205110) (lf 999913478297468976) (lf 2214731789)) (node (lf 34638441930791) (lf 981884781036519478) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350171) (lf 1022435873675477028) (lf 122610379350171) (lf 122610379350171)) (node (lf 1148555360443678942) (lf 8560081965106489327636) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1270064574753816586) (lf 117656670470230) (lf 999907975236206654) (lf 1270064574753816586)) (node (lf 17181409464) (lf 8486484170782192386124) (lf 17181409464) (lf 17181409464)) (node (lf 128108608413863) (lf 140752723607612) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375405) (lf 140747555192854) (lf 3375405) (lf 3375405))) (node (node (lf 88859811084653856798556166) (lf 837769590141796396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 9372026979807314968678) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 936831195260567564) (lf 8389500973) (lf 8389500973)) (node (lf 3375457) (lf 972878680487821344) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253511) (lf 9060515884) (lf 6936804525309719674918) (lf 1253511)) (node (lf 1071953480082866342) (lf 8043744282121173909550) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232775721031) (lf 1130525562327777302) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 936849887092736014) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 1035930175722176519) (lf 1153024871048380472) (lf 10403094675)) (node (lf 1107986675685277846) (lf 7896125300132025040954) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810637) (lf 1022438072832983078) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 8191246162823429537812) (lf 3211529) (lf 3211529))) (node (node (lf 12684845205) (lf 119853479051271) (lf 8191246189211708604484) (lf 12684845205)) (node (lf 11953832472922519257092) (lf 1135024762163740750) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047258153) (lf 1022439174357893188) (lf 7047258153) (lf 7047258153)) (node (lf 3359031) (lf 140747823382554) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707295297670) (lf 1144016568389681196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1022424876948422668) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 936838891842076684) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 127550328651808) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 6936768495413189017636) (lf 1335429)) (node (lf 15637815465) (lf 119853479051308) (lf 15637815465) (lf 15637815465)) (node (lf 12322920488879339945998) (lf 1022425976594284558) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057856721) (lf 8191201122429109239820) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5033385995) (lf 95662746484743) (lf 8191327237512327004198) (lf 5033385995)) (node (lf 16174686377) (lf 7527109351664846848054) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 101161713991712) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089211) (lf 1153042460416114702) (lf 2089211) (lf 2089211))) (node (node (lf 118209782161559) (lf 1035940073541779532) (lf 972880879511126076) (lf 118209782161559)) (node (lf 102816351084699) (lf 981886980059775034) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376103969) (lf 124806918291512) (lf 6376103969) (lf 6376103969)) (node (lf 3326229) (lf 6936714444521079078934) (lf 3326229) (lf 3326229))) (node (node (lf 122056126677134) (lf 1080990361923141639) (lf 999920077514719324) (lf 122056126677134)) (node (lf 8486466154191170060422) (lf 9298140915524447191126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 127558584238184) (lf 811083) (lf 811083)) (node (lf 3293509) (lf 1153040262198132762) (lf 3293509) (lf 3293509)))) (node (node (node (lf 303109) (lf 3359103) (lf 8117414159328276348964) (lf 303109)) (node (lf 26941055131661) (lf 7896026214343152943150) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 1022413882368851988) (lf 1794259) (lf 1794259)) (node (lf 974931) (lf 1153042460281896972) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 1144009971319816199) (lf 8560136023695180660784) (lf 1171471)) (node (lf 4094058517) (lf 981884780365332534) (lf 4094058517) (lf 4094058517)) (node (lf 14564384921) (lf 17181728800) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529118) (lf 999880487445200916) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5973155865) (lf 126450682937351) (lf 999913479102775356) (lf 5973155865)) (node (lf 69823216705591) (lf 981896874993238092) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 124808529936444) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457315) (lf 1153022669743390742) (lf 3457315) (lf 3457315))) (node (node (lf 3020234789) (lf 1144052852273938439) (lf 3020234789) (lf 3020234789)) (node (lf 15638012101) (lf 9298194960918998990938) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 140754334498910) (lf 2056363) (lf 2056363)) (node (lf 3359063) (lf 1044926379994693664) (lf 3359063) (lf 3359063)))) (node (node (node (lf 204807) (lf 100059182366725) (lf 8191327236412815376420) (lf 204807)) (node (lf 61027123601455) (lf 7896125293534955274286) (lf 61027123601455) (lf 61027123601455)) (node (lf 14564237461) (lf 1022407285433204758) (lf 14564237461) (lf 14564237461)) (node (lf 2056403) (lf 972855590743441422) (lf 2056403) (lf 2056403))) (node (node (lf 11879456911) (lf 1144014369970962486) (lf 8191327243009885143088) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 9371927874227233570870) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 1044959919126413348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050865) (lf 8560117993903508357140) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269899) (lf 1080981567239487574) (lf 122059750096958) (lf 1269899)) (node (lf 1597507) (lf 1080976068271964236) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 13959454782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 8191246163922941165590) (lf 3522861) (lf 3522861))) (node (node (lf 100616656707747) (lf 981884780365135916) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698504331) (lf 1022395190134030348) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 738667307118886924) (lf 16980484301) (lf 16980484301)) (node (lf 3490145) (lf 103358254252064) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253509) (lf 131948911886343) (lf 1153022670817132582) (lf 1253509)) (node (lf 1071952929991475342) (lf 9371909855430677545006) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 52232641372183) (lf 1022407285701640218) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 7969840194643703595022) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1080966174210916410) (lf 140749836894264) (lf 14161207443)) (node (lf 1515577) (lf 8855355991966666555450) (lf 1515577) (lf 1515577)) (node (lf 6376087639) (lf 846773493613166640) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 1044949472692207636) (lf 3326217) (lf 3326217))) (node (node (lf 14832607387) (lf 1080983764853276679) (lf 1044949475913433156) (lf 14832607387)) (node (lf 13490495683) (lf 1080983764853276750) (lf 13490495683) (lf 13490495683)) (node (lf 132506789404873) (lf 124808530018374) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 936839992293244954) (lf 3359035) (lf 3359035))) (node (node (lf 3825541159) (lf 1080976068271767596) (lf 3825541159) (lf 3825541159)) (node (lf 130306960662733) (lf 1022435872064864268) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718439) (lf 8191102043237306908684) (lf 17114718439) (lf 17114718439)) (node (lf 3441003) (lf 999907975236206624) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 17181573152) (lf 90119)) (node (lf 3825606697) (lf 6711525420) (lf 3825606697) (lf 3825606697)) (node (lf 8117504253868195217548) (lf 140752723214348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992432) (lf 8191147079233580695564) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1646737) (lf 139646903238700) (lf 114360349868070) (lf 1646737)) (node (lf 62125695688721) (lf 9371927869829187059758) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038389123694614) (lf 1022424877887946778) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 936856484162600974) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 1144016568860000314) (lf 990906279579582520) (lf 10268876947)) (node (lf 12416639145) (lf 102261292908602) (lf 12416639145) (lf 12416639145)) (node (lf 8523604047) (lf 124808529838128) (lf 8523604047) (lf 8523604047)) (node (lf 3293453) (lf 8560289130689348747284) (lf 3293453) (lf 3293453))) (node (node (lf 103364428988556) (lf 1144034160575987719) (lf 1044949476047650886) (lf 103364428988556)) (node (lf 47834058006599) (lf 138546787418190) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541313192) (lf 1130525565549002822) (lf 128108541313192) (lf 128108541313192)) (node (lf 3522875) (lf 936849887898042394) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3473785) (lf 1153018272636338212) (lf 1597575)) (node (lf 3020251171) (lf 126450683117612) (lf 3020251171) (lf 3020251171)) (node (lf 114912656949392) (lf 1022438071222370318) (lf 114912656949392) (lf 114912656949392)) (node (lf 141303419314385) (lf 140746884104204) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403045515) (lf 981880385338818606) (lf 6936804530807277813808) (lf 10403045515)) (node (lf 483379) (lf 8855274924974350483510) (lf 483379) (lf 483379)) (node (lf 8191327264458147414166) (lf 124807723647008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065690684) (lf 936831195797438484) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 7896026202252887867526) (lf 1144026463994478599) (lf 936856487249608764) (lf 7896026202252887867526)) (node (lf 1126002723126591642) (lf 1035930175722520634) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520355475488) (lf 1022438074040942648) (lf 193520355475488) (lf 193520355475488)) (node (lf 3293463) (lf 7305658333195195957270) (lf 3293463) (lf 3293463))) (node (node (lf 158331889188880) (lf 1144040757645852679) (lf 140753059315816) (lf 158331889188880)) (node (lf 5973286983) (lf 1144031961552814166) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1022438076188426328) (lf 1941731) (lf 1941731)) (node (lf 3293511) (lf 828752495148040224) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1613957) (lf 3506559) (lf 999889283538468900) (lf 1613957)) (node (lf 33538124849165) (lf 9371765740242601426990) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569923) (lf 1022424877485293588) (lf 14698569923) (lf 14698569923)) (node (lf 13651140118577370775602) (lf 936830095883141134) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11745239183) (lf 100064484245558) (lf 140749300023344) (lf 11745239183)) (node (lf 4093943829) (lf 1144014369366589494) (lf 4093943829) (lf 4093943829)) (node (lf 52232909905947) (lf 846766896543399972) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358953199) (lf 8191093040436098662420) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14563877013) (lf 138547391594574) (lf 1153040264479834172) (lf 14563877013)) (node (lf 1432213954964701230) (lf 8043744298613848326220) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 57731273252903) (lf 1130524465366270012) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 8117414151631694954518) (lf 3309861) (lf 3309861))) (node (node (lf 11074289796) (lf 963865983540641836) (lf 11074289796) (lf 11074289796)) (node (lf 1663051) (lf 1080990361923141732) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 1152999579327774732) (lf 8389533805) (lf 8389533805)) (node (lf 3359067) (lf 990888681219162144) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335889) (lf 112159112134700) (lf 1153043561404153892) (lf 335889)) (node (lf 97318524510375) (lf 963865983540903982) (lf 97318524510375) (lf 97318524510375)) (node (lf 1098999269854691524) (lf 1022424877619511318) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9224480056518695862450) (lf 7305658328797149446158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 936845489248256140) (lf 102259816349703) (lf 1153043562209460272) (lf 936845489248256140)) (node (lf 101717107957911) (lf 8855473083357955145782) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369933) (lf 1022420480646676518) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 114359141908500) (lf 3260675) (lf 3260675))) (node (node (lf 12550627467) (lf 1135024762163740679) (lf 140751984590910) (lf 12550627467)) (node (lf 13356277955) (lf 9298239989218691383372) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 127558583386174) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260721) (lf 140751448227862) (lf 3260721) (lf 3260721))) (node (node (lf 127005338427555) (lf 918836583665713196) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132458688525) (lf 1022407284762116108) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 990868890009731084) (lf 7584211023) (lf 7584211023)) (node (lf 3457381) (lf 140750105313312) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 140752253059104) (lf 286731)) (node (lf 11879653543) (lf 139646433083436) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898083468) (lf 124804099473422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419363561) (lf 8191183108030599725068) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7379454317793767374980) (lf 819750793317302279) (lf 936856485773213734) (lf 7379454317793767374980)) (node (lf 91882494582086001678942224) (lf 1144009971320258606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 1022438072027676698) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716105719864) (lf 972891878251495438) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10256632912558071889926) (lf 963882479369502796) (lf 8191327247407931654200) (lf 10256632912558071889926)) (node (lf 34638710399003) (lf 1144016568389845050) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364418639) (lf 1022438073504071728) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 828744798566613014) (lf 3244303) (lf 3244303))) (node (node (lf 990895282450497676) (lf 131950321729636) (lf 8191345269503022563398) (lf 990895282450497676)) (node (lf 98531217821732469624815622) (lf 1144040757645852750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 124809066971224) (lf 893027) (lf 893027)) (node (lf 3277119) (lf 999883785980330010) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3375485) (lf 8117396144929766834212) (lf 1335443)) (node (lf 3959808043) (lf 1080990361923141676) (lf 3959808043) (lf 3959808043)) (node (lf 1080978823225868432) (lf 140747018821646) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464107210014928) (lf 999913475881549836) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1155085) (lf 1035923580867362862) (lf 8560118009296671146032) (lf 1155085)) (node (lf 12282388643) (lf 7896125297933001785398) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 16846028832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 8191048004439824875540) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3825410071) (lf 117653516173319) (lf 936857586761252924) (lf 3825410071)) (node (lf 68723570860077) (lf 8855473085556978401338) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 140752723574840) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 936845489583030294) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 1135039055815114759) (lf 8560289170271767347292) (lf 11208532131)) (node (lf 7047159881) (lf 9372026971011221946454) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 140752723837016) (lf 1958115) (lf 1958115)) (node (lf 3391821) (lf 999889283538255904) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 126452897726469) (lf 936857585150640164) (lf 319495)) (node (lf 1433647) (lf 8043618181331607306286) (lf 1433647) (lf 1433647)) (node (lf 14564352149) (lf 1022438071625023508) (lf 14564352149) (lf 14564352149)) (node (lf 2007251) (lf 8191029986742780477454) (lf 2007251) (lf 2007251))) (node (node (lf 1140973581) (lf 1080963975053443126) (lf 1153030368069730352) (lf 1140973581)) (node (lf 1387141673934684180) (lf 8855401025763917086774) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 104576584825608357357895706) (lf 1022425978070679588) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118619886) (lf 8191102047635353419796) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 50031738707987) (lf 139647037456462) (lf 1153043563014766652) (lf 50031738707987)) (node (lf 17248526513) (lf 9298122895628379537484) (lf 17248526513) (lf 17248526513)) (node (lf 108203214782563297027211302) (lf 1044938474623098940) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260711) (lf 114359276126230) (lf 3260711) (lf 3260711))) (node (node (lf 30239724199971) (lf 1080959575597105196) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107521091) (lf 1144046255204073572) (lf 6107521091) (lf 6107521091)) (node (lf 7315693645) (lf 936830095748923404) (lf 7315693645) (lf 7315693645)) (node (lf 3490139) (lf 846777889042399264) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598057) (lf 6711246853) (lf 8191147093527231856678) (lf 598057)) (node (lf 96218744414351) (lf 1080959575597367342) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269451923604) (lf 1022435872735952918) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974935) (lf 936845489046159374) (lf 974935) (lf 974935))) (node (node (lf 1812127763) (lf 102263507681338) (lf 7969840217733447778360) (lf 1812127763)) (node (lf 135801968320663) (lf 9372026953419035902006) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 124808529756198) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 8560172037099036901396) (lf 3547567) (lf 3547567))) (node (node (lf 12550627467) (lf 1144031962157006934) (lf 140752387293246) (lf 12550627467)) (node (lf 1613893) (lf 117654455763022) (lf 1613893) (lf 1613893)) (node (lf 7047274537) (lf 138002669535300) (lf 7047274537) (lf 7047274537)) (node (lf 3424565) (lf 8560289131788860375062) (lf 3424565) (lf 3424565))) (node (node (lf 8486285992611741450374) (lf 102261292744748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939107644646129676) (lf 846753702403866636) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 6789140486433576091660) (lf 7449927727) (lf 7449927727)) (node (lf 3424615) (lf 118753161887776) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 936839992964333604) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1080981565829988396) (lf 12416524453) (lf 12416524453)) (node (lf 12322920488879339946054) (lf 1022418280012775438) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 141303419363505) (lf 936852085981806604) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2885787659) (lf 837765197262700590) (lf 999913477626380326) (lf 2885787659)) (node (lf 11879702697) (lf 9298239972726016966702) (lf 11879702697) (lf 11879702697)) (node (lf 119311441649815) (lf 124805575901216) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 140751448162318) (lf 1007707) (lf 1007707))) (node (node (lf 10256777044238822162438) (lf 112159112331340) (lf 1153049060304551992) (lf 10256777044238822162438)) (node (lf 94905178124558541550600218) (lf 8855401027962940342330) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587351) (lf 140754334122032) (lf 17114587351) (lf 17114587351)) (node (lf 3227925) (lf 1044917583901622294) (lf 3227925) (lf 3227925))) (node (node (lf 14966546575) (lf 139646433263623) (lf 999917878491463768) (lf 14966546575)) (node (lf 127008023044291) (lf 981902373222563926) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007727) (lf 122059750137950) (lf 1007727) (lf 1007727)) (node (lf 3178821) (lf 1044949473094860826) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3473789) (lf 7231970443788607258660) (lf 1089541)) (node (lf 12550758563) (lf 1144046255204073516) (lf 12550758563) (lf 12550758563)) (node (lf 6107586627) (lf 124804502126612) (lf 6107586627) (lf 6107586627)) (node (lf 9445818464106941382832) (lf 8191327223218675843084) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13758472331) (lf 1135002771930857479) (lf 7969840213335401267248) (lf 13758472331)) (node (lf 837769598262853778) (lf 9298077847537477845046) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729161) (lf 124809468690464) (lf 729161) (lf 729161)) (node (lf 9445872513899808129212) (lf 891794094777696276) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5972893717) (lf 8926298190) (lf 1153030368875036732) (lf 5972893717)) (node (lf 16980091067) (lf 9372026955618059157562) (lf 16980091067) (lf 16980091067)) (node (lf 1892579) (lf 1022424880169648188) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 6936804516513626652694) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 1144046255808168048) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 1135026961187111002) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 1044959923018727518) (lf 1859787) (lf 1859787)) (node (lf 3440975) (lf 91263626166304) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1368199) (lf 95666437472300) (lf 999913477492162596) (lf 1368199)) (node (lf 34637904994343) (lf 9297996778346138517550) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443482329) (lf 140754333892628) (lf 16443482329) (lf 16443482329)) (node (lf 2023635) (lf 792711602964267022) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1144014369366392837) (lf 1044949474571255856) (lf 3288473613)) (node (lf 34638441930775) (lf 8486484158687564480566) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029675210) (lf 1022438072698765348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304359002353) (lf 1153018271562596372) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1270064576834265106) (lf 117656804687958) (lf 140750776483902) (lf 1270064576834265106)) (node (lf 17181409456) (lf 9298140910026889052236) (lf 17181409456) (lf 17181409456)) (node (lf 131407143297191) (lf 140754334220348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391789) (lf 936856484699471894) (lf 3391789) (lf 3391789))) (node (node (lf 88859811120682653817520134) (lf 918834384642424876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698520779) (lf 9372081023002843512934) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 8191029985643268849676) (lf 7315497005) (lf 7315497005)) (node (lf 3408225) (lf 999900278654697504) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384583) (lf 126452763508780) (lf 936849888703348774) (lf 1384583)) (node (lf 8781442908838841073806) (lf 963865984480493614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775720983) (lf 1044959918186889238) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 1153022669206519822) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1035930177937129530) (lf 114361557827640) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8043699252721969889338) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2072797) (lf 1044959919260631078) (lf 2072797) (lf 2072797)) (node (lf 3227913) (lf 8560181044298291658772) (lf 3227913) (lf 3227913))) (node (node (lf 14832328853) (lf 1035947769988956250) (lf 972891881875374148) (lf 14832328853)) (node (lf 97926681079912863791333380) (lf 1144031961552699470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161865) (lf 1130525565414785092) (lf 7584161865) (lf 7584161865)) (node (lf 3424567) (lf 936838892781600794) (lf 3424567) (lf 3424567))) (node (node (lf 1384489) (lf 963882476215304236) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 1022425976460066828) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194343) (lf 7969732107153134878732) (lf 16175194343) (lf 16175194343)) (node (lf 3342697) (lf 17180377120) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 936845490522554404) (lf 1597573)) (node (lf 15637881001) (lf 1035947767908483116) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644899552838074382) (lf 114358739558414) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057856689) (lf 1153024868095590412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9597722763) (lf 95666571952174) (lf 8191345251910836518950) (lf 9597722763)) (node (lf 16174686353) (lf 837769591484006454) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068487) (lf 124806918242336) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056411) (lf 1153043559927758862) (lf 2056411) (lf 2056411))) (node (node (lf 12282159251) (lf 1080976069681348684) (lf 990895278289043516) (lf 12282159251)) (node (lf 1126003273486450858) (lf 8486484160886587736122) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6376071201) (lf 1022424879901212728) (lf 6376071201) (lf 6376071201)) (node (lf 3162391) (lf 936838892513165334) (lf 3162391) (lf 3162391))) (node (node (lf 14899429526) (lf 1135033558861054054) (lf 1044956073788506204) (lf 14899429526)) (node (lf 1035945575462789254) (lf 9371927891819419615318) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811051) (lf 138004280246376) (lf 811051) (lf 811051)) (node (lf 3342661) (lf 8560289133987883630618) (lf 3342661) (lf 3342661)))) (node (node (node (lf 565253) (lf 3383707) (lf 8191201135623248773156) (lf 565253)) (node (lf 33538393350181) (lf 8043600166933097791534) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728707) (lf 1022418280415428628) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 1153043559793541132) (lf 974899) (lf 974899))) (node (node (lf 9961448974183116652550) (lf 1144009971924451374) (lf 1153024870511509552) (lf 9961448974183116652550)) (node (lf 3422855189) (lf 100062269653046) (lf 3422855189) (lf 3422855189)) (node (lf 119311374549144) (lf 17181925408) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529086) (lf 140747420729364) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893333) (lf 126452897726542) (lf 1044949475376562236) (lf 10268893333)) (node (lf 69823216705583) (lf 1035940071326990412) (lf 69823216705583) (lf 69823216705583)) (node (lf 13134568226422340206660) (lf 138002669469756) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522851) (lf 846759197478977558) (lf 3522851) (lf 3522851))) (node (node (lf 6778331173) (lf 1144052852877934716) (lf 6778331173) (lf 6778331173)) (node (lf 14564335817) (lf 9371981937213971415130) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 140753059471464) (lf 1663147) (lf 1663147)) (node (lf 3408215) (lf 828759092217905184) (lf 3408215) (lf 3408215)))) (node (node (node (lf 335879) (lf 100064484048940) (lf 1153040262869221412) (lf 335879)) (node (lf 25841409253391) (lf 8043699246124900122670) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449493) (lf 1022408384944848918) (lf 16443449493) (lf 16443449493)) (node (lf 2056371) (lf 140747018076174) (lf 2056371) (lf 2056371))) (node (node (lf 14026940559) (lf 918836587491065914) (lf 1153040263674527792) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 1035927976699265078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 140752723410980) (lf 1810525) (lf 1810525)) (node (lf 141304291885296) (lf 1153022669609173012) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1532059) (lf 1080981565829988359) (lf 127557308317758) (lf 1532059)) (node (lf 4765294659) (lf 1135019264605716556) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 15235416126) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522863) (lf 1153030366324899862) (lf 3522863) (lf 3522863))) (node (node (lf 100617059377319) (lf 100062269456428) (lf 100617059377319) (lf 100617059377319)) (node (lf 981896882577490058) (lf 1022398488668962828) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 138554573168844) (lf 792710503452639244) (lf 138554573168844) (lf 138554573168844)) (node (lf 3514795) (lf 114361826246688) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 138547391594540) (lf 846767993571999782) (lf 1384581)) (node (lf 1450033) (lf 981880382990008366) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 1022408385213284378) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 8117414147233648443406) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 1135009369605242938) (lf 936856486981173304) (lf 12013756563)) (node (lf 3825655833) (lf 9298077849736501100602) (lf 3825655833) (lf 3825655833)) (node (lf 6376087631) (lf 1022420481317765168) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 140751448211476) (lf 3178765) (lf 3178765))) (node (node (lf 12684796045) (lf 1080983766396960858) (lf 140751448604740) (lf 12684796045)) (node (lf 13758931139) (lf 1135026961187029070) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404841) (lf 138002669551686) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 8191102050933888303130) (lf 3391803) (lf 3391803))) (node (node (lf 7046766631) (lf 1135019264605519916) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 1022438071088152588) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 6789194529629104635916) (lf 16040911023) (lf 16040911023)) (node (lf 3457387) (lf 118761215164448) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 999917870841004064) (lf 155655)) (node (lf 7046832169) (lf 126450682937388) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 140754333827084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171696) (lf 1153018271025725452) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1384601) (lf 139646432804871) (lf 990883183661137958) (lf 1384601)) (node (lf 62125695672361) (lf 1035923578652753966) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110882003) (lf 124808529657882) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 1153029266276384782) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220755) (lf 1144016568389681159) (lf 999913478834339896) (lf 1220755)) (node (lf 12416639129) (lf 1035930175722340410) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 114361021456432) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326221) (lf 1153043560330412052) (lf 3326221) (lf 3326221))) (node (node (lf 120956615032972) (lf 1144034161180262490) (lf 140751448621126) (lf 120956615032972)) (node (lf 56630687948871) (lf 139646433263694) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110232232) (lf 1044959921408114758) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162431) (lf 8191183115727181119514) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1204363) (lf 3506553) (lf 6936804524210208047140) (lf 1204363)) (node (lf 3959791659) (lf 131948912345132) (lf 3959791659) (lf 3959791659)) (node (lf 1080978823225868432) (lf 1044959917650018318) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419314353) (lf 936857583540027404) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11476787339) (lf 95666437914670) (lf 7231952435987167510576) (lf 11476787339)) (node (lf 3959873587) (lf 9297996782744185028662) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 124807857881120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065559612) (lf 7969669061156398088212) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 1253401) (lf 1144026464598868044) (lf 7969876248729490063420) (lf 1253401)) (node (lf 1548349) (lf 1080966172667314234) (lf 1548349) (lf 1548349)) (node (lf 193520355442720) (lf 1130524465097834552) (lf 193520355442720) (lf 193520355442720)) (node (lf 3326231) (lf 936839992024809494) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 1144040758250029158) (lf 8191345279398627213400) (lf 1335331)) (node (lf 7047028807) (lf 8855473100950141190230) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 1022439175700070488) (lf 2056429) (lf 2056429)) (node (lf 3342663) (lf 846766893925957664) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3539327) (lf 140748494716964) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 7527109347266800336942) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569875) (lf 1022425976996937748) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 1153002877996924942) (lf 2023669) (lf 2023669))) (node (node (lf 11745222795) (lf 100060793061383) (lf 936856486444302384) (lf 11745222795)) (node (lf 1387141674337452068) (lf 8043744286519220420662) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 50033349713947) (lf 1022420480512458788) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304358953183) (lf 8560027921910960783380) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14564139161) (lf 138547525812302) (lf 8191345264005464424508) (lf 14564139161)) (node (lf 1432213954964668462) (lf 963882477154910284) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 108203214782563847118798918) (lf 999902478013808700) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 8191201127926667378710) (lf 3162407) (lf 3162407))) (node (node (lf 11275640964) (lf 981880382318559276) (lf 11275640964) (lf 11275640964)) (node (lf 5302231115) (lf 1135033558256894052) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 666609712812425228) (lf 7584194637) (lf 7584194637)) (node (lf 3391835) (lf 999895880608120864) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598033) (lf 8926117932) (lf 1153049058962374692) (lf 598033)) (node (lf 97318524510351) (lf 981880382318821422) (lf 97318524510351) (lf 97318524510351)) (node (lf 990910679371776148) (lf 1022425977131155478) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2072821) (lf 936839991487938574) (lf 2072821) (lf 2072821))) (node (node (lf 1204243) (lf 102263641718842) (lf 1153049059767681072) (lf 1204243)) (node (lf 101717107859607) (lf 9298194941127789690934) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 124805710331942) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 990873288056487956) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 1135024762902249558) (lf 999920069864292414) (lf 14698111115)) (node (lf 13624729795) (lf 9372026965513663807564) (lf 13624729795) (lf 13624729795)) (node (lf 7047274597) (lf 17181728830) (lf 7047274597) (lf 7047274597)) (node (lf 3309873) (lf 1153040261929697302) (lf 3309873) (lf 3309873))) (node (node (lf 127005875298467) (lf 102259816349740) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458639373) (lf 1022408384273760268) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 999876089398689804) (lf 7584210991) (lf 7584210991)) (node (lf 3539301) (lf 107756703432736) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3506545) (lf 1044957166320730144) (lf 548875)) (node (lf 12416524455) (lf 981902372551442476) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 1022407284896333838) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074449) (lf 8560117989505461846028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1138699) (lf 819750798753185838) (lf 8191246172719034187814) (lf 1138699)) (node (lf 11216124826914795126800) (lf 8855473078959908634670) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804653084887) (lf 1044959918455324698) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716105588792) (lf 990906276761010190) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 10256777027746147745798) (lf 981896874993221637) (lf 8191345261806441168952) (lf 10256777027746147745798)) (node (lf 34638576050203) (lf 8043744288718243676218) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612375) (lf 1022439173015715888) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293455) (lf 114359275880470) (lf 3293455) (lf 3293455))) (node (node (lf 120958896734348) (lf 138547391594596) (lf 1153042464174211142) (lf 120958896734348)) (node (lf 98531217821735768226848774) (lf 1135039055815114830) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893003) (lf 138003206504536) (lf 893003) (lf 893003)) (node (lf 3309887) (lf 8191246166121964421146) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 3391869) (lf 8560118002699601379364) (lf 1597587)) (node (lf 11745452195) (lf 1135033558256893996) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 140754333843470) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 1044949472155336716) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9887652990688889487364) (lf 1080959577006932014) (lf 1153022671488221232) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 8043699250522946633782) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 118753900298272) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131228) (lf 738671705165398036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5972893719) (lf 117656804573262) (lf 7969885255928744820796) (lf 5972893719)) (node (lf 8389107757) (lf 9298194943326812946490) (lf 8389107757) (lf 8389107757)) (node (lf 843875) (lf 103360737296444) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 8117360108436166410262) (lf 3277083) (lf 3277083))) (node (node (lf 11476967587) (lf 1135039056553410672) (lf 1153043565162250332) (lf 11476967587)) (node (lf 13490512069) (lf 9372081014206750490710) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 1022439175968505948) (lf 2056431) (lf 2056431)) (node (lf 3457357) (lf 1044925280483049504) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 131950321729543) (lf 8191246171619522560036) (lf 581639)) (node (lf 26941189349415) (lf 837765194913890350) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832787605) (lf 1022439171136667668) (lf 14832787605) (lf 14832787605)) (node (lf 2007219) (lf 1153003977508569102) (lf 2007219) (lf 2007219))) (node (node (lf 2214731791) (lf 1080963973643681799) (lf 972891880533196848) (lf 2214731791)) (node (lf 1499191) (lf 9298122883533751631926) (lf 1499191) (lf 1499191)) (node (lf 104576584816600607743361050) (lf 114360215953444) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061709118619870) (lf 936845489448812564) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 50031738707979) (lf 981902375437156438) (lf 1153049060572987452) (lf 50031738707979)) (node (lf 17248493745) (lf 9371909871923351961676) (lf 17248493745) (lf 17248493745)) (node (lf 131407277777095) (lf 1044959920737026108) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309863) (lf 990874387568115734) (lf 3309863) (lf 3309863))) (node (node (lf 56628540203047) (lf 1135002771930857516) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521035) (lf 1144052852273938532) (lf 6107521035) (lf 6107521035)) (node (lf 7315693613) (lf 8191020978444014092300) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 891813885987192864) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605869320014184452) (lf 8926298156) (lf 8560081975002093977638) (lf 79791760605869320014184452)) (node (lf 131403384938639) (lf 1135002771931119662) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854576788) (lf 1022438071759241238) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 974903) (lf 7969786151448175050766) (lf 974903) (lf 974903))) (node (node (lf 3422740499) (lf 102263641899066) (lf 8191201146618365050936) (lf 3422740499)) (node (lf 828762948696850582) (lf 9372080996614564446262) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16980353243) (lf 138002669289510) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 1153029266679037972) (lf 3383707) (lf 3383707))) (node (node (lf 14698373275) (lf 119853479051269) (lf 140753058463806) (lf 14698373275)) (node (lf 55530505150531) (lf 1035945568885194830) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584161893) (lf 1022435875822960708) (lf 7584161893) (lf 7584161893)) (node (lf 3473717) (lf 1153049058022850582) (lf 3473717) (lf 3473717))) (node (node (lf 8486322021408760414342) (lf 1080966172666970156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301387) (lf 1022420478901846028) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735119) (lf 6936714439023520940044) (lf 8523735119) (lf 8523735119)) (node (lf 3457383) (lf 120952453578784) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 8191102056431446442020) (lf 1138821)) (node (lf 15637749925) (lf 1135024762163740716) (lf 15637749925) (lf 15637749925)) (node (lf 12322848423038629232654) (lf 846754801915494414) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507191877809) (lf 7969840193544191967244) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812062219) (lf 918829990421299246) (lf 1044949473900167206) (lf 1812062219)) (node (lf 11879702673) (lf 9372026949020989390894) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415255) (lf 124805710135328) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 1153040261392826382) (lf 1007675) (lf 1007675))) (node (node (lf 12282175639) (lf 112159246549068) (lf 882808885621538876) (lf 12282175639)) (node (lf 94905178115550791936065562) (lf 9298122885732774887482) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139652943790294) (lf 846777891659677752) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277077) (lf 140747554947094) (lf 3277077) (lf 3277077))) (node (node (lf 14966513807) (lf 139647037456484) (lf 1044953874765250648) (lf 14966513807)) (node (lf 963880284776317062) (lf 8486484176279750525014) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909387) (lf 124809469624414) (lf 909387) (lf 909387)) (node (lf 3195205) (lf 140751448260634) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106501) (lf 3506557) (lf 936852087592419364) (lf 106501)) (node (lf 12550758539) (lf 1144052852273938476) (lf 12550758539) (lf 12550758539)) (node (lf 6107586579) (lf 1022407285298987028) (lf 6107586579) (lf 6107586579)) (node (lf 9445818463007429755056) (lf 1153040261258608652) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13758505101) (lf 1135002772669693998) (lf 8117414165925346115632) (lf 13758505101)) (node (lf 3825623077) (lf 9371864823832450269238) (lf 3825623077) (lf 3825623077)) (node (lf 729113) (lf 127558583386144) (lf 729113) (lf 729113)) (node (lf 9335178535360133824700) (lf 114359141662740) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825475609) (lf 9060515918) (lf 972891881338503228) (lf 3825475609)) (node (lf 2072765) (lf 9372080998813587701818) (lf 2072765) (lf 2072765)) (node (lf 1859779) (lf 891816086956720188) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 936849887629606934) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 1144052852273938437) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 1144034160576069722) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 1130531064717836382) (lf 1859755) (lf 1859755)) (node (lf 3457359) (lf 114360349671456) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1630343) (lf 95660598984711) (lf 1044949473765949476) (lf 1630343)) (node (lf 26941189316623) (lf 9371783754641110941742) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836757) (lf 1022401787874983958) (lf 14832836757) (lf 14832836757)) (node (lf 2023603) (lf 828740400520101902) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1144014369836744758) (lf 140751448440880) (lf 3288604689)) (node (lf 31339772698647) (lf 8855419040162426601526) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 1022439172210409508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249067261) (lf 936849887495389204) (lf 17249067261) (lf 17249067261))) (node (node (lf 1270064576834265098) (lf 1035945571099918422) (lf 118761215164478) (lf 1270064576834265098)) (node (lf 17181376688) (lf 9371927886321861476428) (lf 17181376688) (lf 17181376688)) (node (lf 135805189808295) (lf 124807723647038) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440941) (lf 8191237156723686408214) (lf 3440941) (lf 3440941))) (node (node (lf 88859811120685952352403462) (lf 100060793061420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980235) (lf 9372081028500401651824) (lf 13758980235) (lf 13758980235)) (node (lf 16980517101) (lf 1153003977374351372) (lf 16980517101) (lf 16980517101)) (node (lf 3440993) (lf 1044936275599491104) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1646727) (lf 126450682658823) (lf 8191183122324250886182) (lf 1646727)) (node (lf 1071953480082866318) (lf 8486466139891008454702) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48934106488855) (lf 140752723296278) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 846754799432466446) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 1080966174076698682) (lf 990893079265787960) (lf 10403111059)) (node (lf 1107986675685179542) (lf 918836585276473402) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16980353229) (lf 140752723427366) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 990906277163663380) (lf 3260681) (lf 3260681))) (node (node (lf 12684845197) (lf 1035947770123173978) (lf 990906280384888900) (lf 12684845197)) (node (lf 11953940559313576148996) (lf 119853479051342) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161833) (lf 1044959921273897028) (lf 7584161833) (lf 7584161833)) (node (lf 3473719) (lf 8191093043734633545754) (lf 3473719) (lf 3473719))) (node (node (lf 2751782949) (lf 981896874993221676) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 124808529543180) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734831) (lf 8191093036038052151308) (lf 17114734831) (lf 17114734831)) (node (lf 3359083) (lf 114362363183136) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 7969786163542802956324) (lf 1138823)) (node (lf 8560118009301034123428) (lf 1080983764853276716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132505178579145) (lf 124808529559566) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 114358605037580) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403029131) (lf 963865983540641799) (lf 1153042462026727462) (lf 10403029131)) (node (lf 1080961229026295952) (lf 8043618185729653817398) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976533143) (lf 103360737280032) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 1153049057485979662) (lf 2056379) (lf 2056379))) (node (node (lf 14429642899) (lf 1080976069815566412) (lf 999902477678002236) (lf 14429642899)) (node (lf 1126003273486450842) (lf 8855419042361449857082) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241853473) (lf 124808529903672) (lf 6241853473) (lf 6241853473)) (node (lf 3211543) (lf 8191093041535610290198) (lf 3211543) (lf 3211543))) (node (node (lf 14899429518) (lf 1135033558256893959) (lf 140752254009436) (lf 14899429518)) (node (lf 1035945575395639430) (lf 1035945568885309526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 614443) (lf 17181573219) (lf 614443) (lf 614443)) (node (lf 3162439) (lf 1153043560733065242) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155205) (lf 3408255) (lf 1153024869706203172) (lf 1155205)) (node (lf 26941055082509) (lf 8486322024702932336686) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 846758100450377748) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 1153049057351761932) (lf 811091) (lf 811091))) (node (node (lf 9961593089371192508422) (lf 837769590141796359) (lf 114361020956720) (lf 9961593089371192508422)) (node (lf 4094107685) (lf 1035927976699084854) (lf 4094107685) (lf 4094107685)) (node (lf 1794139) (lf 1022408385884373028) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 6789140490831622602772) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 131950321729614) (lf 140751448539196) (lf 12416393367)) (node (lf 69823216672815) (lf 1080976068271784012) (lf 69823216672815) (lf 69823216672815)) (node (lf 13134568226422340206628) (lf 972880880249536572) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3178789) (lf 7305757412386998288406) (lf 3178789) (lf 3178789))) (node (node (lf 6778363941) (lf 819750793317302316) (lf 6778363941) (lf 6778363941)) (node (lf 15638077641) (lf 9298239996915272777818) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 639588115048153100) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424599) (lf 846773490995822624) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598023) (lf 100059182366727) (lf 8191345250811324891172) (lf 598023)) (node (lf 34637770743823) (lf 918829988206706734) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832672917) (lf 1022413882503069718) (lf 14832672917) (lf 14832672917)) (node (lf 1859795) (lf 936838891976294414) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 918836587625283642) (lf 8191345257408394657840) (lf 11879456909)) (node (lf 93696104703966975552176150) (lf 1080963973644058678) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241869901) (lf 1022413883576811558) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 936852086518677524) (lf 3162371) (lf 3162371))) (node (node (lf 1794203) (lf 1080981567373705302) (lf 17181573182) (lf 1794203)) (node (lf 5570601027) (lf 1144026463994675276) (lf 5570601027) (lf 5570601027)) (node (lf 9076843046387410583718) (lf 16846028862) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178801) (lf 972891878788366358) (lf 3178801) (lf 3178801))) (node (node (lf 127005338443943) (lf 1080963973643681836) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 1022399588180606988) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 828739301008474124) (lf 1957999) (lf 1957999)) (node (lf 3375461) (lf 972880879511109664) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646725) (lf 138546786959367) (lf 936852087726637094) (lf 1646725)) (node (lf 26941189365801) (lf 8486484154289517969454) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151174) (lf 1022413882771505178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 1153024868229808142) (lf 17114783959) (lf 17114783959))) (node (node (lf 7748434236364146507923) (lf 1135009369000722439) (lf 8560172056890246201400) (lf 7748434236364146507923)) (node (lf 466999) (lf 9371864826031473524794) (lf 466999) (lf 466999)) (node (lf 8523604059) (lf 124806381420592) (lf 8523604059) (lf 8523604059)) (node (lf 3195149) (lf 8191327227616722354196) (lf 3195149) (lf 3195149))) (node (node (lf 14832279693) (lf 1135026961791287386) (lf 8191327254005001420868) (lf 14832279693)) (node (lf 13758963909) (lf 1144034160575987790) (lf 13758963909) (lf 13758963909)) (node (lf 131957033582792) (lf 1022435875957178438) (lf 131957033582792) (lf 131957033582792)) (node (lf 3440955) (lf 7231916395095520575514) (lf 3440955) (lf 3440955))) (node (node (lf 3288670245) (lf 1144026463994478636) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 1022439170599796748) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 7231916387398939181068) (lf 17114718383) (lf 17114718383)) (node (lf 3506539) (lf 120960238452768) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 548871) (lf 3441009) (lf 140751984590880) (lf 548871)) (node (lf 7046897705) (lf 131948912164908) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132620) (lf 1022398488803180558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662138928) (lf 7231952416195958210572) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1646745) (lf 139647037456428) (lf 999890383050096678) (lf 1646745)) (node (lf 62125695672337) (lf 1080959575597547566) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748167) (lf 138002669191194) (lf 119311441748167) (lf 119311441748167)) (node (lf 7047159865) (lf 8117459183229922230286) (lf 7047159865) (lf 7047159865))) (node (node (lf 1253525) (lf 1144016568994218042) (lf 1044949475108126776) (lf 1253525)) (node (lf 101717040758936) (lf 1080966172667134010) (lf 101717040758936) (lf 101717040758936)) (node (lf 69825364451415) (lf 138002669371440) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 1153049057888632852) (lf 3162383) (lf 3162383))) (node (node (lf 120958896783508) (lf 126452763508836) (lf 8191327255104513048646) (lf 120958896783508)) (node (lf 98530627489893313900199942) (lf 1080990361923141710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033337000) (lf 140752723689542) (lf 131957033337000) (lf 131957033337000)) (node (lf 3211583) (lf 1153022670011826202) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7231952429390097743908) (lf 1335435)) (node (lf 3020251147) (lf 138546787418156) (lf 3020251147) (lf 3020251147)) (node (lf 131955422757008) (lf 140747018625038) (lf 131955422757008) (lf 131955422757008)) (node (lf 132506789224625) (lf 8191246158425383026700) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624270987) (lf 1035923580733145134) (lf 936849889374437424) (lf 13624270987)) (node (lf 3691405347) (lf 9371783759039157452854) (lf 3691405347) (lf 3691405347)) (node (lf 9076770979996205891734) (lf 13959454752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050138345532) (lf 8559964871516177481748) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1677910037) (lf 117653516173317) (lf 8117450201319434911804) (lf 1677910037)) (node (lf 4094124077) (lf 1135009369001066554) (lf 4094124077) (lf 4094124077)) (node (lf 193520221224992) (lf 999900278990553144) (lf 193520221224992) (lf 193520221224992)) (node (lf 3162395) (lf 8191102048734865047574) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 1135039055815114757) (lf 1153042465382170712) (lf 2617548835)) (node (lf 5973286981) (lf 9298194958719975735382) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707)) (node (lf 3342667) (lf 90164114522144) (lf 3342667) (lf 3342667)))) (node (node (node (lf 122887) (lf 95666437472263) (lf 936856485638996004) (lf 122887)) (node (lf 90673421238059478307651596) (lf 837765193437495342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832836819) (lf 124808529608724) (lf 14832836819) (lf 14832836819)) (node (lf 2056437) (lf 6936651389728249266190) (lf 2056437) (lf 2056437))) (node (node (lf 783705509597364358) (lf 981884783385329718) (lf 1153029268558086192) (lf 783705509597364358)) (node (lf 1387141674337452052) (lf 963870382527004726) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 104576584825608357357961290) (lf 124805576114212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358887647) (lf 1153011674492731412) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 972878684850667668) (lf 139646903238734) (lf 8560280145480326545468) (lf 972878684850667668)) (node (lf 12685090993) (lf 8486466156383682871372) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563847118798886) (lf 1022439173821022268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 8560136009401529499670) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 95664222879788) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 1144040757645852772) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 6051198665889813790732) (lf 7584194605) (lf 7584194605)) (node (lf 3440987) (lf 1044931877552914464) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335897) (lf 117656670355500) (lf 6789194543922755797030) (lf 335897)) (node (lf 97318524477583) (lf 95664223141934) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269854691476) (lf 124808529625110) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1040503) (lf 1153012773601722382) (lf 1040503) (lf 1040503))) (node (node (lf 1543675923) (lf 963872583899070522) (lf 846777889176649784) (lf 1543675923)) (node (lf 135802102669463) (lf 9371981917422762115126) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353243) (lf 1022424878693253158) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 999880487445446676) (lf 3416479) (lf 3416479))) (node (node (lf 14698373275) (lf 1144031962022789206) (lf 140752253059134) (lf 14698373275)) (node (lf 14161600707) (lf 9372081008709192351820) (lf 14161600707) (lf 14161600707)) (node (lf 7584161895) (lf 1022425980218163268) (lf 7584161895) (lf 7584161895)) (node (lf 3375413) (lf 8191345243114743496726) (lf 3375413) (lf 3375413))) (node (node (lf 127005875364007) (lf 963872580610506796) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285601153092) (lf 1022413881831981068) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523735143) (lf 140746883858444) (lf 8523735143) (lf 8523735143)) (node (lf 3359079) (lf 108856349278240) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 140752387293216) (lf 286739)) (node (lf 15637749927) (lf 117654455762988) (lf 15637749927) (lf 15637749927)) (node (lf 52232104501263) (lf 1022408384407977998) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192074417) (lf 1153022669072302092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1006739467) (lf 837765197128482862) (lf 1153030367398641702) (lf 1006739467)) (node (lf 11216124826914795094032) (lf 9298194936729743179822) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881943) (lf 140752723329050) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 999913476015767566) (lf 1024123) (lf 1024123))) (node (node (lf 84023517546404981246148614) (lf 981896877879017548) (lf 8560280143281303289912) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 963872581550260282) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070935) (lf 1044959919931719728) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 972859988789952534) (lf 3178773) (lf 3178773))) (node (node (lf 10403111055) (lf 139646433263621) (lf 1153043563685855302) (lf 10403111055)) (node (lf 127007083520195) (lf 1144046255204073550) (lf 127007083520195) (lf 127007083520195)) (node (lf 892971) (lf 124809335406684) (lf 892971) (lf 892971)) (node (lf 3350935) (lf 972891879056801818) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1153022670682914852) (lf 1597603)) (node (lf 12550791339) (lf 1144040757645852716) (lf 12550791339) (lf 12550791339)) (node (lf 6107619411) (lf 1022399588717477908) (lf 6107619411) (lf 6107619411)) (node (lf 8892402629997261095088) (lf 140751448145932) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9887797105876965343236) (lf 1080959575597105159) (lf 846773491130138672) (lf 9887797105876965343236)) (node (lf 12550824099) (lf 918834386253217846) (lf 12550824099) (lf 12550824099)) (node (lf 729175) (lf 124809065988128) (lf 729175) (lf 729175)) (node (lf 9445872513900345131196) (lf 828743699054985236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214797333) (lf 119855693643854) (lf 8117459208518689669180) (lf 2214797333)) (node (lf 1548475) (lf 9371981919621785370682) (lf 1548475) (lf 1548475)) (node (lf 811075) (lf 124807186726972) (lf 811075) (lf 811075)) (node (lf 3178785) (lf 8191147084731138834454) (lf 3178785) (lf 3178785))) (node (node (lf 12013838499) (lf 1144046255673950320) (lf 1153049062720471132) (lf 12013838499)) (node (lf 14027399367) (lf 1035947767908565082) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 1044959922884509788) (lf 1958091) (lf 1958091)) (node (lf 3359055) (lf 140748494503968) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1171591) (lf 138547391594503) (lf 972891879727890468) (lf 1171591)) (node (lf 34637904994347) (lf 8486340039101441851438) (lf 34637904994347) (lf 34637904994347)) (node (lf 14161584277) (lf 1044959918052671508) (lf 14161584277) (lf 14161584277)) (node (lf 2056439) (lf 1153006176531857422) (lf 2056439) (lf 2056439))) (node (node (lf 3288473615) (lf 1135007170581987382) (lf 990906279042711600) (lf 3288473615)) (node (lf 31339772796951) (lf 9371909859828724056118) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825607806998102042) (lf 124808529739812) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153061709118554334) (lf 8191147083631627206676) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1270046982567772170) (lf 981902375571374166) (lf 114362363183166) (lf 1270046982567772170)) (node (lf 12617973936) (lf 981896875664425036) (lf 12617973936) (lf 12617973936)) (node (lf 135805324288167) (lf 140750105632828) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326247) (lf 999881586957074454) (lf 3326247) (lf 3326247))) (node (node (lf 88858040197222780681601030) (lf 1144009971319816236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 9298240003512342544486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8389501005) (lf 1153002877862707212) (lf 8389501005) (lf 8389501005)) (node (lf 3318163) (lf 114361557778464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187975) (lf 6711246855) (lf 1153018272770555942) (lf 1187975)) (node (lf 792729753094504590) (lf 1144009971320078382) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1761367) (lf 1022439171270885398) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 1153018271159943182) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 1035930175722176517) (lf 8560136028093227171896) (lf 10134659219)) (node (lf 1107986675685277862) (lf 918836583800078394) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16980353229) (lf 1022435873809694758) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 936857584076898324) (lf 3178761) (lf 3178761))) (node (node (lf 10403094669) (lf 119855693725786) (lf 936857587298123844) (lf 10403094669)) (node (lf 55530505183301) (lf 1080981565829988430) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258185) (lf 1022438074846249028) (lf 7047258185) (lf 7047258185)) (node (lf 3522869) (lf 114359544315930) (lf 3522869) (lf 3522869))) (node (node (lf 8486322024707362447494) (lf 1135009369000722476) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724082829) (lf 124803965501452) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 7231862344203410636812) (lf 8523735087) (lf 8523735087)) (node (lf 3539303) (lf 122052099424288) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 6789194542823244169252) (lf 1204357)) (node (lf 12416589993) (lf 1144031961552699436) (lf 12416589993) (lf 12416589993)) (node (lf 12322920480632667160590) (lf 1022424877082640398) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419347177) (lf 8117414146134136815628) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2885902347) (lf 95666437734446) (lf 140751448358950) (lf 2885902347)) (node (lf 16174686383) (lf 9372080992216517935150) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631495) (lf 124806381305888) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072827) (lf 8191345238716696985614) (lf 2072827) (lf 2072827))) (node (node (lf 14429659287) (lf 1035940073407561804) (lf 114361826263100) (lf 14429659287)) (node (lf 94905178124557991190806554) (lf 9371909862027747311674) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376104025) (lf 1022420481854636088) (lf 6376104025) (lf 6376104025)) (node (lf 3293461) (lf 6789140491931134230550) (lf 3293461) (lf 3293461))) (node (node (lf 10335993998) (lf 1080990363332509798) (lf 140751985573976) (lf 10335993998)) (node (lf 1035937878814244998) (lf 8855419057754612645974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909355) (lf 138003609157726) (lf 909355) (lf 909355)) (node (lf 3227973) (lf 8191327230915257237530) (lf 3227973) (lf 3227973)))) (node (node (node (lf 172037) (lf 3539325) (lf 7969840206738331500580) (lf 172037)) (node (lf 837765199679471754) (lf 819750794927980590) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761491) (lf 1022408384810631188) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 8191345237617185357836) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 1144009971790233646) (lf 8191201142220318539824) (lf 918813498284261508)) (node (lf 4094058533) (lf 963870381587415094) (lf 4094058533) (lf 4094058533)) (node (lf 14564384969) (lf 17180680224) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 972858889278324756) (lf 2089087) (lf 2089087))) (node (node (lf 5972959257) (lf 126452763508814) (lf 990906279848017980) (lf 5972959257)) (node (lf 34638576148527) (lf 963882476215320652) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 114361826566204) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 7969822184643240591382) (lf 3326241) (lf 3326241))) (node (node (lf 8338730055520019054755) (lf 1144052852743716988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 8855473103149164445786) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 140752723886174) (lf 2056395) (lf 2056395)) (node (lf 3490127) (lf 999890383049900064) (lf 3490127) (lf 3490127)))) (node (node (node (lf 139271) (lf 95666571690028) (lf 140751448342564) (lf 139271)) (node (lf 34637904994319) (lf 918829986730311726) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443449541) (lf 124804636344342) (lf 16443449541) (lf 16443449541)) (node (lf 2056419) (lf 114358739009550) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 1144014369366392839) (lf 8117540266714912718896) (lf 9731956877)) (node (lf 34638307581975) (lf 9298140897932261146678) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 1130525563267301412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067249) (lf 7969822183543728963604) (lf 17249067249) (lf 17249067249))) (node (node (lf 1269907) (lf 1080981565829988357) (lf 120960238452798) (lf 1269907)) (node (lf 140750106329264) (lf 1035940071327170636) (lf 140750106329264) (lf 140750106329264)) (node (lf 9076870068535266394310) (lf 124807857881150) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457325) (lf 936857584211116054) (lf 3457325) (lf 3457325))) (node (node (lf 96218610196643) (lf 963870381587218476) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698504387) (lf 138001326563388) (lf 14698504387) (lf 14698504387)) (node (lf 16175177933) (lf 8191048000041778364428) (lf 16175177933) (lf 16175177933)) (node (lf 3473761) (lf 140749836845088) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1187973) (lf 131950321729580) (lf 8560118003799113007142) (lf 1187973)) (node (lf 1071953480082833550) (lf 9298122879135705120814) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 47834326425623) (lf 124804904779802) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 936852086116024334) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1080966172666970119) (lf 999900278654746680) (lf 12013723795)) (node (lf 1107986125593821334) (lf 8486421110491804434490) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 1022418282294476848) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 999913476418420756) (lf 3293449) (lf 3293449))) (node (node (lf 14832328845) (lf 1080983766262743130) (lf 999913479639646276) (lf 14832328845)) (node (lf 11953940561512800755716) (lf 1035947767908483150) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807456308923179341512744) (lf 140752723673156) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522871) (lf 6936723453919357091866) (lf 3522871) (lf 3522871))) (node (node (lf 3288670247) (lf 112156897542188) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 138002669076492) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 1153011673955860492) (lf 16175194287) (lf 16175194287)) (node (lf 3391851) (lf 114362497417248) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 8191147092427720228900) (lf 1204359)) (node (lf 1400875) (lf 1135026961187029036) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 138002669092878) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347121) (lf 990868890009976844) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11476770955) (lf 963865986829303854) (lf 1153043561538371622) (lf 11476770955)) (node (lf 1466419) (lf 837769592960401462) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 124807186710560) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 675621310113693716) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 1135019265209892940) (lf 1044938474622795836) (lf 118209782145171)) (node (lf 1126003273486385306) (lf 9298140900131284402234) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 193520355475544) (lf 138002669436984) (lf 193520355475544) (lf 193520355475544)) (node (lf 3227927) (lf 8560027923010472411158) (lf 3227927) (lf 3227927))) (node (node (lf 14899396750) (lf 1135033558995271782) (lf 1044957173300133982) (lf 14899396750)) (node (lf 1646665) (lf 1080981565830103126) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 17181728976) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211591) (lf 747687700647411744) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1220741) (lf 3441023) (lf 114360215650340) (lf 1220741)) (node (lf 33538393350157) (lf 8855256906177794457646) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 1022420479438716948) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 666610812324053006) (lf 811059) (lf 811059))) (node (node (lf 81605370723237347941498886) (lf 837769595309211702) (lf 990888681219276848) (lf 81605370723237347941498886)) (node (lf 4094107669) (lf 1080963973643878454) (lf 4094107669) (lf 4094107669)) (node (lf 52233044189211) (lf 1022413883442593828) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544365527102) (lf 7231862348601457147924) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877015) (lf 131948912164871) (lf 8117540273311982485564) (lf 14563877015)) (node (lf 1432179320012849198) (lf 1135019264605536332) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 13134568224772871192612) (lf 990895278759051324) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3195173) (lf 936852086652895254) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 837765192095219756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 9372026973210245202010) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 6493893502061884063756) (lf 1941613) (lf 1941613)) (node (lf 3473751) (lf 114361020842016) (lf 3473751) (lf 3473751)))) (node (node (node (lf 335877) (lf 102263507337260) (lf 8560280132286187012132) (lf 335877)) (node (lf 34637770711055) (lf 8855355985369596788782) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443482261) (lf 1022418280549646358) (lf 16443482261) (lf 16443482261)) (node (lf 1859763) (lf 1153011674090078222) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 102259816349701) (lf 1153042462697816112) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 1135007169977810998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369947) (lf 1022418281623388198) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 8191201126827155750932) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 1135024762163740677) (lf 990910671452045374) (lf 12550627475)) (node (lf 5033746499) (lf 8855473095452583051340) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 124809065988158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 999913476552638486) (lf 3211569) (lf 3211569))) (node (node (lf 127005875314855) (lf 1135007169977434156) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458688581) (lf 1022401787203895308) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211047) (lf 846753699786391564) (lf 7584211047) (lf 7584211047)) (node (lf 3391845) (lf 990895278289027104) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253521) (lf 138547525812268) (lf 8191201136722760400934) (lf 1253521)) (node (lf 62125695688749) (lf 8855419035764380090414) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 1022418280818081818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 114358739255310) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220629) (lf 1135009369739460666) (lf 8191246182614638837816) (lf 1220629)) (node (lf 466985) (lf 963872580610670650) (lf 466985) (lf 466985)) (node (lf 6376054863) (lf 1022424879364341808) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 8191345242015231868948) (lf 3244301) (lf 3244301))) (node (node (lf 14832607381) (lf 1135026961925505114) (lf 8191345268403510935620) (lf 14832607381)) (node (lf 918844288368394372) (lf 126450683117646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131957033582760) (lf 1022438074980466758) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473723) (lf 8191147086930162090010) (lf 3473723) (lf 3473723))) (node (node (lf 3825541157) (lf 117653516173356) (lf 3825541157) (lf 3825541157)) (node (lf 130305886822541) (lf 1130525561656688652) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 936845488911941644) (lf 1974385) (lf 1974385)) (node (lf 3539307) (lf 122059750096928) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p36847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9e4138726a57b1cd4913d22700d946f634e85bb046608d48de52bb865e4a7a95cc2150b094ade217847ea56b15442c152b3822a022a958c5e10d714abe2fb86308ff71fec2cf52ad8bea1b22955c5f704e14aa633e86c8a4d71a7433082af056249ac26c46e78dce20b2925c6930b9e492a376c6ed10561a8a953c69d045e0c7a952c22f0b794a8e1e885bca5431a7411785fd0da21954191529f82b64a42942d2850f794a76326866108cd4a6e41d87c2a4bf1a4c26584c90b2a497a35fc6910d7d4a663e985228d63199427986b0a52f17b435f51ed8d3a47b294ac5f50d9d1f6633986bc8f8b1a3c41c883d0dda1b9c41587c525291ba637487d8a52b132c2c686a0a527178433986b8a49f1a7492752918d3a0aa418e527f8ba249fc35c528f887610f4018528d8d3a1b42945c69d06454a2634e816d24b512a6342812105ed128e254865309454a1e2f786910ce60cf435d5285904220fa941c6910d42490c940c6910cde179c35d454b8a5a152a93fd2430d4d49f6299853703d549ee8e686b88feb1bb43fa859ea4f3167c415883b0fe949de14b83528f971ba43e5527589be49c218dc69d063549ce2e784e124e3142434886a110561bb43e1883923cd49be41787c4a4db0f64935c3d700610f461ea83d10061109e21387c4a4d3200c3025267905a1b9c4028604a4cb158c2a35263a47e20fa930c2a90645497e31c86b8a4bb14d429b8030a4b710fc28784d8a4b319c428586b8a4af20cc3d6c80b0f59495642086b8a4a7180c928c82d105e2012927c2a9063549368e48802a49720e4376882b09c21a82924c6910d75491e13f8604a48b1a1409082f0a48748a441c52418fce1bb440186008eb7198425546eb8dd61d6a91fc8210fd51fde3fb859ea47b0e142a5523b8fda202c3df523990161fea91bc2a5061d48d62c7859d0c0a094420c523384560a9418b5231887e1a14287812109551ae634886b8a45f1994356522d898e0fa43e1883b0f5148ae3e19229907620aa913c8010de94896156866301f20bc2911c363072d488602082090356070290fc711243b20a43984155887e13520a9c1550012054a90dc0d10345017e031805f012202b290cc003000a053a8dcc6832371485e1d78424a42b195433084a0890b121424686629f8f48547dd82071f8d485610182051fa9484e01f8141011547fe2a883b323fd484629985530b79483602a920c86230cac1885209a4124002907cff707423fd2906c3650729482e0d88236a4130ea47fa5207a36e0e6c1d683af08014816006800106e13e7e7cf8fb903ea3eb27cfc1fb04023e7a8ffc05323fd480e029820d01153ac60b781751d6148061e985bca3ff07b40178398892f126c24b8662a3fb0ebc21451fb80aa0ecc04551f9877a188c2c2473f90521cfa8fbc20900a606ac0f651f580a6082c0f7479d904e1e72354c68f0ef21e0437686e910561f2c265858d0d5147ce2fe86caa3e30ef404551e5887e1a6c26c83d7072d478e41d877883b30aac18181d905dd478634882a50ce60c5c8ee86baa3ab477c28f44278dce20f2210c4210106109a8e8c3c507d146ee8dd84d8a38b14ac2e691d4974b04842524ae3945647945e791e10dda1f445e891e323a22b8c5db84ed02ba1a5c8e2850f174a47be257851ea38b10e426a4ae3945647945e784f314562b8c8e28b2aa3db0c7418f864d0b521ad28e2c15b23ca2f3c19a8697238a0c728e1c71f10321c2a571cbd1145647945e791d1238620f43738811066a265c8f78339064e47b457182ab1786070c0de9038a3df47945e791d1066a0c9c88d51ed866a1a5c348833915c60c9c69f8d410cce0a8c321842d085e2e9433286850cc5470e27e91c2a3a347945e791ed176e13748e88b5ea3db136c34b815d23da10e426b51ed89b6473e34b85a70cca473a8f4c69b07a6135a8f2cbd10d224784376882b0ef547865e887c3107247848f18bd1179e47943488b870bda1ae431c86710ce647a45d28ae323d704840cd51e9829205745db84df0991479627b91e5176e137c5c391e78d2217b41e486b90c72131a8f2c4f70d22143c5d28b870ce247928f1c503170d478619a8bd109e61a5c41c87f523c22edc0ae91e30d6a192c8e184f709a9478e8f18b5f0ba61a5c34885a70b5246fc5e18b2b0a562e1c11285ed078a167a8e1c6910cce470a8f2c5ed0d71478e34b85d907a61ad432584d6a3c31a5c5e891e116be17648e351e189fa20e43e1869109ba0f1c26386392385477e8e487d08ef7174419686a286271a448ef43118d220c44376882b06261dec373883d23bf1afc2c486a2a3bb20f48edc82f0ef50c46348877910720c4431d86bca3b30a8c18751d789e61ab28eac1bd0a7d0c4e189858f0d45474e34887c30f8a1bb4373882b107a1a842c486b8a3a3136c26f8bcf0d2e19942ec91cf866a1ad28e2c69d0c9a47145af85d909de1ad28e6c59f107a1fde41787f6a397173c35151c9907620e28e3c6650d69471634b8bd109fa0f1c26e8693238a20f437387c50fee132c26381490c7a0c7c10f822f151a28ac2f785d30b3d47161548ae30ce6470e35c85ed170d47063748842a37f135c3308320a37b135c8ddc443088a00c28dcc5330bf6079c2af51b786ca0e728dac67f0da146ce27384d28aff13fc1e28385082515f62be80890afd) (ReplayFast.packedGroup 6 0x73e02581ce83ab012c0ea437780760dda080c03702010e260268388871701341c54387809a0e1a1c6c04d07191af634886bc8a8f14b42a34753905e1d4a3d5c82f0f551f6e41787de8e7720ec39d47b990761f9a3d0c83b0f711dc641d87708dc72004371474b90021d2a380c8010e011d8e40087628dc32064370479790321e5a3a4c8190e911c7e40c871e8e272064389479190321e8237bc7910ded1dde3c887768edf1e443b747598f221d623e0c7db0f811fe640587fa8353202c0d447f3901620223f0c821103d1dae410876a8f1f20843f043cf8f1e0f3a3cdc78f0f351f3e3c787f28f4b1e3c3d2478d8f9e1e323b2c7cf0ec91d363e7874c8e871f3c3a146df90521b7a3cac8290f291ca641487288dbb209c36e4785904e1e123a2c8270e89190e40b86428f4f2054321473b901e190a2cfc7ff0b3d1ce63fe859e8df31fe42cf43cf8f4e0f3a0d4c73903511bde39d81a880db1be403646f18dee01b2377c6f100d91b96377806c80271b9400946e38dc6004a370c6e100251b7e36f80128f071e0c3c89373908a1b02932c5df0a5a499294bc691252d0c3e34a830e862f1a5418b43158d2a0c52350c68f0d411a9e34786a6a3971a3c8e546c18d221b02265c6930995133e34984ce898f1a4c26344c98d261322266c693099914f6295853c8a7f14ac29f536380aa4d8a994c69926514cae299932a88db015423652958d324a5295fc697257d4ab634c92aca5531a6495451c78d2e471a358c6970d61488e02a9222a4b317b492c525b8d36496a0aac69b02a947fe10791fea3f3086c8fc51f38d3247ca0f4c05303d107ae02981ea83db014c0f641f180a607c21ccc05507310e7602a839c872f01541cb439580aa0e521cdc055073546de02a91b68d9b1a6436646cb8d321b2a367c6990d9d1b2634c86c88da31a6436851b58d3246d20f7c05303dd135634d84d489b31a6c26c44d38d36134a26bc69b09ad46ce34d91b2836f14dc0db43698a6a0da2063c04f018d157e299855e8247014409140b7807a02da2aec5330ab9156e299855a8ab314cc2ac45578a66155a0e2c0410389070602081c0838701040e1437f80860dfa18ec69d06390c7e34e831e86431a74190477b8d1e1dea35ac6970d691ace34b86b28d5f1a5c35746ad8d2e1ab29afc68f26bd4d6e347935aa37f1a6c8df534d80824d32961c69b258549f6029927ca6e308fc11d8df68dbb1b74009536f814e16f29b6c3990a6a0d9c331536b8cc603f49b4c5b50b6602a492e5367805a00941ed5365831a061c04e80b6a383179c2a347b78d2217b420c86c123821eda9b1c365072d4d86027805304e54d7e3498695163d4d762e681bd04894d6e349869117814d66295852d17894d5e1e28418a6ab140c2808b70a6a717bc2f38a8ea6a310dc234534f8a0613f45bd4eb99f563ae41608fd2a69b01cc01081c0a697014402982f68ddb1a3c3765349a3921f729a3c33b066e23529a2c85b10a60cdc42f53438a5a17ac33b9342a59b08ac41cc33b107120b6966882ca68707342a348398bde1a3c41c53418b921a8e34786a2a67f0b14122933d8eda1d5e4058756a45306f481746a58d1e1a928ecc22b23b1447e2f9862c90731a8c9148838a22b445488f47b590161ed288ac53922291de628386b88ddb1bb43bc4487890e198a99dc2b30cc54ce634a822b066e0c3a99bc2c50fc71f8c405876ca66b0914999c7e110421d52409c821085a204a998c1bd19894cbe0fa8cf2a62f4c5c036432384ca0c8a996c06d262e02c2995c5f30ab14ca62fa86ca8f871f0c41d93278fa2147a992c5f7052e18b23f5c7eb10421eca991c80b0fc51bce40c86f300d94c863f0882110614c7e09e808aa63b122c249819e8e37209c38d531b8fda1f22408c82f1022190a479c32911e51bd637a806ca60f4c1c38f471190521c4298cc32913e14c5e98086f0a62b1d943e7870ca627039c0864db99b724c4634c931116e713e427d84fd16e54c4634d8699261b4c34987cb9b09fe2df2986c5010a062da290ec1a30dfb487437e530b867a294a97ecaa525fa2bb23b9c8210ee54c2641088139026190a3b4c82f0ed11c1e4138706a60f206439952eba5d62f045c8850517594c163f6877ea6070cdc576523b8cea11f491d8544a60320a437e52eba602141c97553019732142c5bd52ff86724bf619d8a4090ff0c9c43f52fb870a24d297cc4fd17254bde283850916d51bd637a810110021c5297ac04f04f11d0640c8740a5e726444ca808aa5e3036c04552ef828a022a976c29706a94bae2848b70a5d30a6c14c808aa5cf17dc13a52e58d2e13cc8e3446d887e0d9c1ca446588ca192c23652e386ce0d8c23152e18d3219ec2fc86caa5bf1a5419c87d8a45f1a6c273922ea3af1a5c33291d68f7b20843de51b3887246ca96ec7db0f6d4b6e070808aa5b31e443c152d78eea1fb640587eca473167c91c877ea46f1a5419c9236a5ab108489b483990721de435dc6910d7618ec18752d3a3c620aa968c5a50b4246d2967c42f09f2131a966c82f0fa54b2e1978167254d4b2641587af90761eba91ec52d24794b1e19792a6a58b19bc2f386b8a58716cc32e84d6a5830e142a2525f8f8a497a95fc5d50db21aba930c69d24c149b61dc808aa37f0f4c21c84e509ad46f634e91bd064246fc15782b124d9)) (q (ReplayFast.packedGroup 6 0x53cea648688a9e31a249d38544a9df49242cb830ea9db1a2ca75c7e1100d53a634085568f4f1fe43d354e7842a0712a72c2a10e75538e1dc837ea9c3042416d538f89be4e3c91d54dfa456132240fc385103d53762f085c50c01536e112830ea9b309ec30154d7835607a2a5ec5e10cce15b4a5e9248a98f531c42054d58fb62012a69d45b107d53462b6853d299f532434554cd886e12eaa65c56d0a7553263ed881ca7974f2c41154c78fe6180aa62d1c90d71530e19486a2a983493435c54bf82ce46fa8d7c543235d52f692686008eef4d0c0e687ef0eee0b7aa5dc25f039d52e606681a2a96f048c07cc0f901ee198aa5ac22d03c652ce2fd8270881716842d784048807102c2d38402a9630abc1198320a95f0e841ad810129120dc2a56c54303a152ae00180aea95304f410682e5060d0e362a181d1071a1e943a754a78e36042aa52c3f506fd15362a68396a947034401a804901ce1bd2a50c5a90b76101aa4fc3bf0b0506ee3ca871100d6019c080801103760dd2392c7a50e493d6602680491eb122462fc86d0911722e4448833911151c161b8879b0e0952762c280850975526e070842aa93301fc25d549787f610aaa4ac0df0851524e085800f039d5246a448100a91f10e4274815d09a94e0e1e99382a91b19143298466a91716842d78406a9131e6c38c5487a90e13e427f8a64a90f29c427d8a62a90b02240408428a4a7170c9295483874a1bcaa40c68502421d6e3ad84a8a8ff1a0c2fd81e70ab10bd61f783fd0b790bb617a865505d951f610d941aa8f7112422b8662a8f3035ca2e547781ce0402a3ac493277551ce17382e30cc551c60748100a8df12741ca546d8e3a1c44080546b801202baa34c0e702021c3c38d87fca8c7023ca315467a6021c22a31c0bd28c61c22a32c0eb02a2043438f872aa8c74c0405746bba392478c35d42f38cbe19441795461a4924774187545f84220702929d2530d411f1626f84fd0f8949b6021926ca8bb026c05b545b8fc21a2aa2cc7c11049515e27e8a70a8ab19ac25784f908f9514e336866b1599514639d881aa89f4c8429d544d8c760c3aa25c0eb0215512606780cd1f7d3afe01b803b00723afaa23cd7d19de150c6d354458cc212928ddc3ad2375510e3f0883ea883313c1618cd8a5f34be45d1543f89e2119aa1ec043007a1012a1dc2a9285550e692186a4a86f17bc36054358ed60b1a6eec2c11bb950ce3d787a8a8630804913542f86624a42a16c7010e2950ae117928aa853199c35e542783ce0bdaa12c5cf0d4d508e31c8595098d508633f86caa83f16c4945541d8552198aa02c6672809506e1df8586a83306f429e541785424c22a0ac63b0d81504e19487fea82319fc8f9540f8cd24c22a06c2ab03d5502e06880b0a81306f416254078b9217445124427884e132aa02c6a124861af2a01c599098d500604d8030a7ff17f436853fd8ba21a829fdd1d324bd4fe63408558a5af4b5c16c47c58f8a1af28ecc5f123b14e5e21784af272e4e129fbc235063d4e5e9cb847ea7eb02e413a53f38fc21a329f8c73b10554af695e81a2a7df12bc95b53ed839a41ea9f5d1b3239f139c8e753e986fe11929f3d22b09954f961bd8462a7374e6c36851bd82ce46f29f1c16727bd4f8611282a306294f7e1e984eb09ad4f7633393d4a7b7172435053d989ea1ad28f6c33323d94f5e1198235251d1b2633d85f90d914f568e984c70b1a165435092430d714f4e942847ea7a31f4c3e886e723924f3e35085890d714f368e484c70b2a1ae29e5d3230a754f262b093c78702155a9e2c43908c54f0e92186a2a78306bc0e053bf82ce0cbc8de53bd81b609d29ddc36307294ee6271937b259f4b3c41a53b78f82190a9dac5f90cf60ec41df8556a76717e433d855f0aae083c2c353b1886e118a9d7c20f03d14eb61b8879b00d94eae40b93a98d124e9e3dc881aa74b204441e53a38f96190a9d0c6e710394e7e2b2868aa73b086c2c2539b8b620c7a9ccc27504ee08b40f653978f7a1f1a9cac22f06354e4e9c784caa023404480386871fad4e463788765051d47068e091b0a71f48ac353538d866a1ac29c5c6df0e114e2638d86e4a70f0a54149808aa70b13741e387faa707139421c84d2a7031374941537f8bfa1b3a9bec2a3062d4dee27193798b9e1a829bbc67d23e54b062e784e125824dd691586a0a65b1ed43e45313891612ea967c6e90a3d1ab62ec84f50d594b0621784e125070f1c263527f8422071291dc3c9098d48d63788765052148ce2e784e3250548b619a86aea40f172435351e7895e1a228f2c22b062d478610c85848f671ecc3de847ca3b308843fc51c1a2221a1c8d451bb86c60e6241dc5650d1120be01a932c905317c491a48278d2648b2410c68f24fd207e296923a90331a6c8dd48178cea4b0240ac055240d203e02a91e4901714248f34809867247822bfc5e90afd200629691c086471a7419147ff8d2a47623fec04926251fee34992ce8fcf0cdc91947d98d221f623efc3bb0845152629685488a7714ac29d45458a5a15120dfc039037d0dce01d837286e300ec1b8437580760dd2056c035015902be01a80ae816300d4058410f8092043a086c0490219044e024811282230124088410b8092042a05dc047017502fe02380be817b011c05e41d1809607420e9c04b03a5) (q (ReplayFast.packedGroup 6 0x59b60fd85392cd7069c0df536f81b2031cadc936e817f003405f5669846209b49b7566780761e5c379800706e1599637e921aacc717fc1485661a602589ab2fc3e528c559761fd8422acb70f7421153b3a76615f2b2cc04301be0fdc045802306fd595e3b18734acab036c063562981be58a28f8c21923e1594e07082190c4e0a72b28c3f706fd593e1b1837eac9b036c211564b8b9e0f1c27083e6ac9319f4994415f82c6057c92e5647878a0f9ab22c5350a66197432884a12c870ebc1cb54998012042a13bc083293109be13b85b104dd59062fe85f914d158fe29685df0fe958f642286beac7710fc28684d2ac73193417856378b86530a404c22b101158d62f98556ac671f448e49258ac631444366559781ce565a9d5c66b095e4eaab17c12728ed58b636b9328ac574c04b03562987ee02dab13c08f019602bab12c1a7039d588e00f801702860eec04556218762022aaf3c1292bcd587e3d2806cac3b0ea495e561b8bfe1082b0cc02d09260e52087c10f2c2f1c941c55615828a0c1aae7c38b2b9e0dd2b09c55103d958462a883b3072d583e1d78394ac1b0ecc1ca557faafe068ab05c3f7084558263938150ac0f024405756058436022ab01c4e92c0310e426b5597824e51b4acb55ff811e032c05e55fd81ce57ee08095f98e2257de39881a2abeb0eecaa655f3828a480aaf8c67f0d99135621c84d4abdf0eec25d55eda8e6048aa41c04d290557ae00a801d01151c16008800907ca1c1405755e987ca02baaf3c049257957961dd848b0729578e026835b2759578610d8582abbf04bca3840a1813e02842de55dd84be02eaaedc73303455766042808909751bd601b86f4abaf0d6c2a18388abab10dc255545d87fa5172ae9c3bb085557461d0835b070e0dc4ae7c7950f3d099613282690b7952be07494ae867f0c2c19f55cd88ea0432ae5c0df07de028405b55c98aa21612ae3c3b30aa24d8aae2c74d03a5570e01c812d00920eaca1855c187360e7404195bf8052031aa34c12728d156f621484232b77175c20455b9814a099406353bb875a4eea8f8c0e123e156de13381eb004e031aadac095017556ce29e87db8fb61fa2ad8cda70a3636caad7c0a324b90bce028805305e556b602880f52b57056492e4c3f987e330468b82c3187556a60668c1cab4f18a421055a5824e565e073810aab2b56546cc532fab2e4cbc66c55a38c4a15f2ad0c7150201567e068959d812202b2acdc53728bd56660678c1c987f566461f82bd1869566615f82c11989565e10081fb197956561d48d68ab2703445fa5591806e00ec621558f8136031aac6d4eb0c05337666e8d0f03ee33ca66ec20503f63372ab1c3b12ac5562e65495899b16146c6ca55878c4e4e72ac2d5610e61560e3fc877f062952f62e094bcab031c1c05d557fa94e1cbaabec5372a9155ee69186871b4555e68f1876698ff31fc63c82c1186155de29c8ca2aaeb04a40865573809a0124632557181aa48d2ab7c6510cba14cc29a8397094d55b66c7851d1b1555ae29b9569842a0702ab3c4f92acb10bc26455638a6614d42458398aac34c04056555f87e655761da837eaa8300fcaa0555b8ca2197c178555999b2313c1608d28aaaf144caaac3bb2aa752642145551876a037c1fb842aaa9f1b7c3af549781be525a9b0d36124b9553606f8422aa971d14372554984260702aa3c12f03f6528aaa2c5390589550e64d8c93058230ca6d2cd811b4a11d4637554181e2027492e553f8da64ab2a9ec3bd0c4e54ee0708428aa7305940b08030aa6f17843339248aa63140458652b587664ad22aac0490aaa39329b6c5a10b5209d22aac04b1cce52a4739804d1d124db42a88e9d0aaa1a1c74a4c2d83660aca2aac04b1cce488472f8c29185a0134744936d0aaa54c407c953505d2198c2259536aa630134744804b1cce4db42a88e9d29524884739953d1cbd4db60258e67009a3a24028953105d60ba41728e7326da124c74a95392a754db6739804b1cce0134744936d2442397ca9c8e9d2a7b1a1c74a845b2a6d54e61079538a6db01347448e73185a4db41d883b31d2a54ee3438e9caa630134744804b1cce54c40f6802b2a6a3a54a548e730d0e3a74a9cc3b30b0554de1608e44aa6b04fc2498122aa63012c73391f71cbe012c733820d1ce602141608e4501de54c472d52b5841e4ad2a99c20d03d954c60268e89024612742498e9b0a363a52356c6650d5941a612f9068a8ab10bca2a53af855e08cc18d50b78abe4ebc2ab4e199c3240ec11e90b6aa5f0d44314834eaa5b014402781a0aa571b5c94a526b8cc249aaa94c42f099d549e9f9883ea98b531440d552587a6134aa91c21303895486338842f0c69547e26787cb10864962a8ed3c30d71546621795188c6b137c9ea46338c6a168431948178a5a205aa8dd22b0999546626f95178d4248ac91d55158cd6137c25795138d424e843445511854219e439d550f8a8a1a241c084ad0941543628686d0aa1753ac30053ab8bc614b42b393aa8f731ee4415550990661fcc300526b89b20f6493547798ce21de2a83c6e70d4554161e28412a5134a240b685bb2515540e2b68688aa0313bc8e354ff8792104aa7ec331249d507634e941ca9f7472496254f9a5b2211492454f587a6496a145c0ad29ea0a2aa7bc0d3051202b4a7ad3010ebd) (ReplayFast.packedGroup 6 0x5782bd9c2d322195ec6028804f032d50d6a1a8830a54b1a749ca865f25494fb619e93ecaf5f5e04a9b431786720a9426984d709ee052418b86bcaf5b1594bc7c5cd2f1d5eae27686b2af5307343be877305b1500e08b97468d670cd435953c98c024f242095343906220ac984929b28054c169bc924324b11f9e2b387e7260a4d0abd3c5f7264a5e96137820f27315e8e1de8422af4308acbbf54e185f25382bcfc56d29e6532ab5dc3332d755e7634a82252daf0f14b6b4317a3ba0c5a944c1cd2e0949ae0b6850f24d64a22bcdc5670a895e6633392b0aea71a4c35c883f2ea620f2bcbc5330afa36ea999d33326b95e5615182caaf2709ecbc8c2f906a95e3e0de94192f1b1f8c1655579854608940de83152af20b2a957c297255d5e2e151866728c30cec2f7822b28c15e2613f94c6af0f4c243e384c68d67175436c86b2af0b0c54b1dd1e30fb95436a8685af2c755e0e1188278af0320f48ed94daaeff17c41e287f4888717dc34d85d708855c461e49710aefb0a5c1375307a60e0442bbdc6e30e695de62759524aeef17bcb495775ab1e0672400c56510015dce0ae91eaadeb14b4b7a57718aca5062b5cc32f2d71152e2f3854a90730cac11285d110715dbe19d974eaedb0cbc948576b84560c52bb4c3d32c755a161949684a7e30a8c9f894c2aecf17043fc5765818609baadbc20b2b6d5d8e105829caec3501c350575f8cfe58b2baec685087e048428784a4ade30aacb78450d8a1a5432badc15d02a914360ae85af0a195d6633e866282ab143c0aa450d887e143426c57578bfa543633e950caeab17bc9e15753a61249bca01575186664a7aba7c5ef24914cae341932aae9b1df441f94eeae9717343d34261817209829d3c565273e4e9c4005749883e480aba3c19f03365d1605180c6ad0b5a143ff5743a8724922952c5f725495d0625284a308820e5ab9fc52d07925bd2b9ec6990bfa4a92b77c22523b65bbab9dc3d309d658eab9cc5130d995bfe33f9328ada314440b696d0a51b19f4289928c888b14449c1444387a613ac9ef92c308861114b7f85bca87b01f4021803d00ee56f4a1e57378a2646d2b9ac5e32d995cbeb9789d6ae675b1c85b5731944a1594515572fae5626f2a72c66d29c95cb62fc8556ae5719f42fe9726ae5313dc44857278a261b42b92c67d09415c8e0908513033d5c863d683e6ae3f14b42f483c90ff15c7634182eeae3751e40c1540f8a5a503ab8cc5b30cc5499633a9264ae2f04240e382f6ae2b0f143fc57138e92074ab88c5f10ff15c3e2f18abcae1b014c02a855e8e97073c3a58720ae1702240f557098e52053ab83c1ab03d55c162ef85670cd2151ab81c0d10c0a16541f457018ace19a4345541f8552507c8da56af85565aba99dc02d005e4ceab7fc231045a00c2b7ec115028d5bee3f68816adf3030c07152b3833a066c06192b28df31f8437c56f78a5a17a43fc56f58bd21fd2b79c14903355bc61568030addf052418a455d8d061572b76c1e705dd5bae2e381bd0ada534429e863b266d5ba62e0856d0c015b9ea6594d5a9aa1802ac6c5c10ada5634b5156e58f1e1be2b71c5f90cf61562b70c5fd23695b7e0e38558adbb17142e08b5aa403175c90054178cda505ab6dc68126555b6606e80b6adaf174c3fc56d58bc61812b69cbc90aca2f3ab68d28b0b6216ec368865309b15b3e1f883ff0b795b363f98604a9a31704a6856cb8b4216bc20056c9831a03749b256c780aa0e4c01856c5841a07aab61c5af09b15b060f394b2a84f1a0ca1356bf8ace2f1ab5ec051009e067ab5dc15b063d5ae60ad831cad6f171c12356b58806101c02183d0ad67079c341947f05de1584b58c2f90d155abe11681e1036d11b6a3f91b9076611b490684d6ad5b172429e56ab83ca06da9f3c3c709c24f9c9ed56a9a9a654daac1c6952b05531e2f085c12a6e15b4a6356a784424d7296bc1cd25ae15949a156a5a3725834a3f56a38ada5a529c9c3c709c24e4ab50d4ed0c055a7e2e6856d2d2a5324a0c56978ada5a7aad9c5c10ac656ccb4b569f867a5a54a219536ad3b0cb4110827f0ef64d74b4dc759106d4f0e9e19248ad33530c9699412ad2f158c9a154db85460c9ca6d569585fa19b4345446184321182af1c3a12bc54e3e27d938e871b0e941c64827878e209aa7cc67329f1597e065965ead27199ca8e553189fa54c2a51c12929455a4609a94b8ad1f086ca4f549d877e52723bbc6770eed5a1e1529686acb30ed4b2c55d78752575aae6c12d2b9956de06c95b6ad1b04bc08054638196518aa56c1fb29594e7e334939e835314c40d446f78a621bdab3dc67b2cf559de09f9676a94b0ef4a52545d81ae5172b45c21b2c29584e1079612a9971704a65454d8766153240bc5e9102d51be1d7946ea80f170ca0348018cde20023fec1270ff91f9e34a87e6ab03033c14795810eb9535e10494d6ab730364adc4555808e1552ac7c0d72b1d224633d8890aa031764a805689875e4d8a911c3ad244553e619c94f9246d5a1e1128339061d5a1696c88370d495a0e19a92bead0316242c79460acff056c953567d8d06157ab3dc51311214bbe10b92eeacf30dfc01480b6acef125409147f18f2a1fc2b3ac3af073511869748584889f113c2308662ace71a042ae56718112021c0f4802b024559be024812d0de5)))) (q (q (ReplayFast.packedGroup 6 0x19f4a9f87a891df06d415947a98a262c14b958a4f16564aa447888ef309a2bdc21085c5078a614459684e30a1a2c6c27d984f0f521f44401964b23a2148c28f91b30c020ea40698137040a4af2c28c5130cfa1b54366584f8f5e1a4c27d91591b26106412e87f4b09b61342e08b22b09b144c33e86cd0daa2cb428992a9309a20cc3f986010ada2c8ac26c6a109be4e0c58d584989b6137c0aa8b1aa5534aa459585e10bca2cbcb958a4ea5531774c248a4f0bde2cbc28986d72551612e0ae8b1ab0935cac59785ed1609524e38f87492925611e04780bab08b0edc021804f01b24bba9e5d39f0aca4f2a1f5c3eb06d61192199c3332a01610e3499385085e4e8ac20c6e30e5a053abe1d3fd065a06f4be18830b07f10bc282923ab07b5cfc41556adad5a4c849ed583b874e592ac1cc36b01fe11aabadc32b2eb61a8ac1bc0e70de960d61e387f8aee31734bb8573f8d265cfa900c69b2401548627e9520b03f1b5cc0f454b8cde152ab6ec5c32db95aae15596aaa8331734a0c539d877e4e72aa4c1af2a9160ce1e384dd07d14cde2e69419037a4cdac18c5d70c5953262e68565283253249cf582f825e1bd2c16c565179560ae53b8a8f070a29b2c14d74701b2067abd4c2a52f524ce291cc22b24724ce2c13c123004a031ac12c3bd2c99607e2889294ae5b4e8c3fd47cd8cf65cb22cdc7c70f9a4c2496c859b0629605e1938a34ae070354b81580ba4de1feabfcc5e317215fb62b69740afd701fc21157c18b8253ae2b6950329d65d02bc0c7d30a3d5d6e9699338ae83178c30057398bbe1802b74c67d2e714ce61529338a97b03fc0c354518a565144a81536184560c3a8d9c5c52da921ae2f196e88947128c1d797408d6346cc2d391c689db13b4bad41618d62603c0b09817067220f48ed94db10d54b7e31e938090d720fc3f08773301e1ac419c82a53016289cbf68a30862f071cbfc41658b8a18120b0d781301e1ac40b097eb25bd058634a82a5107e6094295866d261210b4420869b297a17dc14b886b09d60f4c9ef83172f8205940b0821f26c24802435c841054a19b419c883f0ee6609434a852b261252f43f0980f0d6221ac11297ed8cda0bf4b4a82d90d1a4e7c2b081c7095e28b4b6d8a1490d71a54152883f304a14ac3369309107a476c42097ed0b9a21aabf6c695054a14ac3369309301e1ac44fd85cb10d7603c35883390cda13a443585ed2fd952f6216980f0d6219b4c0f84eb07a60c5c11294bd1461607ec0786b10d2a52f45188225303d6096c0786b1067220f48ed94db144d608e2f08600b043034495e486b8d2a10b431e886b0ff1607e31e8a3116c62e34c0ec5ed2dad606e281852290d7167443557818d62603c3369781107e1f84b4a85610ee60ce415282fd05b2071c34684af303608ac42084e908720c5c1e183d32fd22e84bfe8b4ab0370bf45448a772d464e7c54996db151d606636d8352b02f4d3c96f58138cda1a24c09868cb02b137c27189f4b0271a1c28f5657acae068ac08c5031671135627484d4b01f0ca491b42df8096012416f580d84fe2a22c05c7e12d46289ac04c5d7083a0df431783bf08c9601e0ae8186b00b06acab457158b9e5c52bfec52b0b965f42bfcc5612fb95e0619c93c324911c5e38b87f890d70f0c18b4717898a4c22358c717067219b415286952f021ac42f09537108220fc42193230fe61ba4a80866509e64b942df97fd09fa5ebc43589f710de137430086050a3e5fe429157fd8fc26012bfcc5750ae60354c0146b18e2e0ce435895010db25fe45ac877d13f15fe6bc084fd25be20f48ed926f107e1f843b988410e2e4b942df86b10db20ce415283c7270218f4be894db2ff15f4634a85ef04561fe23bec2a505fa06f4a6d83272f861df2bc0d7fd067219b415286952f0254dc420883f26461f8433284f32fa2601629588139026532abe8d7af14315e06bfe8717067219b435886d9143a5e04be85803896a4af2be8c3392fa1600631e84c52fff1a5411285c70ff152f619c94bcaffb13b438b92e50872169cbfdc15d09ad5fe64e5866d05fa5a5434682d90ac25cc425781c72fba284aa65d4cb2a065fde1b584ad08c55fd62819296afe7035495e57f1876e11aabf7c107060d5fb6a6d8a08ae9b0dac23554f9a4de132a3a1c665257d1c5ea7c832506720a94336974d0fc21dcc3b5946105fa5a5416382c505b60b640fd87430e2e58ba3a1c1a70e8553e61929237066a0894b4394f925b217b442292df09fa2decbf5d3552fd313a4bad57e787561bcabf2c595099d48de3369236afc713f49c047438e9a1d0c0e8939f037d5f8637497d78a06147ab40c5d50db24c929e1c5ef2fad48de15283392d021a8c91b93c2afbf169c2d7862cafbb1a04bedc5fb0ab15f66040807f060d5f5e2f68a6c8ab717cc2ad57d58af21a042f997d38722155abe8d2490bda2de2404c5ef10115f3e0ac80c503395f360ab811d03350a9e29882a70e755f2e05981590311500e03f9402af9304ec09157c78bda2c1a9e1d681278548de415859723c648daa74c5fb29d15b7e34096deaf8b0c3c96986a6adcf15b4b7357c38ed60b12be0c5d728795efeb63855eaf7b13b49df528d863e16c494657b98b425ee2bddc5c30d415ee6a458409076a10a29ecc217242517662ec93d8af6f01fc14e57b5877a) (ReplayFast.packedGroup 6 0x2eaaad7c0f52b5d26ce4d989af0ca216ac2da865f317262ec93e82f1027e022c9c380c304e962ee328865f05dd62e62568bcb0a662f44328865f05de071c0ed8a950bd64ea633485652752151ac5bc5330af962d615082d8b1670eec21457d38af25f4ab19c3030b4616d42d5924f068e18b43189525877a624aa2dc5a90b6218b29f5c0d125e304bc0d15263846a05ac930523387764bc247cd45b1061152e96292630a9523b628192c491bb056c46e48e78a3a465a46ec2a9024250ac03b8015018e065a45fd4350d4d224e2e785672a124de23e8ce93081e4612369c6d33166241a369c89311fe54fc369443f887e5492369c89311fe1b4c46e87d109ba4fac47447d1912623fc36984ad117e23a427e88e70fa22392473d7d711c922fe369806f00ea139c47284230a064662449c6d300aa014c0278051095a23b447498b3120e239c21f84ab0d021a1427688bf2706237427192332e0a0cf447c977d1125239e47688e93166241c36984ad11ce4e0c46e84e311ca58ccbeb58b38da662ca476c8e509be1b4cc59890724e2172447658b380e201d425d867d086e62b23e8c3c900aa01443e987d124de472491d87fb101610b447389070cfa12aac40c4fb2f03137cbf097808da71b4c47257e18dce627aa7dd4fb09d948be17682b28da723b427b807100ea12b436988ff097648bc418882b0fc247243d48907315e13b441dc66910751ea62f687a8a45f23b49ed84df0a1e23a2369d22f120e12b447686d3315e13b403980750b0619a435697c111f217542fa98768da762bc27686d3310223e2917c8ed2fc248bac58c07100ea12eabf0c4f7095a510c36c88f8a45f17b447684f7095a199c91786ad0d7223a446e884309ba5f82917c4f7095a510c47c85d5245d62be2fc867b2e1960f611285d1307a4ff2b0cc3b12c3254d2c56c05100aa12aa4a0c941127a00c29c5d38b01795b460ae925aad8705b4b6886550cc25b0aaf6c14301de123c225845b2bd962ae16a81d2ac430154b1058a986d247f4200543d8b7616a4a1e58a7afb20d3ac52c4e323394c6e1e487fb2636626a971d1b925c65a92c51c693271e18f4b88438989e2063205fc06d0de61e9438580bf0711628610b829cb13f13849bc567f865e59fac4ec3af0731626e33a923cae331a6cb8c84d8b1330794b3e58978cee5ea2bb3c52b2ecd62560598408a4f314ac2e4927926811bb63768314b12714cc2c15865b0ca20aac48c6d52719623e2e186a2a9df19cca77588d8a56172c1e28738b117086c18342af855e08cc9455889837a331a264c4cb0992165431c86c0afcb472494d842f0a0e5f943bc523d8bd248f29eac42f0a0e19c49ea5887813a00c208cc271270e046418282ec8f07190431c833b0f06479220dc54b0fd6106a8f5c50f23d54c3e5b9930eb10b4b4c18a42cf88fa4adc1c482cf0e4a042ac41c4f909fe2deac40c6692f815b0eb6186d0b0ff4944ba0587d8a565e8440197ecb0f719ac1c285e929e161e606f91fca3cf19ac8f350b78be642da8ecc52b23b15e8634a97a0aa1f19a4a8758778c5618b40708422b0eb16ec2005873a18e14e481158718ac261be1c087ccb0db24e4a3f88c4901f5d7491883b1101d61ae55c8161160161a658f816115ad53c62b294f0b0cf4a1c54d5865a3924a1ac31c33b298d618612480d30489091e29180d501a2091ac2fc64d2d656176584816115814f3694d93ccb0b72ba40b08b30b0b3058455e51d98b9a4762c2bc5ed0bde291abfec3c32ff9510e33397992886540ab8bd2430d7d513635f86bd0b2e5132241d7170905615628893feb0a708acb8853df82ba4f7a88ad1152061505634885ed078a1fe43bf8841282a0c3a8f4c14923d161462f086beadf75bec3e456ed8c9a1914b76461b8c3616f2c27c04d0096152ac26c5f7052e18bab82c6690b86159ca8947b98b865c143dc86a0b0970eeca9d58138bda142435c54d38cce534cbcc57f78bc617945375709a3aa5e62b02c3b107314dd62d392e4a55b5fdc1f352a9a722080c102868a9657173c26e863926ea4e0258dc82d0a452c4625791a6960b0fdc23246cf877a5812276cb05165613b458884ff0d9e2c6c9c284dd239f4a6c3e891ee965f1714ba046cf8d9e2cbc21c815d239e135a597c4e70d9d2cb6280867125612caeb8486ce95ef1b5435646cf965a1b3c27184df15ee2c6c591c15d237d1b3e59686cf10562c8a550c13525791b3e36792a9165d1b3e59684ed16224ab42578aa10b1a170c59585f50dae607c3678b1b09ee1f0c3fd4aa189da2c4495686a1154213fc5824aa189da2c4425788310fc220d4374984b15424ab4c09584b89da2c4425792ad2ebe2c1459584ff3093170c28f882d0d414ab627184df15ee111458d52a9a39213b45889259160923c608a830505e11ea633386b889db1ea459688f109da2cba478c51311e113b63d48b2d160a4aa423784ed16364ab4b84caf72a7f0cd4a8052ad8a06199c35c883d24de0f2442186e910821ed426e93572fc65f5c2658413086610d4259809507165c243cf44ed8f5213b459647a9960a4ab457b87a9165e54fc591882b253647244058b1b2ef310fc2879778aa7f612426f984a96474f6c59152adaa7e2cbc3d4c5130cfa1ea436b92acaa7f2c1493997e91635475e26f93da949f175436c91d691e3)) (q (ReplayFast.packedGroup 6 0x4c64c0b8b34afdf168c29986492fde1abac83cc5b18e6150c63259058b5616d41385889837a3302b41c5330a6e0bcc12581f12d0614cc5e38537145e070cc4459038b6a197c1a5831aafdf1b645e8857d1ac55a0e0e68ce493670bcca99990313665fbc19b990519c926ce4d9865f2d060d242da831b0a662ca42b284ecb20b640c32f9683069216d418d85ab069a0bcca9982710a665fbcc7e8d2f13662f44b4185330b560d342da82f32a6609c432f834906365fbcc8181cd191a192495f8bd3065628bac81c9b332030bcc2998ae10aca2b9ac7ec33719195fbe4d985ab2d060d342da82f32a6609c42998a910aca2a2a646c4ed039a29524d9c65f2d060d242da831b0b560d34179953304e226cc6798d4d1a1e358c1298a55148622dc18582d7191a56b46395683936636ecbf782172d0605141798306afdf168c4d985ab0c5a2f42688ccf51a223592b41c9b331fa26cc2d185ab0c5a0a6432482f30cba5a0cbf78468ad0726cc2d185ab0c5618b40708299264a0bcca99865d0a6614d432483b52abe119c90983972d0563f65e88dbab1f732cc6268bfd294631bac16d8fd1af15afec7d8ca497a35afc299982d17a163fe6cc83ab1b15369e1d283a31b4d557e29a955eb1fb36642a18ceab1f732542a18cb4b1ef63dc6dd55338a6614dca9958f9847e090c65f58f799ea150c6c358f582be50aac79c3e5105d63c646c89a5039a22eac77c53919a163b66dd8d770a72336ac75d577196962e6c5c8bcab1cf2bb41948aa6ad070bcc299805111b2269445d956f039a25ac6778c5b08ea33a2ac3c533077a561a688c2531a2126ce29982f30436160c043830685e726cc17986492d0563863ac82488ad30efc2b458df843654922b4c219312514ee64b823b193d0bce29d82f3043626cc2da952531be493c2b493191a71637e2d585a3068e0d2431845698a7655f42da924f0ad10bce29d82f313666384c7398df1a9963a63739340b1c314ec4d998e131cf16ac2d18347069218b2c70c53b05e616d432f8d4d2afa3364c70816f0642636c98cc32d26316386179853b2afa33646a685b51802090c51a924f2631637eabe9440b1bb22dc45d815eb1b32f8464b823d1925635e10781ea98fb31e463e823d17bd63561df9892b17f020c04098928ad3637c59a453b85e614ecc5f865f0ef620cc41893230fc250648f38568b17f26ccc7698d905e6194432f8533136a26e4c6d8cd9198232fc6498993026a035417792bd041e0e7c2c156339a16334c11e8bfa932707fc1018cbe8a7728d44c982f3145217242998a2f064a19743249341106620c433493230fc21a2429d84ad317d55ee0bf8462932726cc328865f31d60d3a4c7cd2919b20af46a648f184060354148456b8a6614d424983988a532644c6b42f3ac6615844d985ab0b4663bc31798e70ac2168c4d985ab31de18bcc6e98e10a662f1cb19865f05e610745c28b5d26f620cc3da857f0ad10bce17998ef31c258cc32f8529095e15a69228ba28a5334242b4852925e515a62998bc70ad615a44c9898f136617fc328865f024a32bc06a9391049663a2294cd210a662f1c2b585691326263c0648aa1195d0bcec7798e12c66637404488f1136615842d185ab011218bc4c882f30a6a14a41bf83f331aa55ea294c65d0c92118c2788b5d26f620cc2e78533178e1a3c328865f0a5228a417781db151617ac11087f9078e13a45da58efac6663bac70d63331c263be4d998ed8ca2197cc75c299052e63a693e82eeb1c358ccc6e8561136616ac2d1862f31c2639e1dd88f18ca2197c92288f10975638e2b289a0b1c326cc2b085a30b5618bc179853531c2010c1da837f07e61594abd853325866342c70d8e131b3194432f98d8b1c3192432e846308d214ccc71817f31c958cec6e963331c215842d189b30b5618b4299853706060d240e098e331cb0cb499858e38aca28bac70d63331ba14cc5e386690ac2168c4d985ab0c5a18bc17c865d0b6a14dc3248303060a0d240e0924f165228a419482a30ef6331467d8831047a1dac3f08bed058e1a34b2c80ff095a11a2b19c2f931ba26cc299827b069a0d1cb1998e114520cb46a858e18aca13b4517832d267963765e685330aca2f4aabbd5771925633626e8bc0936726ccb5f98dd0a6e62dc69498cd0386336415e83351a996336c6e98b7319a194432f82ef2442636c66c58dfb1b628d41938cc4b1bb26ccb5f85330afa63741a48dbab1bb14cc2be89b32d7e55f466c98cd0b6a168c324924f1a9a5104c6d86af0d6a0d340b98d631a1e323411d830b13e1636e5e681bd1469636691082eeb1af136cc6ac4df25862ed2c67c4f92581633634f98cf3199634e26f84e316a962562d985a33129634626f8bbab19f5afc4d952c38a6e14d496158cd8db65e5ac5fc36b317d632e15183290589632666d8d11047a300a695ccdb1a560b0462855398a66020c0408580a58754e496158c789f22ed2c62c171020a05ec9b456bf8ada14ccb5f533d854608940de935d267a0b12c61ccd30a7235bac60c3b708cd62fe231817f08d162f6004968cb1771594bcb49b38a6615f45e5853317a226ccabe856519b262e60de8a32936762e44d983b1076e2f2c2998bd10ca2197c92282ef17562e3c91083851996361429c8d66b1732f2c2998bd10cbe15946d39245095e) (q (ReplayFast.packedGroup 6 0x13740574d1b911a35c42478c63191a1fa4621803f020a4974c4a84b72a9a35a267fcc63191a332632e864908c532363f48c4302e6320c67f8ca2911b35c43f48c43007e16cc32e85b50a6614dc324888d00a204ec07781910246065492e8c8324c63554054817d02f634cc18584ed08c6070cab18cc91ace323417282bd1a353236328865f0a66339c17785431919223663185491ada320a2a4c7e9188600fc328865f01e24cd40ac925d182e3554029934b245a339c2a482d7111950060279400aaff04a4075957eb02f1c6cc0b4d6d994633fc6b787e9188614746b497ef1ad933fe09487e9188605fc0be8d3317e2034467f921d2b3d60f6314949aab03095cac057ef828657bab41c0ef24b956560ca84a6a72b188c2be4d71a72a35bc6b8851919454e563f48c4308aa35c46b6851b19454cd60279918a66314cc29a989c99ff090c11f8cc92b3633fa6bbc5370a6a00f4c434d178416099c93e4ca18122034c05647e98fd2346c29b82c1038633224d9c81d0d111fa62998d691a2e33fc651812f0fd21ccc4d98d7523f235da4d9cd1719fe081465180d5025e26cc01b8ca10de5345eabe8cc90586345a4d9c04b136654cc673523d8b66168c0c0840128f1345e1a38d32994314cc29a839f1942637c6ba83a5072e359a650c533194133f6065984699435784aca4c8dad1e35d2608c04b03f61bba4d9c04b0092339c1728c62931f1c1cc2348d3843218942c045eb83f20b540e745498a6614dc125825f03e2339a2a3c1350a530354b2b828885f7033406a8c1085e700fcc62415f8a6614dc1798ca10a8e070c0af824b0a520d0c3c2872f0bd6152464681ed25ea01ec67e8b2913e2234c17d81bd197e324c3f4c0d5034515260af824b0a920c949ca45eb8a52057c2a38ca1136616ac2da865f038e0b5c168827911a6317c0c7928a8a53057c2a48547194226cc17985ab0b6a0c2498c8529038e0b441388d170696263cc8987e88a53152418489b31942151c98c82f3191a4bd42d5815f0b6a09d4299853703da022429a8397245a01ec062803103e6070c2948cc10bd632fc6658c9305a60bec02683a501aa316495e80ef006e30d2294c54931b6057c91685350a6e14cc1798309263232340f6807b0b5616d497a8275018a00c42a386510cba197c3248157266203f40ca811d2e324cd4c6886770a524d040de88331416285c3f6923ca66b057c91685350a6e14cc179854906124c6464681ed00f616ac2da92f504ea031401881570cbe1924328865d31b6151c99880fd032a5c6408e86a510661fb499a81bd145e282c50b867724794cd62998bc714522e14c1e8bb4a663057c91685350a6e14cc17981ed00f616ac2da92f504ea03140828030991b057c17985ab0b6a09c4671834b131e644c679415f8a6e070c2a38ca105e614cc0f8815f197a323419b990e82bf14dc0e18547194226cc1688cc1321e14cc17998f10a8e32842da865f31fa073494589a102bd323664685330a6e0bcc0f881c30a8e328465e832f266206f44f84c8d8a6614dc17981f10a92151c2da865f06364c646468ce2a6632ca419b8a8aa45b16ac2da8d65809e014c13c4d2f847a53da688c60317a34944c4745498c92168c2a4922c931f16ac2da85332fde09c414b857c91a727c459489b30a6e070cc4447e99a520b4467945eb9982336416897ef1979152629b81c3136614cc36c857d17a20cd44c7454785e6151c4f0959b0bd60d2cc818549064e2a9a2f5c2f315c217ac4f085cd3202151c13d85a30c921abc192833131762a9ca0c8225266917ae17985eb1486151c3f489e104425a0c192827b0a662b9c570935d0eaa1e3cbb847e985e62bb42a3834b32062a9c4f0959b065615222f5c2f30a8e0a5c4f0959b1a5e0d2cc8198e70a930bcc9988ae08a8f17ac179853315ce234c46b8ae1136614dc6888aed0a8e15943348d291a1e1fa40e381f123ee092cc728325268232d44198831026a03543f687e1255215241d186888a8f0bcc6888aed0a662b9c57085630fd219a42a347e98bd6343c65082f30b5616d41388cf304a6290a2a3c2f30a662b9c2ef8ae10ac6071c8fb854731ca1fa419298e89a2317ac68882f30b5616d429986d913c22bac5e88d0f04fe290c13891f7317633622f5cd1105e614cc2f58aed0db215f22f5cd6505e62b842d58ca10b6a5fbc1388a430a662b9c2f585611a220c949a088330fda62dc31186690a8e094c6814d1185e614cc29b98f503e2344452158f585e616ac2da85a304e25fbc3168d2e9acb55acc724ca19aca14cc650857d0c46356ac72c2f331ca2b82650c2f30a6632845738ae10aca358ac72d8e513c162ee1798ae1037a2782b41c2f30c92168c3578aed1aa20cb44f04d2f85e614cc57398bb15c132866978ca10696359297ac5330a6e082c0f64cfd99fa014c2d585b525ea33f632f98f499435a0c4d982f30a6614dc29a99051a3233f4c8b81ed23ee264c0448cc7072e00e46ab8ca1009a0e9409a97f2b23300fc29b8535014603c401859178b5616d413897ef1ac5645604894f6b227168c2b0932517a15a0ec889683321e331ac88c5370385643e54581bd139d5fbe2998537041e07b2697d7ef1a5d6436066990bb1ba02eac84c0cd2b6a637638398178e5e068abf7d6832fde4e562da865f26324e54c6e8320a633) (ReplayFast.packedGroup 6 0x359e2a48011308a14dca2f8c83199e0b0468e4d558a6e517c2a48c831aaa333c1618d389aab152400884591906311a008cda30a92359c00885491b46557c29b8d55040a0804667945f1a05562629b8cdd28be4cba6bad57d197d35562a48da32abe3662008c5491b46557c6c58d750a92368caaf87011b3e004406a834d1a0500463808d750a92368caaf98ff1aaa56b409b9589006e1bbc03687110f4a56acaa18c85002205dc5fa40119af25a34a51801118ce0e2ca54982cab1315246d1955f2b1158aeb1586eeab5b54cc6b49572ab571c0409b85492abe35e4026847108ea36546338191190a550cac4c45d188d35562a48d551b4535d62a48da32abe34746d1854908ba35d4aaf8c4717ea060415f8d38aa8703a437a5263809a31126aac535075a35526bac7010a92368caaf8d992a86311cac480d1006a498cc7f8d1d040e35d4ad58d79009a1bbc388962f0322319aad5c7010a9214cc8dd849d2946319a6bac7010a92368caaf80d10a6632146ba80e9009a1bd2aa1c54908ba368aa9cc41f2a714ef610281fd04063364abe8d28a4db086c93653698b5616d42998537041a07ac90180e1277947e610382011a3a55f46674da780a25a0a6d1c7010a92368c641956c9b47368c29a854907720dfc38085b30b46101c6b68da71a1214746854da79b4e1c046d185490772168c29a837f0b66101c6b6966f0cba55ac3248467020a0f7408380430a6e4da48fc80510062023405787030eca55acc5b95430c4608f466d5543acc662da8fcc5490086368c1dc853506fe19743248467020e55ac2d185b3080e4da46d387011ada59bc1ee85332ade31ac8dd91f919a208f4b3280b0a6d335b429981f3132607f40fb858119825d2465e51f9a3f208f428e8cd2a3f355cc41783a3306d369eb2887009b471c042a480430ca2197432f86492a860ed46418467020e04146d180512cc256b46d380c901aa03440458bd917ce345c10b82ee9b4f152402195431906197432483b508ce041c0828da32b5a0b3429a853700a200c4046837f07ba1c042998da700ce04dc9318bf92afa0b9491180af19a233bca2386ff034e5c4a6d3c5490086550c641865d0c92119c08381051b4656b4b3087012b5614d429b854900860144018808d076a0dfc1ee8c830e0214cc9b480db2446022c6d381f3032a5b9c91091f92c8a01346be98378a3a35fab73c6510cbe0bbcabe91f92a6659163779301015e2fe428d8bfcab5b0144ad6812326d20654b2256618a92550c32e864908ce04140218da300a2320c05c95ad26d1368eaa185372cc2070c38085330a920ed4ab791bb1b4e31acab98c832ca2152464191f90e02033429a83b506fe0f7404796270dfe1bec37987071b46092c05d5661aa8619743248467020a041cb3055aba66a56aab30c7010a92320c1da85332ade46ec6d396512b561c0406880350a6615241da956f237655cc29a837f07ba320c0218537009e036c018808b011a07ccb30566f81aa03445f3566198d61bbc98080af2ca32fe428e8bfa9b4f369c6be83ab1b0931ae09b812918d556ae610851d1845550eab68700aa6701340258ce89a6734cc6bf54678a6e0702931c1371a4304d469051f9807200d45f14da383e649f49974d6f83e20872659c2d32b2d31de31184288e0332e46b785490cba1924605870118ee32a4aaf926308cd234e29988d298ef32a429a870108b232bc1dc837f07ba14cc6418623244647e46b68be10b02329464d8c971b4607cc02683a3027254ca380cca90e0218a450dc3b501b610a2380c3b51906557cc888c930cba1924c6c8a1b0e02119a50dcc8317c2325c069991131b232d42999223194a0e940268535076a0dfc1ee955f1962036c6498201008616cc32e8459266a32bca338c7709ae326c0a0882f240604b4b5f8c57143612fc0ca8cb2aa67034c41754678d0e32ba380c459186614d41bf83dd17c2010ca3387150e0202c40698c970582611464d54679866013cb178c572b5e06129a5c21b2425498e22c98df2ad6550a6d1c5372ad263626b7c5491b4635ba916c5c12dcd369619c815e9b4714cc9118ca5081e32a46598535076a0dfc1ee8c8317c2589c37f87132abe368c61981852c5e064462b4da399062f840658035076a010c29b8459195e0e8c6d18c572cde07cc0e08c933126080465a4da3820a02e4028925d02b24da26bbc1572b5535d69118d789adf35bc2a44d71824e60da386c74d0e1935b62998d6c9adf14d465483b519060dfc5f083dd28c535b631391e09ad30b94a994d678a6a0ee46aac4f106fd34ce6d1847518d933fe19586a699cf197429a864931820dfa664c5ff0b01328e2999222990714d41da965098c70cec0af4c439b4a310c238847318c9310e6be847918d5305e02880f51aed2236a3380ac8ad70ec42b547e9acc21cc22a4c7e9188600fc6b8888d0a922fc460b80ef18c605cc0be819526d1318e2a48cc8982f152467f4bf18ca21974425c05100aa129a2a4c88d08de35c42999563091e359cab98c6317e2013c0298c1719ce328c09480cd1a6635d41d2854303f6212c37285490e36320c075810c9a672fc468dc07300ea624a5f8cbf119453236c0a89fa97e31fa4621803f020a4974046888d1ae2123c6318c8d1ade11bc0948159190603aca32810d0e3a4c0468d8bf101a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e345f9854306b6015c032803b011a004c37187a50e5a0654aeb838b02a214145fe415385f600441b5853728be054cad4923d199e013c04d8d3906460c6c0df43238a6e517c66795410e0106fe0a982fb002214dca2f8ccf037e14e46cc82192b52013c01e809b24ba032432e865f01fa040c0be808b077e55b218dcd39007a1c8a0dfc53705f6517c0a98ccf2b52345c675804f007a026c92e80e500220dac91e8d390b6a197c6ad831b037e1cf41918c670e47369c380c2c3188d0c8e03082d7294d06fe0d38063019219240df832d064e02dc2ec8b2682a703340a9832305f60e1c380834d18511c066108c250d0e304a191c0cd02a61e3460c801105f60e1c612853728be303429c803d019214cc1dd870118120c8c607854313124bbcaad8c1305aa2b6a380c3bb002203340a9878d18320d6c17d8387184a14dca2f8c0d0a7200f403280c900a204fc977808b1826082c607854309ae1e641ba44d7834e018c3a682fd03a50c8e02992f525de556a0a9c153009e00f404d815724b9054e027803d0136497417d8d17070e14dca2f80570192197c2998153018e092c19187230f1a135c3a58cbd18f2332c663854309da336c185834b1989135e07280110b66197432f853318aa03f462c8c5b18ca641c0be81a706b652b427684d70e021d1a3c6c5330a6a590a3a5c0110e4614e404d80c9018e0bec027803d24ba345c328865d0cbe14cc3248da7032a0474b8c93ff2662057c3a58c4d186e311497b8543175d1d2e0088539009e00f404d925d01ca018403280c9016e0f74a48837700211c8e17d809b02a600f41c38c731b4e313c29b945f19b20b0caac83471a991c06008803b0a66069c29c86df029a2eba1c3c3bd1ad9054e04d80c902a6031a19fc35b070d054e29b82fb28be026c027803d24ba039432e865f021203f40be87011a2e018c125833f0e46054c3a68c7b18f21d2cb12433f81ca0bec68b804f00c20324aba810b08de4cc419f82d705aa355c68c95cd042e05049198d5e867f03946728ce905a6573466f8cef042e588a0a9c2fb0496026c0bd804f007a49740728d170a6e517c032806300221c8c38e874d0e521e5419f874b19ca338c1858153029e1374902474b8a6e517c01e806301920b5c16a8cc71a32069c10b9587028207440458d63075e150c6ab433f8f1a1d343a5833f198e5894672474b99c65894662470185f6345c03080630192334c67881a7018e092c6b082d70a931d2c08542fb81aa032432e865f05f659bc681804f013600f492e854902121c04685817702fa03f2380d66f05f6013c26d803d01364974008836b0cba1924082846a8a9331740ca8d0d0a3614646848d0b07765972008c5490e02234c008966f1906263a008c701115604bc00881a29823081410382011aea33da5fdc533272900463988549002222ac38087112bbe114422c8ce707ba3044b178bfb1906321460b8c6697f7152400884510e022fec5ef8bdd0a3206445fe4c11a6021c44c5e80ae931f234c38080d51a0522ae2a48533244615240088459188a311c2a4801108b222ac6278549002211642288ce72a720edc63b8c5091571524008845919062f6c380845111a630e406a8ce707ba0edc0218c11187605149b488ab186e036c603962704aa263c37d4c1191a615240088459187208146418bdb006a1c0422880d51896339c1ee813529061bfc28c96272c0e31346038193186122ae1d288d30a92004422c8c39040a320c5ed870108a2013406a8ce707ba010c0a288ab180e013c9198213186a08f44178185025256bc61748ab8a92004422c83b7028a010c9018c370a862f6c22888d31872339c1ee85ab0b6a14cc05c962704aa09cc37f88ab0e92022ca568213034e30d2469c8d30a920044228845919ce0f743808d671aaa2fec0688ca31afe3044b228c8a9947328c2a44c118e021524008845111a635545fd80d1076e168c22c8ce70b66101c6b68daf1ace04bc01b83dd074a360461196270dfe4c043899483182258bc1038cf118da35a46914d818a92004422883b70b46116467385b311a6101c6b68d551b5e2fec6b387010086013c68b95af19e2551c6364d558a9200441db85a308a2116467385b311a6101c6b68701008614cc28c955f009e488c68b959b265e35540c995af1b6636041d298fa9aab152400883b70b46114422c8ce70b66234c2038d6d2abe345cacd932f0a66488ca998d6701c23554380812f0a9200441db85a308a2116467385b311a6101c6b68dbb1806323c6c380d11b45557ead5955f2be559460689645abbe50b6a169606abe71524008845108b2234c0c255ab8e0214642d185490022114422c8ce70b66234c20380e1076e35546db555f9ace152400883b70b46114422c8ce70b66234c2038d6d01c21c0402195630322557c5ec8c25183230241d294a3040e07ec60995f3181d557e6b3854900220edc2d1845108b2339c2d988d3080e35b407083dd0e020334aaf96270dfe1c4c214962f0c5231d2aafd57318022fcc5ee83a52b2e35c416681fb25ea2f926b3c5a30a920044228845919ce16cc469840701c20edc6288d558c5210a2469c549002211646418c470e0215246418d672b5204bc6aa81750a6e517c0088451076e363c6678c1d190a14640238d951b3e558c4698d791b3208046d1c3a52a85) (ReplayFast.packedGroup 6 0x304c6108079007e010c03e86452e5612ec23284db01db4ffc27b972b01da25bc499895112ce5462076c68f0a564f6c418882b106a1ef43f0929b0dd22564494892f095e19ac21791e728aa1fec23f85210d1a4c242b7856506be04a407682ce92b34f6c41987f30b925fb4b16895912ed30de01f8043186e13a42324c3780f201f4bab84ba9867139c2354c3189e611aa612c4bb09e61192610c079007e010c03e89432e5612ec4b08465095e19ac26d8c21135230944be983f0f8e1ef4a2a8385185f266c614c67b2c59309601f804308726154322846898435f044c64959aa32256260cc42f271d305e25d8464982701e401f804300fa199436a91f3181f194c33e84bb08d130362e7939298133e8c1618fca97e719842354bef8c8a194c2354be58cc211a25efc2010752528a5eecfa9200214e47fa4bd9a8fe23524ccc1351dad263e214840292cf17242e8886c91ef0bf446148c585fa233a446c08f01962234c23486fa6da4aba3a8c52b0fea1d449ae43918722022c46288ab0722022c00d88f724620e5c43796d091ef23141c8808b11a7140c2808928918b0e4404584f72dc2251c46284ff12cd23161c8808b09ee5b844a384fb2fd22602455c4fd0a0624ba437d47f0b765b0414b85868eb74bcc28589328e9750641939332872313dcb7083911296015427b96e10722014ca4084ff12d5186602980510cc2194c17b43f580a6013c2dd85af04f10e4627b83912a5a140c496850702ba24c21c8c05500a6014427b86850eb50a2e02580471eb23c9c725839105161d2c6e986190bae488420d8f1d1ed62144797823d10de14e47af83f51ea9214606c97628c333d7c0258f27072221449108f1d0e96374c7ac83af0c421864b278f2f1ed63d5411e853910dd21460238e4b1eb23d7c06d92168837083c1d995c885170a2c3a58dd285170a2c0238e4b00963c9c133841b1e5d1d2e0238e4b10a20e42145c04b1e4e0a2c0f396e1009a22142a588748517012c793874b23ee3c740238e4b04ce3cbc1c8828b047a374c428d45d1ebd0a2e145874b00963c9c1c885a11eb221d443c8851110a1b4433e91ff0ace3daa428c04b009a152a145c04b1e4e1d2c8fb8f1d008e392c1338f2f04960e44001805700b617fc2eb94791ba608f4145474b80963c9c0238e4b04ce3cbc1c88f590aa23dac3a585d7244251e478e8dd3047a21bc29c8f5510930eb4b27474b9eb2012c79380471c96099c797824b072216a42d0800300b631c46378f5f01b60ebc21282f51ba648846978f1c8723011c725839101b63d7a20dd221047a3c721c8c0471c96012c7938f5918e20e440638029004e029405392112e160e5a1c8c0471c96012c7938f5918e231bc135826704da59a47a785bd0786571c1b2874b072218bc1d79689072a078ca3f889108362144be696c688373d6445588c510920ce4b63841b11c522ae023804d082a21363da88410f510e467ac836507860114426893f11560e448db96a503c62244466803113620ce447b841b82d20ac4a154391808e012c02683912e5626644d885e9083522ae42683652b8e4d8c1ca81e328fe2244b6388cd13620ce40cd816911ed1d2e7ac85ff23fa3d7a39ec0db075e56fc1cb472d84ce56dc2a9936e8e4b112c22d86628e470ab407e4321adca506217dd177081e45ba0dfd5991a05003e0098ca90026003c0df82fb02de0c840cb4323865213b2190c53728be00441b5838731d6197c0b785b502f60c8464f85a30c9205f435a85331a2e1e34b5f84ed06522f1217dc00f037e004c64b80cf1816041403041bf801e00441b5865d0c9206fc0bb846a837f003c009865d0cbe14dc07e80611866302c0678c9728be324c0a981810586327a0a9c01106d61974324846a821f00441b5865d0c9211a2030c03d0a6e14d4a00400f8026054c0698c9706360bec0df9331002600441b58533070e0c8c00782cd25ea315c6578cb52d7e329423a8b9d2afa55da007c1530196004c0078d171815003e18d838705f606fc998801300c2019403180110e4632bc64a96bf194a0d6c23a838b021e1e8c00795c48e47004c62b432386360e1c17d8013193632bc3438cb4837f194432e81bf094d0bee17d831b802632a217dc3bb02a6034c00980c9192e10a43148cb8837f0ebcab7415397c2004e03280c90022034406682fb02a6564c5ec83871a2e30045f2878d17e60d6c2a1801317ba0c8c5ef80eb037e0c6c1c587252ae90c6e3c68bf300220dac2d9847517f20eec22a95bc837f054c068801317ba0194ac980cd17b20bec68b8be5070e30043c68bf30a8606fc008835b009e03245ed831b08ea2fe41dd92ef2b362fa4380c2c117c50c8e008878d17e60d6c99a819317b62ff423c831bac2e1ff2009c0d102a60becac98387180203345ec8d1717ca1e345f98543037e013cad78012837f00442998041130e14e45f14013802600fc6d3815301a20bec0668bd91a2e2f94ac9838718021e345f985430022566c5f185390ca216ac2da865f0a662fbc94584ed032a03143688c631509004e068815317be0bec0668bd91a2e2f94ac9838718021e345f98543009e004432885ab0b6a197c299959b17c614e4009898724ba2fbc94584ed032a046c3688da515b5004e0a980d105f603345ec8d1717ca2f8c0d380112b260e1c6008bdb01d2)) (q (ReplayFast.packedGroup 6 0x63842cf42c5865a173c3ee87e50f1e1fd43ac883104920f8c9fe4167858a005c1b784ef02ce2284939889682cf00fc01e84e902ce0cbc0c544ef86de0b143ad822f09de4a1c46e885a8eb70dbc16285cf111e0cb43bd882b2392199c94388c90bde1adc03c807700f601f4a8e88dd0eb5223e19682210bde0b14348934124f220cc991888f07c24712447d34110661d5c16282210b9e06f4124436f858a173c1b788e110be223c47548e186524b32447c52b0bde173c34882210ef620cc99187570ff20cb40de91c5108f0f84124436f858a173c00b8033108e214c452888f0cce0cb43bd81bd044a0a8c419883126461d5c3b587e1238a0914c3098cb05960dbc09892a891a7199c34648658ce21404a8e42c5858a238443188650722259c46948e1858a21da469d27510d10b1646980170ef60a8417e832d106220ac3b591c9058a4a1c0de88a491a71dec41591c902be0cb42e88017112e17bc41c969311c225344694c138ce2140435c4bd98676504a4d0c2a112b1266e958897da4865eea4bbc40f28c5254609082ec926f1d5c9ae492fb04621da48bd2bb11f5243e0248d708eb71d6c4a844ef90ce49644324391807a010c1e984eb2b7503b601e80410086409c703823d2149024e36c833524ed017e4c6856d1351005e00b805f09de024c431856101da26840af89088127005c02f84ef01da199c03c8077007e010c03d807d121e0e44a3f89170aca4b1441f80930fc2247c34491e70cca12b49a8890a921f005c02f84ef01da23040b088db10e6247c49784df2596243a497c2a105fa5f0c431405f90e6017a47bc2fd05420b1202fc4ef00be005c03b807d084615942b08079008201ec47b887b133606f4a3f8307118a40a247bc5650ac203b49bd8833106220ac991876b2392057c4328937065a4714a3f88c311ee0a84aa246e182be08be921937a80bf017c076866709de08bc0af892f10ca304c4a184e306db06f4b56422f845e2684434422f8126304c4d0887a812700fc021883f107a1f84373868927b612b426d846480bf0f1c27785cb0a5603b4348824b006613f426e822f12ee12b425784b3096a25f42f687a9108220f442187ad0f6a1fe493786e923a2591c209841901265f8c265981b01a20db402695b5086a1c2c38486e10de64c04111805e92fb00fc0218943125219949a8497781da13f411784dd12e621cc4a14973afae477c3d4494d91ba230a117c0ed24e6219427780ed09fa4f9c0a497e1103a199c26e93dd0c82492c9629273126e08bc4708161118651fcc2f8561129908be9bd88310ed620cc99184ef01da08bca15831f28761934192894d11ee55148e2496f8c724ac24a6c667007e010c9bd883110561f8494d868923ce12b4234842d087210dcbf1894c915713f4bcc44ef802e244c277898d10e7199461244efa6f620ac8e480ed1266057e28187a8802f03b435b8077007a010c03e84ef002e1b6c14b85f70bae2f642b0862f02be2634619896f09ca0f4cade415f8ac2175c076856502be259c455893710e6140c2f692752d2625cc192832b07a64a9427648ab8ac215940af89670bee14cc60b80ed115625dc49788690bda0cb4b49497781da22ac076866709be18d493a93d10a3e190443286872f85057e14b85f701da250c4cd85030bda1ea4299947f1082305c46787b512fa05841e488fb083208bc9fa401789de057c2b08017131a15b461b89a8802f057c2b08017186e25da625c503189525de03b803d008601f4214897709ca100a625c5ed2a39005e0768561002e005400c801b186615b42e49275128230de2eb9324986703b4499896724e930c62b3898692ef25dc2b6896e82bf03b40af85f717b313bc0218bd912ce199c01f8c330d1212b42328c3109b613944b79271126530ce40e881b0dce472435084db09be30dca1e8649240222ac3d4892e9863259c01f804308ca136c27286a12d5a22ac41591c90f5206f44324bd9931a21ec4a185030f52268642093232831057e03e8077007a010c278898e81db00fc020807b00fa03b40af89af1896268449089910b0e2f6427789b70db63c1c83282c3058223e49a044ef80f200fc021807d0cca13bc61949a181da30c44c8807b00fa057c2c389af189600fc0208c4d28fe268444181bd29923b1415f83dd00ee010403e8335085640d2626c079007e00f4020804300f6235418382fd21fa40b476c8e0d22260b0c1f290ef0d56443a5ecc0ed0cd219b45ec89a0989701e403b807b00fa15b49794c3181da057c4db89af18625eec41987f30b8a2644bf6894698630f744d78077007a010c03d807d1322161c212856d22f230861f28e2c82bf03b42fb8c310cca26dc610815f1242303c270898082bf057c60b8c4589be2602618c0ed186224842788c3780f200fc021807d18671194a66846a986303b461989b7184b01e401f804300fa30c421b8c24986300fc0218c30986703b4607898109c23086076899111064ff4419932328321584c71947f11aa0a8417e97c2982f1394a1e9200982710e401f80430cca30ca607c079007e010c03e84e92fd2305a4acc52b261115be11f901e859f01e401f804300fa191460740ed9826308461b82cf086e00fc021807900fa12ec23284db0ca603b2290c4af0cd61a32167c2cf00f200fc021807d08d25cac25d42cf986e) (q (ReplayFast.packedGroup 6 0x22b42f188731162173c03b807d07ba109400a80c7007e00f400c801b0082010c03d81eb072e229c0b383e3059e103c7158ef720a6424c1f284ee859f005c03c824d115a178c43988b10b9e01dc03e83dd084a0054063803f0082397472182cf1cca13be16186a70a8654221f1c873002e22c42e7803f007a01047128eef20960f9416186a710661fcc30083e18a722292126c24d00ee01e400b807b053a01f41ee8425002a031c01e84ef04fe0f8411e83e31b8113be2e9822100ee01e400b807b053a17c41e2807d07ba1094439803f00823414766901b1a020b0c3fb96d7100a20cc30286a31351093603c887310ee093443d43e3807a37fc12b8e1c87c301e443989a90d1e17c403b807d07ba109400a8017018e00f40208043199a411c72e8df107ca4de4419971504ba40fa1efc5c504ae09748d9977f100509362e2807700fa01e41ee8425007e0104021868f049a1a8c350839107ca411c1618ee8872300fc01e80411b960b0c6f842cf807a010c74183e51b8109362e285f1078a01dc03e807907ba10940198015002e031c00c807b106620ac3da87f30c0a18042b082cf082e306c1c0977f0f9a09340f58e64859f171412b82511ab25dfa019c07910e600cc00b807700fa22dc4db89af0bca170c21482cf12424dec41987f307221812167c873006626dc2e18017116e179401e80430806136cbdd88330fe60b3c30243918066005c45b82cf84fe220a162c6552d71096619b969880f309641978033058a01e4baf899080f30b1412c8325119200cc00b807900ee01ec03e82fd0cda229447583372f52261c61492f2858b0b14167839104b20c94019890311060f7c607898087bf08ac4398033136e17244398033136e251c3bd98a310650e460198017116e5d7c44442cf84b20c9400b801900f60b3415081e9059e0bf41c8933710a50e460198017116e15842b296e3114d0b3e03d8079059a0c1c12c8325059a21cc01982cf136e240c2e493472d310b3e33682fd10e60b3c47d83372f5230ba167c6d705fa010491485c9002e0b349a2969910bd096612c82c5859e58b212cc03311060f7c95d80331106240c1518033002e22dc1108873136e0cb42e8868f007a01040218991037a40cc6f6839112420b141f286a72f8a20cc12c8936872321cc01989b7008213c41c88c4520710f7e4398033136e0cb403c8077008201ec03e88d5060e0bf481281bd25e50bee85d8e050486408a127c5c130f908be0768c3082db19acc21416785f63a0a076c56d0aca265a02fc5cd0ea100ce02f8033049e005c03c8077007a010403d816d059a0c1c14e8167066203b44c5886d04fe0bf48519017048637ea076c033049e03b4b4b807b00f20b34183803d008221dc0de82fd204a08fc6f540ed80ee00cc00b807b053a093c943883f0fc201e41668307067a199ca63887705fa03b20b6c16d00be08bc198807b006601f42c38667049e17bc00b8077053a0f7c1f0975111910f8602085c10ada4084b5082bd21710f7e01983de82db08bc019816d07bf232cba8805e82db017c1178033049e09fc436885b0b8215b4a17814911ba05b443388692fca200c497422f80f600cc03e85870cce093c01f804107be08bc13f886d10be15b419d836f2d520af415f8ec487bf199c019824f11ea0dbc1938876845f00cc127801700ee01ec14e822f10da618c42f422f80f600cc03e8587049e08bc475833b2f5d08be020856d037a40820b3c033049e0cf40b088f510be5e24475405f82ce00cc4d4824f00be09fc43d405f82ce00cc4d4824f00be200c8e492872a6e233c19d891680bf08bc0b380331352093c2f7805f0c0508be0b380331352171c43d4033849e059c019822f07be199c1b7832f11f50f7e019816707be0f840de898c87c3059c019824f045e199c1b7891700f2010403d8307118a4092117c03307be0c940b3822e806700cc1ef803d0db20f841f1823d066a386a1f1c3df00661b641f08041066a40f21f0c03d00824dc2019c033064a1d0c0b38033064a0f7c117c327045e23ea019c167149e26340b38a4f109e093c1ef82210bde1a4401f803d006601042e681bd26ba1d443aa878f238a50641d483e107c6408c7638df7068e40bc7d78131040e60821f1c167109e00f4019804106920d2c80b8fa11bd215c4180c30130410f861e1803d0082010c81e90191bda18a430f83e1080a247a076c04101da405c29c868a87bf059c527887a86df0a8ca30424f802e093c456816711621d0c00b8167066a22c2127c017114a093c0de8852849f199c2ff8167002e22c403b803f008201f412783252a020dbc2158ec086df005c45282bf29a1093e00b81671162005c01e804100860cd4a808ded206622541f284f3207108be01f803d02b6060a0b3c167002e08bc127882b23920dbc44a9287165a230448595370676237446d436f89e20dba127c36f09b65eec0b3422f845e20cc9bd422f80ee01f40b385ff07ba10ac01e869f0d6e1b6c717804322f60f8402090571b3a178411785c30d22005c3f987f90c02181429c88a5049e54da1b7c1670bfe1a7c35b807700fa0dbc1ee842b0db662921b7c36f007e010c23284ad02ce199c48997c112110dbe0b385ff00ee00f4021807d131d0b1619685cf0a5606f416291c506de4ff44198757108e1fe21b7c3df07ca) (ReplayFast.packedGroup 6 0x140426d8ccd1086338e37491ee99b304a40d14ccda4b2136c5bd86670a0212bc665d3cd264d331e3338b9916965f8c3e5884330262dc2562c4e909e64d6c21b8661085a13c46638ac509b6199c257850117b34f4428f4ac58cce2d0c9bd883110561f848f196b9161a05845ec82a3158a29c4a0796b31729331e333842d0c6932f6bf88466994b08f4acf428981a255fa005c25301a207dca7b828900161d843a481ce90d321a4aed4ca18cce13f435c49738a0625ca447c329111d32562ca85912f0d1afe27e8b410d7a1afc3e594228a9307dca49870b017600240058548970f0ceca1b40c18182065a5a0c4fd108650a2461c3af2c992306245851489c30f1cc4f84e12a351d4627b8751112213dc3a884fb09f25d7caf88c950daa2db45c38b890b864aec09084df0d4213b441582a3065208ac460475189f613f43a88b8a9183478cb79831484130824b834751994213ec27e84f716e64aec585822b0242252c341824b28060a8cb798751171e17cc4618ca3131a022c0cf80db170a23045c884df0652621490348c18baa1b64318475182424aec58596f304561d445a088c1194a171c50548c186522302652d2bb16160a8c18a92d9106e530c460d53f17211d4612588c125762c2c1158693078e1714505827f064e1d445c240a1814202da651c1df0af64caa650c4fb09fa2e2c27d84fd16e6252c53785fb824246e40f385fb284e0e4c61480c52f053256b2091b49907231438681ce98f71a4cc1a4425876a109263cd2570d4d31c606e829c98df00e401b83292f29319ebc691c498cb00e401d853e8eb700e4025954b0eb5318e075814e98bb0354abf4c5981a607dc98b8ca08f6707bc0f88089005e0e5a282c675070a17a428283c9085e1ecc2094015802a35da62ac0151b4d313e00a9232989b00549614c45802a588208cc015023130de00a91bc98670054b994c31802a5efa617c0152f7930a600a96f0984b00549354443802a110a60dc0152d8d305e00a96c8981f00549594a1b802a4bba230c01508c126de00a93be935f00548f849a9802a4f5a4cbc015270d264600a9364931f00549b5498d802a4ba21e8c01507a1262e00a928e930f005492e4819802a20624c0c0152405259e00a91fa80630054018408b802a022a4b0cdff219e0f94862494d83ee080c8394947847e08ec6f849439c3608f481e493d8cba5d340084937a9ca206a499c6992eb124be0ad928c9253199cba1492184ee574a48fc52b0542204248dd717311d245e2fe85f903d5244e00a83bb25b5242e27c951892130364c5349038b8a5c0a434c2d710d11cb668b872c91f71a3c93c48f58d26614a03bc04d00ed01f626e807c8e9708943a548eb864e4cf246ec5d119fd236e02882f291ab0a54b7c47838bde1e0a407c50f101d233e19b989691970c9cabc433f87420cfa019c3b1006521461338850919307d4b1248c5819a56d2461c5f32fa523062f097f68517012414548b78b5e5ee2458c693268522b633b92d6914f1a44c0e48a58d265c42450c3bd2625225e01d95e2871b07ec1c6463589fa18d244ac5c52c8d223e37391db0546530c2c7830e911361949bc48838d025c3243dc6450c96129a43bc137026a1a32439c053009e0144176834d04dd21b69c2932d0afd21a612981f72925219e00a96f10951218e00a92252545217e2048a1b080d216e2bd911e90a708fc65046cf802a1b3a03bc3a500ed213e1db9474908f00d4b1547dd9c1e38f43438e348eb707f412996248eab0d6c1d083748c0708340d982b3258e07a22cfc03501961b922c0c0d11c5d15163428121094d13be1c29454881719ac2f183850ace0f8e2a287eb08250f86176940d05e10e461dd983c859f0344b03424d8b8219ac25794ea845f19ac257950282cf0f142f1841281db095c12a908480fb4e1427c91ce80f70c9c11282a3037a1734419883110564c8c3ab876b23c64714122986131960b2c18a83a9040604c4aa1407985420bf4a044077807250c2021c12d0219010672a8fb104aa3eea01fc171032d00f600a8051263d00ce2499535005a0e6200dc2d32b49006601a80d12bcd005e11098a2802b01e403b807d0852005c00c898b008600f400a80791236100c26d887313525ab40de8876803301f403c8033002e006c2b0898b007e03b200bc0330032005c2b0807d00f2006c117803f8f9a59ec1ca401990e617042e1898c802f005c00a88730032247cba088050dce1dec4314019802e01dc03e8079006610a4439803d0086100c20580192e82201c3f091e72d2a2584b9b88ce8033136cc3f86a0802f01dc03e8079006610a400a8873007a010c4a1893d1212170c201840b09b61a8441887e10032479cb4a89292e6e230a00ac07910e6005c00a8943112e24f42e785e526f620cc3f98601003315b44994015802e01e412688ad0bc621cc45885cf078a01dc03e83dd084a00cc00c804100f6005427b803f059e20cc3da87f3082618041c0856102ce1f340f588a70a86404a01fc079006600fc020804300f601f48238ee905820b0c87d912307220d249708580872300cc0218041208e00fc77482c121f60b0c891917907220d249704391802e006400d804300f601f40f58397114e422c2a1916e802b00cc4488014859f173c35186a107ca0e420b3c01707c1005600b8079049a)))) (q (q (ReplayFast.packedGroup 6 0x365a7ddc03b27593ee623a89549f6313f4281986a94770ce419d8a3a9f5f168c2d984049f43095411f888c9ed707f48154f5f9ebe3dac10281f720ed3dae7af906703f642aa7afc1f9040e080c8364f5983f6081c7d84f559f7207e47ea4f5385ea02da7a7d4890ea93cbe09f8c449e4f06442504f1d84ce07a610581e89daf4fdc0184ec78d02129a213c4fd084e328250cc2fd039a2862741c38129fd1d2e15183270e965e4c99b454984aa1522732c1310de9250e8bd8e2f07ca467217dc2fb26e2250a725c4fb0a3e4fcc3ea4e3d89f612bc3e1983e92fb08ac4be4e2586f600c270cc5d104421a3c1e485f11c321fe441993fc9c3318f4a8b4e13822e051a707c5e30792137c20992c92f7538364039740903f17a440f48a7819a39da410c5030bda173c195822510421a9c31b88a71065381e0c7899704dd37ee027947901360f441b480309bef159ca8746c98d92057a6fad1e323920a9419c94ee80f720cc991807b283137be0b193f69bdb10dc25b84689bd71a4c1e38605100a37a693792df0fed313e0278c4e9ba706b40e04da7826604dc09c8eae9b4b037c1da960a98ef0ef463b4da387ba59426c0c26726dd35de34793f09ac70214bdb4d2f804e34ba4dec9bd1ac535d60d981ec9ae3395c7da82551f7d35b67958f571ea63a8c06a804d0742550a6b4d053058244126b3d15b207e14e48a74a0d9ace13f42808a0c9acf288427c8a169acb14540cd4a5d867629726b1c9db13e1358658b84f91641357e06c808a9ab7372c0688eb49aaf03641aa4d5580a2014c1764d2f804a0aca68cc053041e022a68bc12107c1339e0d781c2928f251c6734d0d8bca178c2ef8a688adf38642b7823b0486380a2b7c56f1be91f8ea0487e3238934261218d058a720cca677c08301120a72673d035047a384a617c23d1c292dce898830b1f1928a628d9196944f16a42d08d6493b726fc19e89d0937b26f44ed4a25807600e401a8dee944748840e2829304e1286633982d8941f2dcc9864a039fe214e47f249f785422a724f5c2a1154d276e4f08337139d26f619d8339137924a61e384dd09951b2642186e930350f9eac7819686670f9c5138ce7066627ac1f386c91452276c41e892893b7289c37383290d490cce95d8332938f0f9c5138333138e4aec4f549c789b61b2451483290d4a20ac8e4892982be280a438c88f10790f9e19a83e68d5f0f5c1ec803087cf0f9ca8089f687cf0ccc97285a70b5216fc2ea924f13d61b245148a250cca13cc15183e7143218d60ae960087cf199c2f084fd194213741e3975310825c2421687ad25590cce3648a2910e2276c3578635144e1b6451285e102c227ac1988c2f143213f46508333108220f43d6926f2a0227dc1e385c527025c241f3842d095a0dac279866508c518d63648a2913b621c431a8a1909d226dc0b089ea8d5f276c3648a2902c227ac5078a19066613f431a8a2706621994a8092bf0d5e27dc51285a9078e5e6418f883d029253e231ac9db0d9228a40b089eb066613f4339863523a6497c0a486c9145205844f592c7138e17bc19e928719de24a2507c9db0d9228a40b089eb0ce621c46128a0f140612bc17e952702bd1b2636486d70daa289c682976110661fcca038a251a12283c50197410ace59ec5114d098d921b5c36a8a271a0a289425797051446224427b98489a0b1b2436a8a2719cf137c2718a19164627da199c4df09ba289c19989f68d931b2433e8d048d93283c3648ce70a222862673ca0319ce271c25791f30cf614145114ce79a12276c36485130a22283c50c8a0319ce4b845114ce7839a4c6c43684df19cd342633f8d0594064b8451196e92c62283c50c8d01895e1412364c6c92be2276a364d29526fe271c3648a23144a159c94487ed10465a5267fc511291d20b6291882d0d4d339e67389f699df10bc5078641064a20f4373883f0fc21dcc33384df09fa5d849fd814925224a9c4ed89c705fa5a5419e856105b2071c0e696db144533a6331846306d60042673c6ad144d158e2b1941899cb542c8f34169856205a418e4b559dbe0b0481d4ac5a1d2445c168907c956b0bf4336868c92fb17943fa44cd89e613322c5d8a7016d13360ad91ec857725f415d8ac509d213cc9ad842d09e2136c67384cd16aa2c842e7832905461a9c41889591769133655a8ce712fa133415d8ac509d213cc9ad842d09e2136cc678afd19ca0a8c2c5858d2e592ad6673897d099a0aec562842d09e213a426d8ce916aa2ad457e84f9054a0ca445886a499d3339c4be84cd158a13a467498cf164133a62748ac5099a339c2e782bb09e64d6c21684db05460ca435388311056256494d93851769339e26684f3158a13a45e084f116ce4e143e3897d166a0aec9ad842d054625645e649a98b8a5ce24bec6612d71133615d8ac509d213cc9ad8437085a13c426d8b4d17362eb44b585cf12fa2b3c6728b17135213343e58835313d13361e384cd02924982672c2a306521a9c41888b1261214b43a8497d89d22b1421b8b9b09e22d342798bad0576136c4be4ccd874e0dd24bec437085a2dcc15088b1313d0aee562843709e213cc274866b169a2e6c5d68b2b0cd610dc56284e916e62e6a15cc97d16590ade15c82b705763b7a15ccec3057240ea663c2a312b12b1627484f3158a13c42168437198e) (q (ReplayFast.packedGroup 6 0x41ca93bc4df2e0949ae1a5818709e24842930c0fb033605bc0bb8bef27fe563c0cf4bf38c9a2fca92ec03700763ba2784cea92b2e3c22771cee32b2e3d2a927c44708a6493a92bc44b08b6493e44881450d320c1c04484bb0cfa493a6cacd8f0a323652927d5d523e20e5a921c5a930e948f609481351e6948ce33f83e0a46307fc82a40bd812a02f2917c7111bb948a607e8986a43b3a844538e5d83461cc43888ddd1c873ac46cb48a7819a229c72e82c31c8547c629a933a9d7b3f3c75e8eb49f4f33bc6b184ba9e470eeca4a4f1b8cfe42e2604c17502de3022756d5df2c5e3c226eed62f1bb9098e1318eb48bd73c6c76a42639f8e3eb20dac0491e4503ee34c836b08b2114422483b708ae00448f880b50166487436286c70cc65b3c0da8319046e03ec0a28981069a0d241378193030d03ee8f880b306d6004434c921d0d8e5b3c22b84490d8a198c0da845908a20c6411b824b19ce3ab41bd83ff07e20fdc07d834f02ea065c027826b006203947508e7f03461cbc39887450e2204047518ec11daa17ac76440fb8d32198c1a582631f4e03ec0c3407780ee3b0273fc0d51d9a39fc7954e6b81aa39aa90ec3b7089248740a284ab097548768f883ff07e20dac00883b708921a642ff84ab097602140cf80b5033605d41a7826505393ab61db8ead243a0514912c513097548768f8869906d6004422b84491d5a1b143318ce707ee11647d14319865e0c640c3503b9ce23a92756c449095647c41db84590976051404281c507ee3e8a738d03b1cd530266048eac8e1f58bc38787110e361cc40d180cd1ce147c622491f104ee144c2555211a8f2065a255c67d112212aa902d8172ae93a860978ea0a40704a498381a28957488c25551fb9e1a565c75a4ea59fee3c3475a8ea5200147de2d086d0a3e30edcb3c51b3a43a589a058c3a90a7246cc05851dfacce47c4006502d840a07f410191df20593f2e047921b32161cc413f95609efb3f2cb174dff9f8e17fc6ff812b08423f3a6ffc90f009217fc00684211bfb3ad422a8ffc801b00ec37986ff07ca57a400693ac92c301247954847826a2584423803b2cce4eb437f800d015e37fa423cdfd108e3df28f8c6ff2955473e8ef91cea3db339c0e185370cc5477e9108f5ea39f07fc1039020a37b08ec199510f930e198a6cbcd971df1411e01d92bc9e3743ec79a9107075208144874d3b9e36415469d90469c133cd4874910721f640a47049103009204a412183a904020344c79508b9e6a441c87d90291c12440c7c1804902520ea410080d107ca211a5efcf351daa441c87d902917be38226f8c1351e363b046f8904720aa012407380d10752081c37a4fd58a72422a7d6d209121e3c327d3c6990cc65cf42de81b5245d3e8e75a8fcf05823ea2791c04d00963c8a78cced91faa08047d14f17a05608048874ed983fe081c7d64a0394063e9a762c0530416022a6eecf191e2e0b0c7994dd99bba3762604cc091d7b0afc1608fa49d633ac476c82011d793ac60ff82071d893ab67588eaf057a3ab278cc2bf05823c628d9d1b30dfd28a651491a09e4f3c9c25351b38f2e0dda4cccda7133146161df85850db543f612f888c9eb304c409781271e153d567ac8f54a18b3b3486990c5214e43f47954d5f809e357a8b7d5eb016d447e86983a9218943f61038d3a8bd7069c2f54e53a3460e948c24ddb9f7e03446ff4dbf9b7e394c0658dda9b8337046f080cb1cad370606880cd1b8142f64c5846b01fa389273fd597214e0b4c85e4e719ce2392400d8e7e9d4304d40948ea0a19f433c28c90d0a1df013c06b808aa1734ffcac750a5819a3a4a735d4491cd5428e866851d219d2f462e18bd10c0936fe06880cd1b7d42161df84ba8c131fcc303c6090b12181a688c5c31a2141de26f882ca0db16942db8406a0cf513c9a0504b809e030c0454133825e04ca81dc0cf1cad35b64878f0d1e1204bc6b645858b0a62bc045503387ee538a817c5db0141409e02a83ad0115407e6e8823f1e7d366e2458d9a9b2f3a8c77480490252365a80ccdcb1d463ba401a80490252587280bd19b0a32467a03bc0771ddd3f968cd851d23293f2e09795f89de704f417281229dd715b419940b1847a02c2434c12910d13a9e06a8ea71d8a3bac779812903fa225a77ac23d0665341611e8d049b7b033c0698dbc9d4b0e944874d9ba7760e541b3846a9b2f00ecb0e41338266049c78740bdb1ba02f26c8c129026e3a926c6cf071ad63db269dc3a9121d347e07a8122995717fc2144c8789e21082634d301000602b2624cef50a323bda60fc25732152fde992829726d91a5e65586971b2e146c60f8c491b191a5e655869717ee365c28d8d8d076205146838d6b18d12fde68f8cab1b2e307c643818102f22fda643c2bf1a752fde5fb80d1025e321c07495fa9af7039ca364d6b897611bca344d078762124c676c13f09751a5e6cb86971956307e28c8d908d2f365c7f2864f0cb21a6c34c8a0f095604fcc568fcb1b4232ac6bd8d6b2032409c60f901f0d2e347c1a68d0703ee52a467646978d321a5c10182071a0e405c6cd4c1f8192035406880cd0116341c5fb8c1f0526563a813c12f18931154624501f809a4af280cc037006a31240be8bf69ad70e842288d6aa02f189436d4fcb9fca12dc7e54fe58cb2193c2508fcba622) (ReplayFast.packedGroup 6 0x1b1403186990bfe192c22a8453088e1144a3e8ca90f9a390c331820d05c235d2325c0fb069a018c2f584030bfe51f405845eb88b237fa0ebcd6d0de503ee2ff80fb03ae62cc070834e83af03ec03b806303ae116422a814303122f7c3258dfb0bfe305c2f589618ae6460c1d091788bd728942f58575246238222f5c9610bd5192e031807703ae116422a80fb03122f7c0a18dfb241e3fd47fe8de11f9e3c346cb8fcf03fe3ea20ebc0fb00ee018c2ff8c17030606342288bdf1b3633ec0c981d71d4237c480c864a9be357e46ee41d780b601ac0eb4d9b8bfe305c75a8fcf1db23eb25efc1931b8103ee2ff80772aae01dc2ff8c1701f5211e7ac8e9f02563aba131c2cd185a3cd207dc34b00c603ec13184f108aa2f7a131c0fb00c628941a580770806098c6b6923d1b36050c0b88dfb0f9a376c4238df121163e4c8ad8f6105a631726f8c573257a258602680491ead211e6b68961223e211c8534d9b8696018c07d840317bf098c6b68d9b1bfa08145ef9019058237c26cdcd6d218903ee22c8dfd00ee018c22c8d9b069603ea6cdc457076e114422c8d9a9bfb3be46fe910681f73e8c91e8d6d01f63906766901b0582429a60bc3bf0b0e4ecc0428dfa80ef018c03b8e4106920d3473f84f108aa060c0ad844708a611542ff8891273a1a6492782cd0cfe46d42d584210cc60b847218d6d1cba15d460b90189c873e7c7214e7f831a06240ad844b08b617fc448939d0d32495c166867f236a16842d785ab0812198c21082e10162397486789471dd539768ad90d31c5a42544a3800a816317fc21086f31f7e3ff48008de11f523fd41f280b09c871bcc7d68eb49c8311642288dff869206326edc5ff0afa40b42ba90ab205a473a399c4ab0e65365e09583e523bd35b606a8dda8de7365c6ed44ab8aea15cc379407780c617fc448857d033601dc26d84f309d213c422a845102f20d3c1c884ab1ada2f7c77c8dfd85824152325cea11b82068c32587309adb0d3c44884ad0bfe067c4288d6c89573fa47e78f0d196637f203bc5ff00c601dcc25819b069e05c42558bef0da216842d78409084112ae2ff80770776112425595529b8f42ac81082c11da133ee01b8039006a371a03bd89100ed098e9048fbf1fea378478680d31bfd01de0cd85ff112215f40318cfb069e05c403b8bf317de0bc49ff9747010203240f782631ebe2f7c6f890170582406203bc5ff112215f422483b7095646ec25d81251c8239fc0d1901700ee433a720c5ff0afa3f1c7df8ea51b2f034c6f04cfb8bfe066c448857d00c612b41a5818d08b2067c0ae885119f6405c6b6c56d21e533ee448819f0bfe15f4256885117ba43ca65fce8d0a323a3a5f3d8eb31b20cca453c01117ce33ec6878d09197d17ae91e92bc81f7068c03bc735040a01dc39887110e6600dcb1794831ead018e93086c500c6051407d8213060e552491082f681f7498403181451bf617fc7918349069a1b1407d86990bd60f7427880b5016651f46cb8053041a2604183839f05c2229c22d844b020a443a453c2cd114e35b46b38ea71da1229e0c382cd032615d475f903b1cd6305c7518129114d305eacb8c169b2f17fc03185eb24c203ec2788f2324860d3436386c504e2563c6cb816f032d37ee1d893129b2f05145f982f7060e02249124d6d9d6a565c7894d67ab2e3d1c1618f1e9a7715d46cb8575121e305e69d82c31e7d17ae2ff926100c60d3436398910d3217ac10685db182e144c13b4c17a8f202dc050809f181309d493e45eb80c60d2493086c501f648440b7817713222fcc17b97d8839f05149ce90850916157a031d26100c6064c0e78125010a021c93080fb00c61b1c2f5464b8e22377477c45eb82ea0d3c06e85ff085205d40b781770bfe0d3c06e829d182e490c13c92210b0e17ac3258e5c927b3c5c0ff820720bd229e0d18733257a599c0238e408c97488445345eba44230220e7d26100c6064c0e741d79d4217aa0e7d26100c605d41a781cf03ad17ae95e81a31d6248bc39841d78bfe144c7d341cf8bfe4984791806302ea0d3c06e80fb02de05dc36398910526305c8c29243144648740ba816f1d79018e1f3926100c60d3c0c0817b0d8e03ec34c85ff039e035c0eb8087010a0494214834f28f205ec0c086c70bfe490c13892210b0e3e8c73f81a30e621c447568e4283af4984031834f0bfe1a6407d86c702f606040e7947901ae2fccc488f23248609c449e864b01fa075c62290ef073e46141a7947907ba05ec7ea8f6f01aa17ac1018d6c83af02240eb84bb091637ea49ec06324c21b1c07d834f030217fc34c817b039e51e4791924304e20f7406b809b009e2fcc49e90bd090a075c25d9085188a0e7c6b385751faa3dbc06a8d6d9ada365a7b7ceb51fea3dbc7fb8f59295d3f567df8e7f2189359e86991831df23e4c80080d5205a01347ac9542839f2fcc137936d04ea014c2da85bb013e08b44c580fd00620da4245827731520282031c5ff01ba62cc930989101f649ac22d844b028604140cb958f0d321b14030866301ba1adc25685ff04960a4c1339479188a46149e096e3237e37ec0d290f31e6a359c5ee8345247a1e243c287490e5e068c03181cf20263f5484a50f385da41cc79acf3521e63d2c16a9082a0e72b4456f927715b53cd68398f3505a23c92839c2d305ae))) (q (ReplayFast.packedGroup 6 0x16ac3928182816362440ae818f02b2548c09f80f529525b8c68380510bfe134cbec83071a3e59dc04481f3290a11bc36889610b4216bc6cd8077016e069405f8455016203b48bc8e91233e460c8cd8e2d081e597a076cbc5197e433c3798947111a605407640bf817e415489d82c31df102fe0eb8a2500c602fc95e812f1d823b747748d091b95134e02882e3236a16c42d781b700ed0e36020800b2952341c09f834d0d3217fc1b5845908a211241db8457002212eca39893308de04741a48307290a061c49781f3031e0acc0d286c300c615cc05f8e6b1892094601b80fb825e4af205fcfb51ae23fdc293838c80ef00c44c583688083002c020848f035e0104005813f091e421403b834f09760eec1cf8dfb0f9a62443628e290d32065428880fb08b6112c22a810502f6236c6ed86632f92370420182cd05d202c405f875a81f70104288800b027e123c84284bb077637ecc4887cd1bfa02fe5e2856d0ace170c5ce8baf12162dfa03bc00b027e0104247834b09760eecc4881910d8a1b1c71486990bfe065403b8455020a0624be480bf24865f2c6778c5504f20ba439240bf891e04fc25d83bb04ee02fc17487251a3a333c15e8d38817f17fc177865f205d01de020800b027e123c1a584bb07760e5a020c00b008206bc21b849500ee116c34c91ec80ef09440058041035e12549ff84b71a0e17fc44886d101f648842d085af1b36070c0e28421004e02040f9821112c202dc0638dc100ee018c05f92bd025e04d476a40bf8bfe108405f4251801601040d78495086e1a6422b91ec835f04fc25d80892442070401581af024619fc17740bf80c63ad48008d711f9e3fdc72b85271ce23ed401b8131074a150c05f4239834e095464141b38472094444640418bfe22442be8041001612b42ff860108b6112c22a8d0709a612dc24a86d10b4216bc6cd8421312206cc361d19f2336146480041b391221b442fe86990b56198c0d9829f0bba03fc361816f0e651b0e4488bc50aea17fc21089612a1a048442f86f312ee1b0c1a7497781a2289413d834b0312063c5e88063257a04d48148d0921f5217e7da8fcf1fd22f7416890728d870c9436141b385d206cc0f844d38016341c300810508aa112c22d80ff0082224409f80510d3212ec09197ef073e0b3433f91b525a216bc2d5840106d2134c3318c29053e0ba40ac819d1e36062419298910696376c0eb80b10d861d6e883915b20aa425486981350eb51b0e5e290cf0de6623c418876b059608f419998150a7245d2300c5ff0c0213c421086010bfe13cc00584f109d2224409f869910be1944361867d0cfe59dc13b8d1f004a4d9c0ce80c70496176c05082651bb6075c7d18e411b2e35a47608ed51b9608f42a3485f8c02114c34c800b0da216ac07c84470cc6010468385af06d213cc9ff84e9027e12b442f839712ee25840c0834b065e075c7d18e411d7e048415981b31b2e35a47608ed51dde3b246e5823d026a013462c4d69a5e2271e90f95de92ef05e41cb485f912201440918c2902b2067404d8183064a0d2c6fe84db178a3904c4788350dd2147ca43827f0ada271a300c04117de1b442d785a1001617fc30084b71b3617fc2108fa3189235a428c90510582440a300d89117de1b442fe85dd0b5e16845f98ebf112204fc25d8277077610044c8832f0c020614399d0b90339180613b8991064a17fc7d396dd027e12ec1dd84ad0292063c68f817505de075c0e3885f0c023e8c3798cbf18924fac023812f0e65217e4038805247e476c373988f1aea0a8c18a822b15124ea45474041b12217fc448857d001622441db845108b204fc020815b030a061c0ce941f055e4a841a58d6f21dd01062ff800b11220dac0088457076e11242288459027e014434c84ad1c86124c24a81211266543408e972b0da247c4159829f23ee16bc0d9837f00820d3ca9d8397872e3822293cfff1cae103c7fb4397872e0afc15e8ec089570ca419689e480830f742ff8d0d064a0d2c10e8f5f0116032405a885f1b8e37fc0318cfb0ae62f14c478831106a1dac3748041257a04bc09a82c68083018c67d8eb90a4e137c02084ab1c7e37144bb8eb2895712ac6ec404180823f3472a840f14c912ae09882c10956394437f96269c87002c714c3b719d938268748edd058240d26ffcdc9245a37c6c0683329b93170ca84988e9b8f2f446e38bc58ace15b45e24d9b89e2102420080b50851365e7c18ea905823dca6bac4ed162a49945934d6d825e550a604c4ed162a2c242828b1e97bf3ed46f08fe921fa395a1cbd0291daa0b0c8744063809a012c0238e628017002c1cb851300c51bce71485191c55192e7aa8fcf1e6a3fa47868fb5068a04aca498788872f22440058063096e19f4aea8397005e070a031c063011207122f5cf3523f503ee1df92b880ef00dc01d80351b91018e25d80850389002e2ff80772aae03ec03b80630bd611541a48183032617ac228807701f605146fd86c50d8e018c1a4844708a6192c1a681d7001648922f5c64b00c603ec1a681d700ee1b1c36285eb0de606340c485130896116c0a28dfb0976064c005c14501120c1c34c800b05c2198c2da8c08801705140448307059a17fca3e8961144a06d472e8575257a04a4795901f1ba23d2c0058f248de70d2407d464b81f605141a680771bf6) (q (ReplayFast.packedGroup 6 0x30c20aacec3047a3732071c3251c7e0be4071817102aa05ec1a4833508b210fc4a1840320063e548ce917b1aea09e464680690dfe1e5cb758376887f123472840e39c7e038c1a4848d096e05148ce9003087e3822246c5ff1c5910fe27b8e7087e31a14aea40e3896e38fc0a2834907e22d5c728931d0aaa05d4071898121aa10fc8018efb1ca6425c01b812f03ee4af221fc5ff28f90fc660f85ff1c7e0d24192818502b605640ab96e928fa17fc71c83f1091a4c7421f95d502425f64c59443f8bfe10fc25b8145091e10a42108d8d00de5f644bb8bef2a4600bcb57886703ca2f1426f856d14f510fe287843e9c731ab42104c1f82ea39421f8c3f122ce38e4780900b21be3a640978c1e887f10fc2104e719df646846b5848f1ec539ae02680471d0d398eac78e509cbb46748d085192005395633e97269ca3065c247819c9c875be468c82709c833bec82b82c1221137fe7828dff222138fe71483549c5b036cc594e298bfe002c714448d891a12540cf4e29866a1b6a712c72f25e1307e0478c1e9c1314648d04dff8582418a6fece9b28c638ea144c2891d3132ce77d915d221232cc7b1453da9aa14f26edc26b2415376697c8501318d372e0b08ad09b7f38ac1f291769b2f16842d4827093eb27d413f8a5a9acf48849e082ee9a7730a4b8e4a7b94f62ecc58c92cd1769305e33886b9250a1202357c6af2c012fcea60860497df17042e3833292c30efc8f0490f81be32aa3e8c7d123411c3e06a8d688d97400c0eb8d691f29018e00580632be24dfc365885f2e8e067c0408dca8d97002c03195f126fe066c0ce813f0246009413b80c68c970fcc0c643f187e236fa0f6c12f026a3b6a0d5c3bb0805018e03181ed001606ac33f81432bb20c1c1a840638356018c0b885ff001609dcaec91f3053a0d4a0f6c06302e206ae0318193035617fc60b41ab80c607b40bb800b00c64b8430095d90bfe555c0f6819102ea192c5f78bf312c21b2c6cb9615059a0bdc0d59003214a34ec6b38f068c9762c41db864a83db018c0c985ff182e1c3c27885ff2aaa1c3c20183b7097605141bd800b00c606449709605121d07ae0f6941103d5243e6e08dd90aea243a6ecd16d1eda3c1c65991129b9758546ab4dc788a6198a387c5ff0016018caec82770e1e05e41a883532c2a504414e470f8bfe018c4908193032206340058dc1200638bc77d8f631d2604bc7e5870f068e43526e2c0cd1d1936f606680d11b85365e0ba83509aeb075c8018f951c5e068c37e82ce9ab7356c8724d7188b2100a6b7c32909be27a21f8c0d51b79018e03184f10bfe555caec800b07e21164b658403284205ec1ffd61506a10fc6278869902a635bc1db84bb030a04fc0a283f107fe065cac7826506a935beb658d6e9ab741bc2a190ca997f02d40c44cbd88b205ec2014b579cd639c2389c2d705aa43e204fcf511e520b4479c406380c6002c04f845508a6111caec869903060d440a2830728225084ac785ab28e6065a325c35306a2037450d409fabb2018c0c381430312002c34c8351060e5044a10958f0b56027a2f5cbc509be2d5a144d4631c71039626e8a1e80c7018c07281430bfe248400586b704ee576425d90851bf60e7c9da834702f6041414e824b23e65044b3b81972b6e06d43258f35247a38bc01a80d105124af47bc81fb1f250a2601a80d105124af47b081fb1e4909e67178943059d039600585ff1242018c0a18f952bb205ec80181d701ca06541aa8307059a55fc7b141afa82248ca072c063001617fc4908d9f0d320d5404fd5ed032d018e13c809f08a217fc490800b0d6e06040728063032a4b84adb83470d8617ac7d3824b1e6a3b8c78483450f121e14389872f2bbe356c0d140e5a5c25272031cdc12bb2002c2ff834725c2065c0d78fa70c0247cca0889612cee00ac07281ed00c6400c6fe8575305e3bea13cc09f0bfe24840c081d700163e5465f9002813f17fc0058cbd2bb20614b6c94791f4e009c04f94110bfa09e497081ec9adf2fbc3654cbd9ade19143298cbd001612ec0a283549adf002c2ff91f308420614ac78f95200639ac65fcd691df5316610192bc989361cc872490f9ec63bec729890e8a4f149c229844708a23ebc331452782a6149a5eec23d1f5115260958548813b027405b4bd187aa02a25abc56716a103e607c941d024526ce2d185b3080110262d185b3081125de1e88e2500ed251e9d781691dad245e32f865d2451236e07797c88a930b542a4485f827e347a0d5c1ab122d211e10c8d5e8eb746d40914733902226ca379c56d0ace2d5a361cea1108d18061d8839a8a4f51ec20144d38556218a1c6c2252b0509ce295852d178d087610e8271035b06b40e1423984de09d402985bb045a08c403b41cf89be38620dfc2f118520dec5f940ed8bfa09ca05fcf3321ce0b5c83840b1adc248ca020c3370eed002e2ff800b00820d34a5480b10d8a1b1c0e78349027e123c25d8089060e0b8c16683b707760e7c0c88d0729521a640ca8063017e57b4abe8ca9265e333c6818c8519d608e460e40bf830e114c22386632afa5644654932f037e4af40978c46816301042ff80b111224e72058c041001604fc1a68699071a0d24058819d017e5f64183808909761254b95892f0da242e406385ab030634bc39240bf8d320b8c33f91b51e36) (ReplayFast.packedGroup 6 0x3ac46468f331d5a3ac43f480f1030e062446d813b033a0d3c18186db1d9a51e23f4c0f11e66066a32dc64f0cb60bc231ac6211d690fde71c80e482c718a4a9d40f18c6a38dc1ee8f331d5a3abc75880f102c60fdc80491a5026e35840b78de3031e486c3f48e969ac3063405a8f1f0db50fde9758a0d02b60cac1bdd5311ac1058e7588ead06f605bc6f181631d5e0f747a5823f141e40248d281371e8d0dee7588ead031a02d41fb8ed1141e31dc77f917f051646947b383a71e72565c1a697b281e33c1c0c68f331d623abc7568e370c6a283c77180f1047e3c8c0b1c6290db503c650780f10292058c98c8d6f143e2854504842f0792547a0b1c163275e0f44018837b2b761b6a791d0d90a3a3f1278fd52f083a04f47778d1e9e0f3ccc71b8eb102de2c1271bc15b1e663ac47838f231bc63abc75686351c6e063c4618ed11e3e08fcad38f4ba1ba435c28d8fc29e3f283480491a51ece462c0688475142e279c19c92029c6f3ccc7588f071e46378c7578ead0c6a38dc11f8f1f191b0d346464f1f9e3e437271bca0d2012469474b80d1026e023c718d5850345378e71b8e310a36378a791cf331d5e18d4072815b1c713b8e6f2851d1c6538e677183271c72137457d4c8daa5e3c8a072d81501ca32327a3d66528153ce686e900923563bfc7b380d5040a039cc174f338c6a145278fd2eb1e3e0ca46b04f2986764792791c6db06a13c7ea98832925d53c2690d86fd2b3d3b467848ed09e2f428c7df43d387a6108231ac15d0c6a3ba69ba96008c6b18d44738ee90db53c4e19689ec9e1f079c1764f0da2aa455c28e8fe89cdb0e948c04e019fca400231acf0d07a618d26f9cdf31c02090c80e4df3847e08ec6f94e599cb203540668e6c9cb33f040678e589e1b3ba42104f099e12146c28b8fec9e13457c28c8fea9e0f037c04e4f0582563c3a780ccef29353be61da83af06d117ae2e885ea86af188c313835694d31ae496285ed0bde29a2777c3050606022a775cafb02c22aca774cb231dd20a6c0ae960103120f6405b4ee982ba58040c381890b4e16bc1ec83d7020a02dcae5862f0062020c906834f01065f64c4c95e09dc7138c76dc3291db30cb44f14ed78cce53143454eb3a9c655743174eb19d623aca76ad1c70baa54042104ec383220622663c695198d3afe76191369d5f3abc75f4ed19fde458428e91649d8308f47d248e791ce4672756cead1d813afe89f8fdf0a364512759cffd2332146c8c84eb19d7e3aca757ceb11d5d3b3620f841d01153b2604397ea9d873f6c28e91349b8b371495e4ec1a016469c28d91ac9d7b458c28e8ff291cf239c8014eb39d7a3ffa756cead1d653afe28b85191ff53af628e9192817b033405e4eb581be0282759d00f0a3a46a25a0cb410f96133a758c5170a323f72757cfe10a3a4502756c5170a32401a30ec6110c393aa62d385af0c613a9e54b9303166902c62899737024217e40584ea586920bc2751caf302c22ab20d7d2e1035e0bb410583549d431a0485b4e9ba1a2424c12991589d271844b654e8f80220f945fa4e87907e1dac4209323037a4714c1c82ca9cff536c8ee94289ce3080c7b5461d8c3a16f2720c0df1ea538fe8c791b10a86427a71ccaf309c62c7a704c5d11c1138a61df83bb0c5d382611286ec9c0703540688e029bfb61a45e04de1877659326edc3bf077618ca0d5c3b70355375600883a9074236126e7c1211b8f076c1764da186060d526cdd2d92c7935c68c691af2139355e58e8a7f26722b5265dc5cf09c620b2648c4df0fa12fa6348866f274a4b125edd48b0c5d23d690385c911ea20ca3e8c6a510564a6c8e4880a8e0347745c345eb8b920cca242c5ed0ba60894a6d941525b218dc9b9440789fa137c28f43f996620cec54943d597d21c045ed40e3b1ee262201fc0e3007e0d2c2ff83470022566c2d985a30a660cd4bcb8d2b02e205fc0bd96011b62300cc25840707ca17aa159c3d5018d0a262ef970e807f038c648834706960cbc14485ff10a2355c027803f091e0bb425b84b9132e357c063810d1a5e116c6d08484807f038c6488347069600fc197828928f2355c02797cd096e10dc25c8997018e60a40138159092a048415983f902fe39721fcc18507f2371a144cc9105111b0eb1383df2bfd0a26071834b068e39440bc81711cba123c659403f896e038c6488347069600fc02784b909e2265c6af958f1ae204361088e40807f0a2424783dd01c60d2c1a38c9108de00fc0cb86c302ea370408681a320050a26144819e8d9b19f436642899922038c1a58493033a05d40bc83dd0fa2400c6fe8519051132462ff984b01c5314e19b84ec980b1b4436d46cba38633f21fccc05192232ec62980d11ad1043639787310e364c041fc9627021a39321fccdcf0ffa37521f6c79d0715038e07186cb077617fc21083f907da0fcc6cd46cb81c6060471480e308aa3bec0bc86ca821b1cbc398871b260251ac0864dcd8252364607592049b1b4c041674d7581d655d2619c27f13e12f766f08bdd1f7d30a661482f09237178448d4c318cd253c24ccc12f1331307e349971e93d717248334603854627aa079c0f30c052d5e2e197408b3f011c2cf4a7b814a376a4a1c12f1b21224e0fa966a90c71444b61448d9aaa218a1f1c5e907c510fe2ef889286ef1a0461942798d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263c0878533077e624caf08215187d263e29b81c3131e043c62d834903022f84ab1801106d6264c5f381791877375463f8c3b1ad2498a62dc18117c205e4ab18dd5195e488466e9533191d263e0879563002200ec328865d0cbe195c2998649077e15f4c4995e11eda07cc10a820f001e317c62d818102f213c44c78de119821bbc98083d5257a6362694c5330afa3c842d585a306ae18c2690d57d069a300a1eacc6b07a92ff65fe8d4699ab2834193953097fb00446d98bfd1a123352682d633066533ce6858cf104aa308a649cc931951337e679820703f6337a679cd2903f233ca48bc0b302ee245a071c01106d614ccc7680e299b755f40be8c03802235446dd8c031a12336a669cd5118a20b0c66d4cc580220dac6a08d0b1b5e334cc6191bc9877004401d8c3a847f08ec11f8be2998300441d08d7885e70eec008836b0b6656f46f0806f05e5324e0098c5f192530ee95e812f026a30ea657c01106d640ea647ccb918a235b46474c93a08e0042642c013190a333c04882431c6114ee64998eb0a760cca64fcc9f00212fb60088bed198a34146a64be18026325c0698be098d756746424c579afa00424c9cc57132607f4660412d98d604b264dcc9b1a4232ba7d3c011074e362a64fcc93193e2f846848cb499ef4bf47d3930a993704e409b8c9a98af264c67b412d995e04b462b4c5b8096012462d504580ea01bc215503f8a86255281dd8ed31920cca7b6c5ab0b463db2790c5ab0b463c843164c5f98be326c0958c5698bf04a409a8c5e981756046054f21b1be18c2711d36d2f4d186e7119045047a430a307c51d22010b4e307861a813f027c1698f20946f097c51b5037893e236a7b6c48f1ed940c64c584669edb38a467642f19eda0bc27a8c63304365d7c9708fd11dd51c4e84487131ea13f460438089060d3c161fd954c9dd7160c3194d7d87420e9c6be4c8d9dd62d9a617cc8d185e3c147e8502f807e018a7d2d5d92c2939a63228fa49787054c5e1416b928e05ac0184e619cc239a252fcaf916ca0cec52f4ae78cda2b9a79dc1ff040e4192776c03700763bb2790c2d720f102fe79080bf1e760b5483d4ded886e0ebc1da84a10c8a37b2619cc3314a940b67bc8a469c3f410485f823d1c3d40a6a7a925b1d525e8cbef44a7894e21242314f21817e0b4c1688f20a04300ec01c90489f7b1544c6b41478972051a7cfca971f3e294a7d9c437094d2b9e3348ae69cc3094c7304e75a0f642bc12a8e749e6f1a141f04e9f8282622a6d3d1351f6644e24a1cef9084504ce4a181328923565425044878922121a4ccc0db23f904ce0998f37025a3a7a202cfbd232a0ea48b941319332369c09842b3a4460acc202808326c5407e0f881ef004e02040634ec180923c82646c13719193ade3428ec085670acc20241319fa204c409a8eb69f7b0e9c1d591789c8f01240238e469d830484a2292449bbf377c7608fbc9cc3095c7304e0f89f6383a7f8c5670ada2a127f3c4fb1c313ece28d8fda9e8b450423a8f449cd341a47344bc3ad9e1192501cff114063f9c7d98543178509260de85cd049140763e88afe9c1b48fc2c68e0c8907198421683850cea1ef491f8482a037089434a96f4a03313fc8f75017895e2ad2809c5672f7649445ab500ba3ce545440e858d30154026c3891e6a00315841c087cd09d93fde1e484269f5b13b47d698569feb1584a3f8abe9fe702e49ab4d9b8676366c9b04feb885e13e44584fe58ace26a27f0c6910bde088493d4fd588e211e47a0453d8b8214f27e6ca831776073456c4fcb85fa2b321ccc02f07313f1e2e88a1c9f8719e44d04faf87920f1c5774fada8fe2a6a5f4c52d17d13ea65e296d29f4f4bfc7534d1f833e347c0ce4fa58ca611a27d1c13d296d3dce19d8f729f3f05845204f9d82c2277a7c9d4390f513e0e333974e9ef329bc0b08a369e7b44c489684731e791cce15187329ee70ce451f4f7182c22aaa7b7d7a1100523d629588f48907120cc4d459b887e13b2267c59b099d0cc6198831d0c9a4afa273c66509ce4f127b6d6c505ed3dae2b6941887eb0f641eb83f500613d9e1c283e29ebf0a5c95791b903ce230c137459b8d2a166a674c65119d13d6640e8f578dce3d569a086a30ba20cca7a9c5671a21381e6aa8f0f03ce04547034f4b99da065a200cee9080137ee0a18dfa9e8f10bca6f47ffa95209ba380c33b0e021ffa79cc1dd29653ca65c391dd1e512d565aa90ec8a93033c2a44ee98b4e16bc31546b189ce1ac2708ce11215d3b562738ee89853355461445179e96145c76a4f37928604cc75b4ce98c92197c32e8ce89e6712bc4f3407f810e01fa212c62908493bd61f081ee945328a48014e11a22a40c477a8e10929b07f4101894d244240a2791c003000a054278fc091012a370a785cf710a363e72783c0952b012f461188bd09dff11941da93e89dc752c418f823512ed3b5679190dc97b7175c5ed4e1da2b640fc88b8e1d1a12453a768d6d9004e517a31ac6150c69037606e80a09d6b14540ce4e9793164f9401849f7854627da71cc56d0bc25e64a69884105f21fcca6c834e9c6f3bbc1a74df39ac60d3a6f1c34f0c3e0d426ecc2a30dd901fe03f842881e33ccc7588ed501e135866ec81bd1419323609681391e1530be09a81291e6d1fa66f99037185e42ca078cf331d5a) (ReplayFast.packedGroup 6 0x108c1ee9589112d005668d80551baa01440078053008a02a4008803b18da33c46bf8daf025207ec1ad854307da1b92009c0a900220dac0099895130e041405481528027018400980a901c602bc00a8188815f02a4179815280c3038cafa8013847e02bc2b085ab0b46018474780fb0c5618bc1a6959b00260d2c64f40139d1e00441d4801323f22fd468e813523bd0186054823f015e054c0828c4d0b4619240bd80610d6a03946548537038600441d4803b0026367c8fc8d39183a333c023823b1a064af41a681351a3902be11f80e30152004429b853502a608541dd97ef052232d4009810500620234aa68c0107ca02bc37f8797063614646dd8db30722558c2478d0f1baa55cc9de800c86370044034812906e231cc1ad856b1b090a4610a98bf2f450856071823f1952366400980a902a6050c00885330ad262fc1df98d51a3257840f98215063636546758d1d17ea558c025813505210c6e0548c4d0b4619240bd86b501ca340c667823b1a710a46660800c847f038c054801100760dac658801302a6050c11f8daf07520a441ee89b308120eecbf780df2a8211bc0458c8b03e60c6c636804902524e246ba431b88de02a4008848f0ad631546d68d7f013657442078c22852302a40718153028608fc29b8291070e0c6c0bd81c319890e1e05483911b610c6e05480e302a6050c11f8daf0a6e070c054801106d6630c68242918152363a11fc0a91962004c008803b0a6615a42be98bf077e635468585ff2bc234640f982151a4633c409a804b047e48d49c896330496563c679423f815200441d08d7f0f1a363a0b1cbf11a3601540298051015214cc6d78cf11afe34cc81f412d8a6624642b28914821f346c6cc40fb8a661bcc5ac856516bd038e32b8ce9015313cc054806f00ea13c421185a30b5602a468d80fb09ee043c278845501c604b4317834d0696245a096c4ad0db6002c4d693b91239043e0548075021e0a440b1823f015201440968d1b00aa37540078053008a01cc008803b0a6e337418d817d03824af464f431b81520a44087831b0dae0d5e037807508510c6e11f80a901f6043c5f8831b09a2145218dc0a900e201bc039807503060fec8b7429181522fc468d805500a601442998dab18ea63dc7dc8d86847f02a4039818128ce08fc1a580531a364cbc028812d00aa37540078045002200ec1b592bd17cd08fe05480e380a6346c039946700aa038a087c0a91b3e346c02a8dd500a60114028810f069a337c649410f80a204b468d80551baa003c0298045002200ec66e92bd195103ee68d805500a60144328865d0a6662b4c588c4312a625542b295b12d7d02a627980a90ca203ec08785ab070e115414886291809043e08780fb015214dc0bf845506ae070c29d88a717fa2fb411f831b06650d5e1c38bfb06ad0e1e05480fb08aa562a1abc0fb02fe34a218dc0112b62146cc77410f82fa03ee18d80fb122e03ec087831b069a197c43a431b81f6566c3dc834701f50a466db8cb90a3636aa087c0fb030214dca2f8879187d03ee008803b021e0c6c07d8be1322214ec4538bed047e0ccca2083a918220d5c29c85ff17c630d4148812f0ebe31a4ab840fb815205dc08785ab0b4603ec31783fb28f2067207dc0fb015219442d586d109e61b6a18dc10f01f602a4008836b0b56168c355831b0c5e06040bc8be1070e16d45f389930f1a30ea2dac5a30b56043c05480fb0d560c6c3179467011202041eac4f108450e1e1a480fa863719442d58c04821f0c6c1a785332d1e043a18dc0fb17f60c6c299857d0bfe06040bc956b021e5a3c1c398d918fa35a4623438786360f5438187651952340c4788d1c81f703ecc888cd281f70e1c0c08be1002200ec65c8dbb18a232bc1d48c11244233d402580fa870f367cc6f9525042a34aa054c0a90b6a214c0be817f070e18a46434387870e21d6acd8c0290a7214c054959b10ea0d2c61f487590a602a4acd8d2a90a702a42da8387068e0d3466d80a9069a0d1c43a45b58152566c05485b510fa245c0b9817d10a6115464f8d39193632145fa4917ab3630fa43ec5b50152214c43c817d1a4121e61a68875ab36334a429c5332b46367a2dac0a92b3605fc2da87b9869634aa32fc569021d16d61a380a88a4f03841dd8a1a815313cc05443578a660ccc2b2856d145502a629384550cbe0d3c26d85270cbe05f40b980a906ae1e3462b8be1002200ecabe95ad0a76229c9de8bed047e321c2ff8291246a1d7c09b93011912214c5fc4357869e168c2d5862f2afa14ec4538d39277a08fc1ab8917026e362a1abc533009621e443e87b910e902a6299857d0152637c1ab40a9869e14cc2da817d0a6e55a40b985b32bc20eccad6898f122e04b462a81950151263e29b9569199e07f468149179f4e2f84008803b0dde4c0469c8bf531f231aa29dc01106d614ea32fc17f0a4f13cc08785270b4616ac62d862f1c52263c78280150305149e4c7834f2afa043c63f898f190e316c48b8183114e34e411f833309a2052436d84f70ca2197c32b8527001628c44fc93e71439245e0878c5f131e043cab18c7f069e56b436d8c5b1baa004401d836b0a660c6c48b848f295213c4005827719ba51e405b808d180e03ec64b8c0b1405301e61c8c412b02301a48bc177122e484263fc98f06a5317e1dd949698b7)) (q (ReplayFast.packedGroup 6 0x1cbca5c40f38a36436a033c74100ce3f2446287070e5e052406680b9033a06943c680ef02923f2468980f31de6123c24c90db0a76147422f90de8e833f2446287070e5e03343f8414185aa1c12033cfc9118a1c1c39787411f9203344628067109e0b340a08033060d213e383872f1f921fc69788ed28e835a44856472199b23cc20d2d0ad026a068a033d06f1f922314383872f019a068c7e488c50e161d2446490230066019c64181a503811c16094944a87330ecc7de855107311bfe28d90e28df705c4499415182a2261a1b9c0d1006a2a82019d79100650bee28c90de82a30fec86a4033a1aa42b410d803302a23f241099023007202040448085130241bc02581f31b4a431c624954d292a3c141ee83fd0bfe60c486f885b0bee563c73780cd05f6590c40a835906e614743ca90db0dde124c0948f3085f743948658d5b06b615dc3f88372834f05bc7c04151a1ca0ea486a8da5218d00ce8568fc91c0a03441099023007202040448085130241bc0d3821b21ca07cc86180331cde1c847988195031e438c7c080910a36436c42789b3025e3b4c22c90c713261bfc37d87410e4e59b417d817f21be1c140a8484f87520e94863884f219526ce068906f00964af2390c1f30102022404289810436084c811906f034e00e47e48e05218600cc73780d121ca04a416b89b321b6570c390811110fa11ce2398f810326438a4d9c12921863814068821b21ca02040448085130241bc10981f3136657f476949b3a04600e40258459218e0ea491386ef0e421cfc43e966d1f0205c417d49939c0a0244068959f2bd20bec0bf90de80670344837804b21ca023c12f95dd0e161d24a5d81d1059a0b5c2a08d5b1e6200cc86d84bf826e5f9a0a8cf8121c612fc0a8498f85c60b9c2c943bd877a34624c3c51d21bd24ce7be8ed2923b1c44b174919819a43546278e6e922f00bcab449158436259a47cc51b220123c61be840291bb17942b392412511229e27489b6912f0c2c631487d81d60b5c085487984ae643243ac0a1031121a6434832d065227a2434cb1f064e287a410c32d281109162e887032d360912379c69524711216193833b090913062f4852d07921a542e88225071a406c3d3882b09822372355c0cd0831061646d81848c0b177c7a94331866a024c0e786b70a020cc433284f325ca4afc4fc85a10b522d6448e81bd29fa2be473f832714be0184078892120690cc625785010ce24ac441f87e128860cd497283330b5253f43448af50ac21bcc73f947f14b9073e04981cf0662293c0b0833515f24b942d496ba866312bc3388501256220fc3f08ab4839f0cd433292bf155e140425794431561024e0e79891169a073c0498aab1ee22bc40ad833113e62d24b4f8b4481272d340e792bb15e2181442087f3166e1aac19d8a5901262082355cb4d166e140c0e786ab10432d244358b448d571b64bd5851522d5073e0e78b4d1696181441e86e70ef627ca302c15f166d073e5a58875039e2bc4a61883310621fcc3f086ab2ebe2cdc5a48b570bc618144108a5904fe27ca410c5612ebe2d24a3f88208d572aac4348a592d2a15843558b492d462d12355c6d717ee4bb43558fd12c9921d62e889f290d3096419b96850b86137c5a4981f1685073e5a5815b065e5ae495d831f254e195455589f30b6229642e8832d10d22d3443186d116862cdc27b81ce90d30cf4339975490a7137c92f48218ace2d1a3facca3255e3d7c766830525d91f6e25791968bab1754baf86d5052e5a0495798251c451ee62b38dc88f2f170c485478d85d640da3afc2a30ebd1d963bd832d28691d7e19494352c6d1c965ee8bde8e1b1c3467e47038ba21a8a35ac5e30fe919663bd93211ed5119e323865908cd1aae97682971ea11a2e2e785c9169d19d619d8a648cc717142e98a328cbf172c2e983328cbb028cb2a46579e7a3f547a24651886e5c92324c6751ecd0b4e6e58b18801f003c1694487801e121a31ac00f1f45037600780dc8c57003c31a461d801e18722dec00f1c8116d600794b681f3003c07c44d3801e134a2d9c00f1b01028600780a0891b003c24645ab801e51ca2d1c00f1265164e00787248ad7003caf64569801e4802227c00f089d151e007936e84cb003c13242f5801e0bd224bc00f092d150e00785bc8a77003c33145398ba2173c4fe45378bc2179c5e74535adf660fa299c5e70aca543a0b5d3af02d5145e3ed9770884b2ac420bc16115f110265df8ad502c22c721c8cb3324e22c1a1c3c6690bbe5e6a18dd47f09d90bce333868a85c3199c47c4291822e051a11fc3291bb108562f78d9a835b12b428b4163878a105a054c2a10151054e1dd8dec825b0384212410f81aa21a207dc66715cd03ce17080f281c7137472540af8b8a37aa022c0452ea502a619e8a1880c306b451140458b26325200ac2030a8d004e6aa8d3a8023138c410400f80220dac2998537002601cc02980551a36003cb5f8cb513120704abb400f8026013c03980a900220dac29b800f002a1474022840903820184c58815302de3942030cd1b00aa014c008853319a2511c29c8988808b0054009800f00de01d4054801106d616cc09680452b7a3a3a022c01300e201bc039807522dd00560098163002a11bcc58400f8026346c02a8051001e01bc0298075002231cc6c2810f0252) (q (ReplayFast.packedGroup 6 0x4afc2ec842a80a300743568665066a4afc8224023a3aa1ae2010d2d9108a1e043e584c8801b0084006801d00de01d401189a50852013e02a80530c46156a011c021001a0074037807500461b644dd84230042015402884f1129626542e4804f095a12bc4b5843710f6212c231868506d6236417e93ca809f15942e4866930f6544c344896b09be207421b89850dce4f8c9a089070656221a011c021001a00740378075085654fc36d4021801a1b5c1ab401f8ba20982006c01d00de01d401083d5001a007403780750852007c4a298af133e015402980512dfe59244688965070a423c7ad82d722a5007e00e806f00ea2bdc211400d803a01bc03a800d2c9210a2006c023003a003426f882e801b254c2e498af12aa24b42f4852d0d1e013c006805500a642748c68d71003e1034a9e88330ff2087c12d80ed113d008e01180511ed201548c6847908ea147c3e986e708de62bc00f402388de007403895ef00a2008c7b2851d1e29008e26f98af009e003400e806f00ea008c23b847b08ea36a421484230bea01cca5f8569043e105c1c2840d082223cc47d8988882f239449a85c91aed01ce4ba83851261008e02a84af231100864628985004226ec011801d09be01c403a807312d612ec588407380e601d420b85870b061834441441780aa014cb398d711349008e00e84f1004624921abc3570039008e03780752cb500864628985003a01bc03a8023004213d42114021804201cc44381c1132a06f4830402389ba1ab4492401d803a105c011804f001a400c852812903461cbc383871b22ba0b5ca4c95dc8b0b252c2c2884f1135161619d887f11c907d619d81f4882f01447b141f590fe23fa011c053212d007e02a93db231a254c97d8988803b07d434f96bd00e201bc00f801d0042008c0398075082e1b6cc5785850a22144c30c894112f611cc4ae461980e201d425d861909b6137c700856712e91866bdd88350dd218644aa90131259186625790192e0a24ea20bc1f52d7a213c36b869f09ee0154029804f00a2065c0a4815d02b6145420b86190952151414f86d30fce17ac376859704565a4c45d441780aa008475080fb1012105c26f87f09013014c48388bb11b263c419b90828fe323a446388091145105e8e993fb0fe223a420b88c6909f014c027977c8fe322ec92f88a283eb5af40fa884f10fe1fc2427c07100de014c027805100e601d44d686db315e16144cf85671d2242547b0915b05ae097c42747f191fe1b5c27b89bb02c223443f88873133e22d4962883d23b6216a462c15d2f61216e115833b26fa0524bd841f58db207d2392c98511d20cec45141f58daa0cd4a9f96bd00de014c00e80210046013c028807300ea13cc33292e503ea02dc0e08dc1031205745138515053a11bc9d8834f2c2a0b3439292031c923c94795885b1e7d21fe0ad97b090b73e846e8484f91a221cc45a482f99fe253a2e0c5c11c71202e2f68ff68fe3015402987ef8be659f23f3c32910fd1a9e96786a68fab13ec91d4777895e13e42178ab51a4e24da3a0c56709d91c860d690d721b214647e047058cf21bfe26f8fea8dd72cc41938a3084c3530c9d08ab483430a9419b822b0bca1f9c2b39289039a05243bb87ef02121bac13081a08df717d42b444a78bc64d5a12ec5cf0bda1a3c271850326f620cc41587ad0f6a47248e89357252e1ae4446825d0c6e5dfa239c4df1c79105e15286731e510dfe2ef973f24d10ad627e87c9108225bc26341f5aa020dfa0d3c41716c9054621b84a6821f0cd476a41018f922104405406781662f42006c067001a39f2033c0671cb503ce7a7810080cf019c0798e850586391422e84591d32147474a40f380a6399c0fa803900a2393409480551d1215541d080f31b8636f4121882f0dde0b0c1f293011c8a3a64acf81731c9d03ce1618e4502de5ec2006ce5b001a39cc0298e6700a239341a38e81021e006a006c02100e600340e08e5e801b00340288e4d02560b0415e8e451cfa05ec0b8817f1cb6370c7278e991e3e35d4a32871d09ba3632006c05300a2399c0fc8e4d025601547448c271856155423a847908f611dc74a80f31c8a116422a8e851d320e849a68e5f056a0af49848e7d0faa05ec6e1800d1b7a1492079c2c100cf4d3472f40338312117c0c1401b9f92019c737801b21b600cc0d38f808067019c73790d51f92054470280d100664c0400d90db01e63cc409480eb059e0f7446190cb05f7605cae6415180ce39bca3c801b21b605447e441a783261bfa019c0f31e623f2438e803305f61ff46ba81a71da50bee38e90c301e63cc417d82d720de00cc00d90db00ce39bc68984752196563c135826d21aa0bd446142fb8036436c7e480f31e6204a40338e6f0e0a11cc08840339f923814068873101e61c8200dd0d51f9203cc798812900ce39bc0198c4f0286051476990ad218635ec00d40f380ce39bc01980f31da604ec17d8c4f21a90bee0338e6f032a1d0487140f380ce39bc0ca90e31f920bec0798fc9006604fc48c42fb85f64bc47e442fb9f92019c737818f138e3e02033c0671f021bec798819121c63f241a9817905f51bee7e480671f02033437d83528f1b039cb46474181e63f2224cc7292bed06962378d9080cf019c0a480b92186065c12f906f29520d52033cfc9118a019c79881290e0e) (ReplayFast.packedGroup 6 0x2469e8d1508ae33840fc88531a6211743778d3e90a70b34298852d08ae33840e987470f2a002469e852f0a563332377c51d1939115e0048d3d05ca3454295852f05d20bac5eb8457089e34c41d383750d0e352c3ca8731027601a464e86ef0192068a377c3bd1a6d115e1728c3d10f63452224c4931a6a01340348857074a587a21dc0d51a6e33e4105c20b088500264298c3d059a2f5c298852d193a002422b8451089216ac69f8d150dde0b04661843b03a6219c67098051a9510ee3a387112bbe32040c885191a890026698800910a630f468a843b0c8a1934177887ba442216e1608cc2887734c421d86ef059a2f5c298852d10b604fc297852b0e8e1e543aa83751a6a0ea424990851a951bbe0fc81ff19c24884661443b827e002468a843b03e6080c67c84431a6d10ee244843b193a214c61e803700d214bc295887b06ea1e543cd87192bbe5a346408005031e1bbc0668c1490f70e8469b960f1a69002664e8853187a0b34298852f0a5a14ac1728d2d19c221ec0e987470e921c443ca870b2bbe5a341ba8c81001201940c795dd182921ee0fb887399f20d346a74867859a2f5c298852d08ae11242d58d15040e216e0e98ce105d20bac29d48578a5e14b423784931a6a0e941c5485390a6216c64e485390a634545eb81f910ae338242dc2cd00d22f5c298852f0a5a14ac22c8d3110ae33840e987470e8a1e54397837500ca068a42bc2e905d6164a429cbd7131d01a65eb8c9d025e04dc09a8129187a34f468a8c61131e32740948c61025e30f407781371a7a01a4297852d0a56236ca9a846f08b234d4ae78d30909f17b4281841890971784bfc482f8a064ee21f4d3b124463eca0d9c3c50bc617143d687b50fe61fe41f4935703665b5240cc4af22a91ad62b681bd0a7905ae0b4816a879b5b54401869307921ad21e5c3cb079a1b72371c6e32b4101be0378e8a8feb047423b45d589fa00722cdc5d50daa20642ea86d7105e166cb958b128b37138c3fa98550cf6166a3fac82f2e562c3457f937b24a21fd2417c5d50dae19ac2e784af26f6138c4049513106a2c1c2b386e909da5ca428f480f895e4ee22eac3dd105e4dfc288880f25c213b49bf85110baa108442585670afa468a425cb071a022c72407c82f101e2c7c5808809895e2022407c82f319e203a417d377105e624458a482f84964ddc9bf92e109ee13b42888b0d26f620ac94d84e307ba00841e388350dd220cc3da85cf0d1e2bfcc4085e92dee12d42918419012e643240cccff163e203cb958b14901f2c2426e8e3c8fd71fac2bf480989fe4ee23fdc6d725d91f4e3fd8a4b0fa633fc52a47fb8fa629542728a49095e62445298a4d09be13e496791d68fa7139452484af0a021f4c525952114a6293c3fd8a508fa720243e98a50901313945248501095e1feea218a4c8fa75eac3e98a528fe3137c35244e58fe22954272989114a51fc62728a5309e6139452986b3148e29443fd815e89cb1fc452885c309ca292c26f86a1106620ac3f991c91156295452387f589be383c809900116ad13963f88a510fea291427293832ed213dc52a8a472f321fee42087f310d629323fac7f114a24dec271882b087e47242768a4702be59ec52a47f18fa629543f3c67d2c591f4e3e9883d0dce1dec4df47d382be291a141c42f0a0e2fa2140c6452c7102be2f280af0a3e148c1418281096a12cc95e4201840235b2263c639098d0f6e1ed85428f8b086c01e405580aa3f3a3c1c5ed004508a604b822b045261023c0c15d101d1c9627a92ec848b0cac11282448db317cc2bd81dd27f11b4e7018fc501a63792367c3ab23051abe09f84428d5b0c9c380469f89be402a006c00d114d17ee00685fa8c3300343fa416b801a05aa293c00d0a4d183600690308bb300347714587801a4f622c2c00d1d2d03c600680f08ab7003476644f5801a3bba269c00d1c6d132600686ae89530034b5a447b801a251a0dfc00d037d11e600684d280ef003403b4477801a25da231c00d24d91186006886688870034489442b801a1b3a214c00d269504660068118882f003461b4411801a3092206c00d08850f460068c0e86af003450d4331801a1182188c00d136d0b5e00689ae84b700344cb41f5801a2632076c00d07a1022e006898a80eb003440c4073801a484a018c00d006101c6006808a80df147472b405591f24412028d1590a364552027c4df1fcd0086ab384cb078e024a00ec5e117e50036462800d00420074333805112ca1adc4a784fd09be4fec0a485152a59007646284af001a1404338801d0a3e008c3e985950bde178493787fb1146213c4bd401d81da12bc0068501004201c400e95ef00de01d42148021001a1adc00e80550a2a46a48c3804f00e503b6257800d0a020084038801d2bde1adc26f84dd00a60d5c4a285150a0a46a4027899e80a70cd4a80833080430084b5e4051803a01bc03a80ec80430074037807508520144bd8814909ee003435b81f502ba096c2c2815b1262239402984df0041096e00685ed2f6201440fa814909ee1adc427815b04b61c941e484df084d096e0069297107a49bc8ed805310a623a2029c84f001a0c4402991e510ad014e029829f0c7612a43e287f083eb052427b800d128a05740ad897f109e23fc1e488b503ea1e0c5a040518db20142076c665066a)))) (q (q (ReplayFast.packedGroup 6 0x6540c88f891fc639f404a80c91dc204bc042912110f242ec293913c810b06447c48e7d027e021489040d785ca59c2064c1911f1204fc6a98195224239f42b58085812a3f8c8788135321a21e412f90bb227a082c840406b81ae021477080371fc6032408b806a81af035c09e80851dc2123c8a1849d22660e8c0268fe3019244f428e80df229210ac1fd8177229a3e2407480f300360814c1740f3827a037c215914d1dc23b44100903c81af04f40428ee1091e450c24e9133074601347f18137019206440ca8f89224239f478f80e910f244f485d81d305ae44a48a680f30ae235b2042c10b1fc60324247914301ae021409b8191032a04847c491211cfa44f478f8879217603847e8858682173f8c2479143019705f406540d7807644a422e80cb8a3a4522064c0cd032a39f2042c13b00d743c42479143093a44cc1d1804d1fc604dc62c913d21760b5c95e8207229901a606a8c588013033473e9479019a39f404d80d5217644f40648d5307de0ff4004404786b60e841b84043ace6157446d400984ca031a000c00118c2011c61e80e7001234f403580430e3a00046308047123a30f2004c0471a6e01a460a8111001234c43258de080d314bc298800118c2011c61e80e7021601240888beb011e1b7c38e87090dba04b469a8d3700d202143fe95a519fa0e0c166824b0b3e072467094d71986035c0ff8cf90a4e3452042c00118c2011c61e80e7021601240888beb011e032c042412d801234c41b18d372bca35142288d3f0a323272088c0091a62369469b40478012011c698410b801234c401b8c3d008f327422c8d3d08ba011a042c5310a5e4e2a035c0091a620004630846f08ea07ea004c06b1a7a14ac2978009199901ae0358c3d1a6e0eec0008c61010a34540a28d6a810b01ac61e800900023184297852b06ea1d54acb9469075234d416682d508de352c8ff8ce080d70024297852b00d6352c1d4837480d70024297852b06ea01ac1d08d371a6a021460a80db18ee353a042c14305ae33e41df800118c202142148d191a2a152467040858a6214b406f8beb010a338412a870d03a1021606f8beb0002318403485512c221804017846f2c263ef4166824b0d960442004c7990f261e543a687070e623274004839f00d601941d383a9074234f469b8d4b1a6a021467c92f1187a042c06d80df182a2fac67e824b04aa3384b08802f1f79042e0008c610a6214b40a184291a323454c558ce0810b00241d48d4b1a6e0e9c69e879b0e320004630806905ae050ca3b8c3c801332743c9871b000231840048d3d021630f40a1812d01aa10ec0428cf91a6e3384640852702823452096cc9d0f2a1cc40008cd918c1042e3cd871900023184034947681af080c1028d152d16352a004cc9d0f361c640008c6100121e3461e408581a205bc5f5400980761e4c3cd8c9d0012320464e8173008f147469f40098e360004630804900d214c42978d7501d611bc23a810b0dba34d4166808d012a024460a8beb01ae031c696887d19c2099c8ff8cf91a960354102806c80030004698803b0a6214bc64e8085187a00246a28195032230546408047019a025407486dd1c4900260048c9d0a3634dc69e80bb877633b2004cc9d000234c4004852f0a5a14ac237811d0176351428d8d3d2a6a34d41d095ce8177021461e80011a6201a42958191093a320469a80e901e502160008d31001214bc296852b11b611bc0428d45091e127469e8d35074e573a042cc9d0a36146469e84551a7d000669b8c9d000234f41da8ced000234f42478d450a32114469f4001876a02140008037006a30f45f5813b01be01c2000c0011a960eac0968cf9040a327417380ba800332740968cf900122f5c0ea800119c206c469a82e305ce07f4c028cc285c700e4171891719850b9e02680d5001201a4297852d244e1b9439a879d071611bc46d92f118790b8e01a903317d506c61b1854d294a06c2000c1f7000107561718c9c8363584c2a881b12d12150a042c12d19f23274040808503e607546a583bd19c20004171c3a3017734d41b1946f017507560f983ab0002338410686871a29000606a8069000230540ca80bb8a363512000c04b0a6214b412a81d10e8a1d24372870b000202ea096cc9d1a6e074c68a800903aa236c61e812d1a7a1abc108885a825b04b469b41d59a6e074c68a83b503aa34f4096c51d1a7e353c1f9812c83ab038409f86af05ae3b140f982111a9633840ea8cc283a7085c0e941fba77634d20eac0390a5a215c22484d70f45002622b8ce10dde04f400481fb03ee352c67c82d71a6d074e1da80e100790026377800904260b34298852d08ae33840e987450e5e0b8c61e81d51a6234dc1da803d193a037c9f58bea80130b34298852d08ae33840e987470e7e075469886ef027a002469e852b1986224c17383ab1a6e352c16b821b19f2596411e8bea85cf0b34298852d08ae33840e987470e7e14ac66188930dde0b8c3a787cf0e9a30f401b81d51a6204f402580690de203242318d4b0aee0a1c43942e383aa34c437782e705c62f5c22741d58dde34b409e845719c2002469e82cd0a6214bc296852b074e214c0fd81f71a9633e41ba87990f261d343ce81d504be305442383b31a6a0e2c23881951a891bbe68a86ef187a0b0466180091a7a1a1ca738d4a8ddf) (q (ReplayFast.packedGroup 6 0xf7450b866b095e01f4117812d2f3e2884412842d06d61ac476a84e70dd211ac27b89212bb247bc0b7941b18410fbe0b684cd31220cd41fe84f3031708942b682a3064e3dac1f7978f0fca052407f8759031602ac12443fd93e22ca42b681bd0a7a178c58543a7844a0a8c19383ef062a2e143bf83c50bc60e9a0b6ca4f31220fcc2668b33066a4b9427982a31466198c5e598b90b420894193816d177e3b54200814901fe232a0b6cbcb0a5628cc19398b9054613740b690391756339ca9183fd248a2baa200c66508723b54235814906d60c54b1d853e87fb28cc19398b917961df417e8337204a018454a43f78ee60b721f9d8912a7e2d7426683f3312254fc57e43f3866a5404c4883f3149e2d921f9d891066a15b44fe84f305460fbc1938149297a5e3a1f7c2a31ed60894193978487cb15842b3831a8777307c42092c4874f0c9c00097fe87434e1427c87c2870705844ec4363863e05a42d8823506ee048a008c01107062b7a008c01107422b1c1b187e715b90e861c18adf074200460088ae087430d8c56e86d707420e9c29692e115b50e862178ad10c8210b41c18adf0bd60ccc25783a1001a13a454f93b90656089455791e90dd90e9e335838315be0e9c54f85eb1aed0e9e1b18add0dae0cbc199832d00110e8627f8aba87070d8c5278adc86c70d8c57083830daa2b7c55d83a111222b6c80984e309be2abc2228ad087430d8c5708abb07061b5456f85110a262b443cb8ac687070d8c57096e915764b8456384ff15b60e0c2888ad10792102a1c1c36315c25ba45638abb09fe018c25791a886c70e0c1b18a9f0bc20ccc5f78225064e0cd4087800115a23284420953f18f62aba1c1c01115bd0d8e00884cd15bd043e0ae810e80232aec0088ad106b717ac93a40119576004454f835b16462aba1adc4e3260a1044563401186b60044557435b95762c8c568835986523242008cabb0022097219fd3b101e10a3603989908467034c147420b84161404a2b40778b7608d41198076819f033c14693152b690bee21b85a2856b0f1c26e972105690bc6418883f279d0b9e2ff807e85c750847e842d582b60622159c2fd15ad06ae17e8ad88283175c1db83bf080103de22a82b306961b5c13282d5253e0a6c14b82990286311422181f5073e0edc1df82b306960d3430986d70c3e099493f80f7028206ac921856902de3ad20a0c1410d36057443a41418d660b8c0a083f70a2a283c89c41419cd6408449e913702820b9c7fe81351b890b9e692910d01423b0a171d31905ae44da07bc0f7032d0b5ec6998cd16cd0b560a188db1a3e03ce07981968567050c14c844303ea0efc77482b308965fea159c2650532050c22182b30a2a3972159c14303ea5d7cb7488db032e05c47e8835084cb12e425b81f480a301447f4425584b60d3a10bc21716f213e45b7421789fe13ec5cb420b950613e453c42018db60022037c06f1d19025604a8137321907fe41a84f919c507ee2e88c1883ef057c926886a83ab157cb06855883a700fc75641d1809a012c84741c999ee3a9a0ddc69512f906c62788cbc824f1cf409341118bda04420d2c3a30d9d03d6156802b01ea0bc20a0c6b719a904b634a87328253119c5e14127ab1e0aca088c5e71f59042e329848281f31a7407c40f7b05203ce0ae851481cf2bec3808a6081bf037c196832913a1038619689d881bf277c1938aa4813f027c38940d7952e0cb44e740cb81ee30b2064d0f922c61a1c8b640858c9a2f92035ca2d13de51fc7ce40498bca177c547403b8cce0ceca1c974e8033613436d4009810a01ac7a480091dc2039c09395fb1fc5002606480cb2286050c22c9129227a00241d483a1229a228489940098196450c0a180191fc644f406f83bb00e207cc22c912900760324004806b1e9204a4024806d0f36035c1ee804706e244cc1ac95e481af032c8a1913d0776553400c40cb8032032c7f1401980d63d247f181291c360344079845508ba450c89483a7227a042c7c480eb0222035c00c82fb2265006600d9675003208140fb914d0aa2420200cc06b00323d2206bc11101e6115489e914308ba44a41d38fe31c3603440358f490252012407080d708ea44cc1d7953d072a161c211914d06b243c41ee82071f75035e70d810b1f12035c7f141119c36042c7c48fe300d63d2406881290349042e0b980f39fc64524079851d228503ce06484592252452470d83e503123f8c068806b1e9204a40c991b31cf9035e068806b1b9a3d22064c0c91fc502160048fe280d7035c7f18085228601ac28d914a810b44f47f1810b01e60212085cfe300d6452c0978ee108aa042a042c111092644cc0268489092a11bc0428fe300d6452c6a985192292115422884531dc244a4776853b067e1e7c3ce86e503e606ec9e0903c8223124c8998fe300d6452c1d0912908a2042e28c9148801303440048e1a810b021406bcfe300d6452c28d913d0176450a042c12101ae3b847f1806b2296146428d913d2292450c1dd8f05010a386c73e818f1bc2368c7c440f39aa6035406880cd2176386c73e94792b1e0fbc1fe826481af3f8c03580c9a296146428d914908aa450a042c06b2296103cb0c913280d73f8c0358085228644f41a881911f1244840ca81371cfa025443c90bb042e038401e990d0496097c06b9080810b) (ReplayFast.packedGroup 6 0x37a375c0230dd51e7601188688f37008cc2e4537804614da3ccc02319191e4e0118dfc8f1b008cc41477f80463e7a3bec0231f511d660118fca8393008c0e440e5804603923aac02330310fe601183f885af008c16b474f804630223a6c02317891d2601196dc8e8f008c6f8474580464c623a1c02330551cfe01193c28e67008ca29471d80464d6238dc02326a51c66011935e8e27008c9a7470d80464d6a385c02326a91b6e01186da8e13008c4ce46fb804626e237bc023134d1bc60118bcc8ddf008c4da46ed804622ca372c02315c91b7e0118aa48dbb008c56b46d580462b32367c02315011b2e0118a8e8d67008c53b46b18046258a357c02312bd1a3e0118b088ccb008c5b8466380462c52325c02311f918fe0118b1e8c1f008c5cc45db80462ee22e5c023148117060118ac08b7b008c57645a380462e222cfc02314d915f60118a968aef008c5d3456b80462eb22b1c0231669157e0118bd28abb008c5d4455180462ba22a6c023179115260118b8c8a87008c549453f80462e4229ec02316cd14c60118bd48a13008c51a44f380462cc2273c02316f513960118bc089af008c5de44cd80462f3a261c023135512c60118b3e892b008c5b1448f80462982244c02316a5120e0118ab288fb008c57d447580462d82239c02313f511c601189cc88cf008c50f44638046285222bc0231411112e01189ee8893008c516443b804628c2214c0230bb510960118bb28823008c544440980462e0a200c02316b50f3e0118ba08757008c59343a38a3642421adc3ab1cd90a164b0939d069d097612e828504ba1f9c1af425d84ba275c1ad97e913b10d6e4f089d500460d6c4ef425d804627844ef83a304ba27821d1d52113b10d7e1af8285850a27721afc3a306be27621d1c02313ae277c23989d486bf008c4eb89df06be274c40489d486bf008c37d821f13be17ac01191bf0292277ca5f823f13a109764ea802313be2c8c12e89d2850b275401189df050a138c26f89d316462762142c02313be216442e81f72e5e275c04c850d13b1026626f97bb10661fcc3da85c309f6545c414863d114901b63f087f30fda174411286ed0d1e177c33485670c0a58fca0783872e021a244d48285050e0d7c04c9801074604e41e7806c847708ec82043f3837a319a1f7cfbf21a2146c86643e9895e19ac3df8823201211f21f2c21127810f2e0e684ec86c304fc2da42df82ba580a0e5c5ef044206f42e6852b0d220a84339833d0d82210441f8845264631ec3fc877313423194a0c91c506c20b7c21a83a906e21e4c1e581cb0ded0eee2fd8514874f19bc2b1934925610e3619c968723ba1f621c1c42f0cd614b49db84ee867f04842fd83e8863715842b2831a866b3f3c3079102856b53cca0c428d870627a20f1d7dd29d2078c60d406782b20314033424f8a120eea107c633076615441078eea83ef170c35088350dd220cc3f984ff2daa5d04c248523040a0eac25897f2839f0cb41978008831b1194aa8818c8317616c5ea41658b361f4a0a8ce611ce904660b8948c821f026c136826b0b79014e0a290848047133419a953f09e6014c3a18119021e13f40118af90b822bd2011c0530232043c27e81cf02ca0464333810f09fa13740b783c7039e014c3a184bd0d6e2c944f685cb037a3f843e9866525ca1684030905d0a2a1a140908151095a008a029c7430232043c27e81cf0cce1994a8084f300a60a8c19383330a5617044fc84dd3086284c342812102a212b44b98a0680a7062c08c810f09e654043a181cf0cce0a8c1b781f709e654043328743021e04641278b5900a610dc743815f1679093e26e92d483ef00044e589f9051a1374c219147142617ec2be418b800213cc332810f0232199c34885e11156210441f883d26461f848ed82a3261210b40c594cb0665062e11298010629043e3a18119021e540497284f30b4216fc0c58b1d13d20e9c58c418b856a062c19981f71401062e2f08691031608941938b4f0002093c5ba42b58cce28745d88327037a0dbc53f8061084240d2146c56128fe5cc20b2c1190cce1784958884126461fcc14683332a022bd40b294dd04fe0f943e9428d823215b47b594dd2a02278a0e7c10f2a7e0cd426681190cce199497284f3271a4afc2d085a90b7e0fbc14681cf086e10944558841107e4c8c3f094cb071a2bd2146c4fd0cce1adc1e384dd056a0cfc1f9863d080205844f68b25037a3f8417e84e529920184571902b069a5f647e88f3905191006551801113ba39fc1938f73037a018481c43f389fa199c34893810f8e1f2c42198130d721644a0b8abe867f13f433386b701e212b419f842f19950cfe565816116250ad626e84fd0d6e0ad4b84836b095a0cfa1f7c6670d6e1a442048ea313ee0b4c295856d29ba201c3c787e110250e9e2b681bd0bc214f2011c0230bc25f1a1c6c1610021093e1e291cd02bd05be31e863f008905b611282a30a56199c348838d0f4e1fe42619254823313341f9989102da0cd41fe92e50b4e13cc08c8333064e17fc1ee8421074e44dc0a484dd2c062ed208cc3f302da1334c48833507fa4b942d485a109e619941f7816f086e282c2f1886b049e48b440389cf06d61e3c3f093b129965a8c25b866913c228bc0f3811882df62441f7816d0ada14ac1f984cd066a0ff427986650bfe))) (q (ReplayFast.packedGroup 6 0x170c2e3850880ff06f4122403587961f4a015c34b2dd200ac3f580250a221c64baf92e1064a00d41af807f0dbe170436e82a30daa0e0c372407f8ba21c0c419932300fe5dc4008407f957a2b2460c8ad2806b0d2cb74802b25c20d1c3fd975f23ea009401a82fd25c247d404f819511b639cc7eb90791f0e43e40f6825f321100d60c8809e80570d2cb74808900fe4b841a380bb049647cc1498295006a021c076802b076a0322015c2cd25c2239c884915d02f205fc16881971f2a04c40919003321200ac0f58e6681db62cc17e9108806b0d2c97096e900fe022405d824b068e54ec1ad91e107360494729803519da050c65940358aaa239c884817903023e547179003321200d4c1082071d3902ee166834b0aaa0d1c6b18cef23ea1f1c19884bb2a760e6c0bf8181034a44248ae81311c5e0b4480180353042081c8504089869601fc2aa80250a225ba4970834704f60c9404481af282204546778331097654ec1cd81a50f8e44240bf818120063bec2c0825103e6228c79d408984ba03b404486d50b821b9468086dc8113171c381860510665cd455e407f804a14441a596e925c21adc1a3819510a206bc03f824b23e617f4062809f01120974a9d835b23c2049405d806301db154456585d10fc902264288325013e09740448063157e154456581fb15a90226adc80890193194c322957b1cd102ee80880c9068a1e14397921b10f61f72044c69906f20df421483da80ff0d2c1a38025032a5ba442880d925c2563c6b18cef2b820a74423953b036a07cc25d8c2f034a1f7445a9010804b0d2c00986cd2a564dfcaf898291156358c06c98268027004c0128075852e60a2012c0250026066c0cf834b02f238b472e40258026066c1a58074802704341a58013004a01d60bc8eac804b02ec0bc8e5c802704341a5819d002604fc514807f052e18543108db90a8d004e0ce810d0026048c01580251e3a0674086834b068e01d4044839f088606040fc909f009603b203ac0d906960d1c1b24013833a054c06c810d06960d1c03a802f004e0aac428801305de06dc32984d904220d961ad80c684230674086885106960d1c044839f088606041ce8a0f03a203b20dbc5bb0556009c017819d10a2004c0db91b7042207446af8443073e060407681f989aa283a076d111201e427c71d813503f222d203ac11b033a054c086834b068e01d42d385b70b5e03b405385b30a8e1084018829304b60fd4514836528f20e7c50790852222403c71d81c11e7607441b94075821a0d2c03a84bb109501d60ce810d06960d1c044839f19de099c0628075141e4444807909f088604d402581f9030238ec45ac0353041054e26a810d24fe0a641a5834702a6110c0bf8d611bfd110e75684431cb9054e5079062821b0d2c45d817902fe066c08b810d03ea054c1328a28821b22ec0bc819b022e06740bf834b068e13c4086825b084222d2086c0d91e02043414e48bb86963ab4132984b1cb922d625b8a289167063c26a48abadd254acaf88d631a3d229e59084df0ac5228e33f8d669143118c19489e6913f198c1938462913713b419384488a6b13b45838b1d0a6a2c4a44ac6830aad224ea1991d0911f0cac70448598862618442c4887afa221045c342ad8b8631e444a4279a96a5accb6081e7055a08c413c47f1906e1fc2441d7cb0b0921fe26f86e70d4121f64e789c108e232444e2487b8302239a099d0031ec604cc6e095fd1df521e63a2816101bd06e617f81b9267d21d608396fc8487090c784487383fe1a92434c2f906a1219ea84937a8627223c41e8329289a4b4c189485d89fa1404307485b8c7a18e493d4859837a1e3c3b59419238a502416582070752399242bc5ff0db511660b58029275e05a40ad96b905aa061c18f864d2db2490c22c858490a7056cbba82d4909754ec5144813865e24ba3f5c2c52c591aee115833b0bde1aea260c2a5065613021adc25b06a906961ad81a523291f9656a890b157d1f1e6778d63097654ec47343f785421dec3b2883128d20fda3cbc7eb31351a7e1e483c50912607c29e400f8b52169c2d2947f001e5b0223ec69f15fa11f4333879710261f943e3951c904b184c2a347e58d3e2bf427b87e50126142c57747e58fca2a64bb98af30d3e2bf423e86670f2e209440986b9108b20f4414c6e70fe1204e34f881315f9209634f84fd15f9204e2f68aee8ffb13f426f899a8fcb2bbc3cb847d0d3e2bf43398c4b0f8f172457a47979db211f234fc69f15e61434049869f15e61444257952b01262bbc27f8af90842018c8c9469f88fa1e5c049842f15de137c3ea87cb106a4f6c57a44ef89be10bc3ea87c70f7a1a7ca2a84ef20011e5e289952b08fa2be457787e50f2e024a3f2c47d2e5602643e94377af9a5f3c0f1411f89ca0cb4510402d805a009408f8c2885530abc953831f063a16c411a82b105520dda03bc077063d1f6650e84df08750efe5538b0b077e15b459443bf8bc6158c2e1950b2d290d861c98ec683331a740ad8361033105161df814500e11f3e27982a50aa11f0e9ed97bb173d1efe26b84950aba152443684cc8f4f144428780f08f471a6c28786348317184c30f80dc8047008c0c542b380460aca100c0230401006601180188093008c024479f8046212a06bc02301ad01ae011806a81cf008c07340df8046) (q (ReplayFast.packedGroup 6 0x1cc4393878526023c8c1a282cf015a152c2e98dbf127249c43844025851601348a890f71e5e259c8b0868722d1004e1458013031e563c013802f203e2244a6b800300ae01640d18731260200946eb8f8b1eea02b4098823d055e3c747bf402580ae01640d1873126021cbc39380050006053c18481311c42410c1218ca5223a00948604013804e563c145818f005e016402681210026570410495b71f1a389c82690c924361bf46524013805e077c14582eb05ca0ba4013958f000e000c02b805900ba01340098d831c4e486c39893010f2a02b46b3904d028606f4227837522e1004e1458121005e0e642a980130052020c06d839506ce0a2c090827705160b941aa88910db60a2c17282eb05d218bc2d292210a763ac422f815280530a2c090802f05ca004c1a7839903be04547978071075e3ac4910817f02a5004e448811505ca036476283af00260d4434b872d1bc61b6a013c28b005e01347fc81af01b2031c01480271e3a0484b078ffe835f00bc0268ff91fde563c6f28fc5035e1ecca6b88911f5608f442a8885067a09720d7c28b1f8a00bc0268ff91fde563c6f282e502420d3cae0832503be22440f2832f035e1bb444e88991172215433885ed048254720d7cfc5035e221411e81c11f5506be7e2833b10c208f49108faa805f012c7db804b005e563c6fc804d211a0a2c02b8059031e3dec0d1873126020b3c1ee88c3212500be026804b211a06bc9dd828b210e3edc0c78f7b027e0c2c83f802520d600bc06496190d061802017c04b04960a2c0c78f7b210e3edc09f830b20fe01640db9075035e0134846805b0a5206e4b06802f038655a480a41c3847a0b046fc817b1d9506e684997db2ce906de0258349213d06be1458117036e096c0d741b78096013484683af212506be145804b031e3dec125805b20d606bc138822d036e37e4c8a823d038640520dbc04b009a423414584932132421c7db818f1ef604fc28e830b2136060483f41af80960a2c026908d092642647db818f1ef6030c2fb81af1bf251e428e909b07f6424a0d7c04d0096423402c921b0e624c0416783dd242e424a0a9c05502a60b0482941539dfa1a1c7814143a1fe3bc4160904c827f015c02c8499243104c64458131117a0cec46b413191160cf419b890481bb03742c5412382b60cbc18f82350b7611ecb5c86610caa19343f5967f021606740cb8123093a045c1b484f108ba0de40c1967903ea629a091c5150f46236c275834f2db2060a085c909018d03b62f586a080ff1bc40de850880bf5024008402b8bca1b54231827f2b1a0f3a00ec02b0cce017c00e8297004a13dc13d832500fe03b4112978b0cce0a5c27b810b0e7e1ae2085c29704f621043ab935d082103b6380847080ff01fc07685eb259903b633389c10bd6312a03fc6670ba2312c41c807f14cd017e197802b003a0094192805e81131ea41e4884123b20eaa02fc2970fa617bc27b86670d7221043ab805f052e1f4c2f784f70cce03b2035cf571079017e14b87d304f6112c110935d075500ae197805f003a0a5c015802509ee09ec1928f55106620c43ab8089014201ac50b83330cd612bc1518cc70dfe10b451093df277227f2035c32504f600ac00e829700be3d54419875701420224151807f174619ac37f8bb500d620245918b5c814327c459496a70fa50226015801d052e017c012827b064a027c4f880890fa5027e7aa88330bd60284115850f00d6628c04f40a1939e01fc545409f944201fc5da406b80d6282a044c4f70a1e2c2c59088a71c31017e00e82970056009413d83250a120cbc2b180890d2a15f411084af00bd0226015801d065e158c14b829b004a13dc1a58325013e042c09180890afa14fc2f8815d0d3619ac15186950a12088437786fb04f62c8cb01853d0d3e169c2d785d32f3a02842a381b90e72208c6de92dd23ce21dc95e83a52a09048e29586f08217158c34a8509052e15f4110827b00bf15ac287853f09ca17c41e4805f0de102ee3428d16813f00ac1a59007013e09942b5409f8696401c14d808916461f7c8014089805611bc28a8024803b00ac012834b04f60c9400e809f011202ec19785090ac6089415181b90a7e1bbc37d84f7064a5b544038805101a1f843a986e92d6e042c2b5866b095e479c34685250ae60c02085d6d5100a49bc01f850f09ca0f3431e8da9196e14743ea40bb803a027c192988f10661fcc015808904f65b54505832f07fa01ae03f8b84803b009427b8347064a0074035810b0176152495d8121248a25443d484f3053e214421d883d2dde065a085c32f004a01ac2878667005613dc192812302163244583410b82c2199c0858ae30246137c648803b157e04962fd8a6a82472de450e810d8ba2312a085d2c50bce20f4a8e88291f8d01ae035832f064a009427b802b02162b8c3338f55106220ac3f091c90f521ae45b78b070bde479c0b08ff514d5042e333810c80d700ac01284f70176157421d832f09e639fc1fc85150a924964420883f0f6a1f848f3856128fe13342bf810b27be125200ec02509ee09ec192832f024a04c409186670ace00742e3844b00d65e2c23841318bc2170cb4941258ac213dc13d8123af321824420410d8bce03b62f5951c81771544192832f08760e34279409f805609ec298832f14662cccc5c82448113) (ReplayFast.packedGroup 6 0x1efc046866501261acc2bb86630c1e1714115837e811b1084257878d232501d6162939a80e718fc367879d06dd017695d812280b71cfc360404587ce062201ec01d008a00f4132829700ea016c0fa958f00ba041c709405d85320a6c039818280b7011414b803d053601d4132843708de5f5404780c7011a016c1a68fd1059a151439e8f95227a45747b1889701d61cac38f811280b7011403a803d011e56e418f82972b1e066c93f97d50fce099414c827b06a254bc6f18f370c2618942a3864f00b63ecc26d83ad00ba3872047c075007a0a5c09081951fa20d446f18613011e1a742a3408f9fa254bc01e87e704ca04fa03ac045007a1f9c132829704f6065c0ce8117024212740fa8fd12faa0d44a97862507820df41bc816b00b6136c22e81830316357402ec4f7039226f49fe80fb106620ac3ab91c914d21d1404f80a080b73afc0948f0c808b0a5c14d974505360a6401e8265008a016c1a6807500ba1274473817302ee04ca03ac6270c4218541d7987700e613c4582838880bb28a475686270c4218541d784f130ed016e01e97e92a5e011401e8265052e0a6414d805d093612740ad805b1d7e01d408381f52faa3bd41f0808e80eb11940a3902680b70d44312952f029200f43f38265052e0a6414d84db02e613c40a381f5073e5f5493f83e100b50176a97803d0fce099414b815b1d6e04c2022c03d0fce0114a9786290c2a1884313826505320a6c21b8f270a8a19147e8987700e650fa022c03d04ca10dc14b8299008a017403a834d02b6041c0b981f51d7e5f542a2819103de023e79a80de80eb05cc473405d807a099421b8f27008a00f413286850d02127ca468177071213440ad829b02ee136c14c8297029204cc1a68625038a069402dc09d0f3a21e47d780f4808b00f41328437052e485425086852d7204c201ec299053600f404780cb01e601d46838ced076e49fc03b80ad02ba063c07b80451322016c1a6805c808b06445078ced076e217c0a484db088e114c0bb80d90b560adc5aa87450f3a199c405804527f610bc33240ad807a0a6404780ad030e13a40098eb4815b00f414b8455028203da03bc15b02d201da03ac03d052e02b422a80f700ea064c0a0d58f031102b601e80f3052e0a6c0568141069a0d5c02d89912e8a004a0a0c141015a0a5c1a88de30cb620920a0c03d0532585402ed27f00b903ce293952e81970a6414d81450c4a0d42056c03d0532023c079819e811f1b5cbaf83fe807b0a6414d808f09e2032c36b93292a5602b41a886450ca601cc01e84692cf2060c0c984230265032e04780cb03ea05040a181228283032c0fa808f09d213c40a1829b084605020a1c30510e9050628a813f852e04c66d3805102531d1443c80df067a1f4a065c08f019618a41a684e9025214540984139857a413c3439054826306740b98a0f1b4e015415f8ef6825304a414d8297018d04a604780cb0c26187c094862524fe13a414b81590306117428a819d141e03642a3412989d213c40bb94791d6902766178173013a064c67d8edd1b82391c6ee87150e22489c39892f11e3103d63a2879d084e179c191871a8197032c09483511fa2023c15d84e909e2136c14b829b0c4e18541d783b508d239a450785150c8e155c3158183029203d4ba38ef302b600243a2879d1c7e199c9fd889a82530d447e8829b24fe023c15d84e9052e11740be845f0196189c507851501b216acba340d99b6a35cc66b8d491a122ffa065ca29011e13a428a408f811e041c0fa80f1015b1b5c2fa82e306a1023ea46962d01e10176a97839680b713c40a04057811e6432026c30910f100be2ff8c7080530d4400e8354804f19247068816802713c4b8d4007826a04e4802400381b200bc1458003004e063c91080070026586482c8efd05860b048a0910b069246a2009c04d1f1a4544778904d027e0b045b990ff0692463a003c0d9005e0a2c0018027031e013407780071b063e348c3813f2cee164c18480ca800f0a2c09d802f0026092c02c80270052016c00185292442015c0d187310f2a0364061800700ba5864056905922fa08f41b88e3307ba51e206cc029005e0a2c0098003004e092c02b805900b6013425680d911b65cac0d187350ec60a3c2ff94a90db6463c20d91c081b30a2c06c8ee7031e3aac2568029005e004c013826d04d6092c02c805b0a5204fc18592211dbe0554a3c818102510366013800500ae0164afd40ada44607748134029805e0a2c00982670006009c061818f00ae01348648f7f2c324364014834f015a05fc0d640ad9ad23b3a014c13d13020ebc8684027851600bca54828b1fa6009c017813b24423ae2013c28b000601347fc9619200a00bc00980c31ffe0ef4343900c804b17fc4cc4003802600bc145804d0242079c0018ff92cea3ffa001c28b005e004c13382e52dc2079c0ed8121022a030c12580031e5e259cb3a805700b2068c39a8763004a42a486c868721c100968d0805700b6215c147400380060a2c01782e5031e01347c69151244204fc0a1817b16e5000e017801304ce092c02c805b009a000c71390c90a5208f4910904c80070a2c0c7801301860b3401782e5022a076c01281e70242092c9dd8f2f12ce59d40138f850006382a013c2cd1c56000c7cd86871f2d000e001805700b2012c026921b0e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc00b89cb147e2a343e9866d0981005e05080ef0046013c04f86a3106620ac8f19339002e27b204fc09f004503ce011809f0159013e0778023009e0972058c05901de008c058813101e62bac26f80f716660ca435288310ed628cc03c8bca81ef0164058813101e6008c36d81cf146503ce01180ef01e6137c05086a081e703bc41591c93026008c07784df1942162455f816101e502c601180ef00b2137c95d80b116660ca435289b101ee28ca058c02301de4aec058883d0dce20a48eb8329164902c607784fd1942057c96285ef016104c6333866d15d503e63428ba481e7008c350882b253603bc27e925f029203cc07c40fb89fa1a94414882b107a4a6c26386b881e703bc01184df09fa1a8441591c9258a03cc57140f981de0e4401140f3865e0aa2068c1ff0d4102862f5802280b303bc25e80f3042e008c26f80f901f604c44ad895716de0a8c19486a5106620ac3d6929b0142052c02c85cf2772474465d983b096a608406895fb05fe22fa02cc023065203bc25e80588263008c077812d89be0ca4439411789be47ba07dc0ef00462c4c2778b0681f303cc07ac2c50d324aec0ad967f2d720cbc18f864d0cc208d4085819701f218d46f940f381de008c26f80f317562f2c0ff91d681e703bc01184df27aa03cc9398b6e81e703bc01184df27aa12f404987c301e60c941978059162503ce41a86e909e203bc01180f1095a101a077c0f3164603d4011811701f603bc404812c81df069c077412d81de2e3c0b08b06822f33fc07940f5801a03ce07a8b9701de045c0798129906204963f09016822f008c1968a1c81f703d40778b1302c22eaa07bc07b179503d6bf48a1d01ea03dc5df80ef059a008c196832f02b659fc9d782a914fe07c49f68bb681ef204c07ad7e900462c7407a832b143903d6bf480f501de0b34079882b23c65cac6ab40f5afd22c74bf48bbf01de603c01140ef81de5fa40778ad501ea03dc95d8b1c81ef2efc011832901e620ac8e486bb14fe17ec5db88ed16f103d60778ad500464aec58e8329015903be0778ad525762e5c0118b1d06522de4404805881e7008c9a08bb081df008c67f80ef17562c8c5b786e1012503be67f86db00520be459185210046207437380ef26f62d92077c81b23922074373802324b24dec59e4075865e056c03a40b1824a2b8a02cc0230bd602c4077805881631a8c01140599066008c2f582a301e60894704805917622f2c5c08c19314602c45cf4059844a20c43b588330eae0a8c0de807b04920b2cc308059285a51c2079c0230bd60ccc50e87d91466281c60c88f5142602c6b9580b081df008c2f580f301de287493a8a0681e7008c5d89275170103be01182a31c12089491b88310ed620cc3f68757037a01ec12482cb119a25e4c2796510ea241da058c023115e272c03d8a868143132cab283c916dd027e1948f1280470284279809f01de008cb3d972b099a150c056855105fa233a056d72b0a265ba4090972303365d1c32e808101060d24058402381de028427980ad013e14c401186db00520be4bc585430bf614dc3be8ed681df1bac050c0ad0142135c04f815b25761544963832f0a8624bc21d853103961532056c0a109ae13ec2a440a1afd2027e2ae809f014214c204fc09f0aa24aec27980ad09ae15242ae8693095e19fc1518383099a17e4065852b0a99032e21786930cd6204409687bb0ac24f1ca2a40ad815a071c2ae85490a2222442668797088a1252056c0ef0a62157425780cb0a8602b426b854909fe03ca056c55d013e154433f869301ea0a7c056854881eb13e4217866b05ee0bbc08482f908fe516429040ad813e15442ae8383099a17e4b7180ad2cf903ce222851102ba1084019801d1d3503be2ae80a18142032c2a1809f0aa215742a680ef257613ca077c671170e0a8c420883f1e52331c0a4842f09ae46fcb0197fd09290366295974a8197032c298855d0db6140401482f90a42206c8e487a90a91032e04f8551257613cc15186950aba19fcc2a854909ae0e0c26691b928fe02b61c0856128aa51648f3409f813e59fc0568531013e15742a1886309ae1a4c2a483c9087612bc55a882323b21532056c09f2cfe027c2ae80ad09ae141c21786910cf2150c2f7833d0d8220fcb5c829f12b21532056c00d013f027c16680228143142c2a4409f89e61a5416687cf0aba19e437b84c30a9213fc04f88910a2212bc26b842f07920bf455a83e9103a206c3da926f0f421cec1539529256e14bc2c880a1029a052c355977b19b102866568fa51931027e67f855d095e13342a484ff09ae10bc3be881e811b1b1436d4083811a19f436885fd0066369c7ed91390a3244dc0b98edd2806027c0c797451e7e020c6b5409f9cee4c74207912a811b2244366867d0da217f4019808d069a60a40c7812123ea445c73b8ac5146e41f2046cda711220a1401990b122763f6c89c80d5040a146489b817308a23b7492e9123025e0ea4046893f04a1023610280d50ace24e495e4033811a0674b95819b024201d4ac7803305f60276697810a811b0674046808f8026061a046c19d0336236c78d818908aa136c01988912a565b8409d80ef0eb6177433f80750d3233fc278844d084216ac29d8da700a201541a7827b011a15841f28138811b10840469253042e14d41858f90811b) (ReplayFast.packedGroup 6 0x2e420c40e7848a20fc3f082350406199c01e92bb012612bc34682f904e2039c192834e84e3199c2578245107e1f84344856128fe11d441d8400848b08d43d484b084074aec23e86b70bc2215c3338203064a0dbc247802905f2091411a8ed6848b15842b3947f08e9080e33386b710ae178410c8093046a4ac41018841095a1ed421b8245091212c47418544848b1adc42b82192fd2024a11ac5030961080e35b88570cce080c95842198cce12bc5968203907e1f84434868c8153120c10186b70f3259fc24785ef250e21043f9821909064a1c41f87e10ee619cc0549695202e0bf40b9856101265b7cc5a42198e9211cc923848e840700bc19c847c8097012c7604007807a01541f78203000e4e42104c6d5057e2b22103ce35047a416a020c68f0082139a0f4c86b0ada53b20e6cfb50746424a0c1d1c91bea4a1c3e94077807a052a017d2bb065e00bc0ad831f046a16c42d4831d056219349d7967f02861a7400b81890622037444185d91182214a017d67f028604c4017807704ba0cf4284407780ee00bc9d781432cfe056c18e800d02620c7c2d8865504e207a42ac81830b7a157c378807f2b65060e19e86e50dba004427e83a680ef050cb3f815b048a4ebc10482070432211c0cb8363199100be9d781432cfe056c18e800d02620c7c2d8821f0caa0a7c326869d04e207a4104820705120734b298847043211640cb819d005e16d40c1849d08ba01da0e6c559039a0cf4b4e8010839b170c2f2969d04e61c345da8011178e0cb43bd81cd0cee3ddc419871710610a2612e833d058a2882138c143048909a628b880084c7018470f425fa74654a2024c31b2831010612f84370cfa144cb3d972b0b4601242cf8567008257542528381095a30c42044041821204842e082a50081097e05687190cca12bc332842f0cca19ac15194510811095621783c90bf219ec2e3821387d207ce2f187b50fe64f220ebc5e32daa181c2c6856130de104a0ead7410383406c40141af91ba314a053c1af035a01c2052c0a72caa029412f41b583823b220a9ce71051d042e100803c806b064c009845508be041c226810508ba13a427884db121207540a982f91fa23a7c18385872c9a26040f9821306a600d42d285ad0d32215c0a5403586a61014a3c81d7032a02741a9885728f2042c28a8d2f03ba125c0da825501be1d14026803508fa13b43e993a711120eaa12aca251c2226f46ef98030fd10276362809d0a75054e014834f007a215c34c86c702a6151a0eac19504e200a41a7825504f600f40fa826910ae586c34c86c50a2647c429d81d5073a0f042b08263017e0a2468886d50dba01f42414263ac36098c06f427192123f4474f85872c9a26041a98d9700321a6436286c70a7623bc13842e98ffe065a171c1210089029e053965485a310f439142cfacfe04c2054c483015211d2165c4db082e0b5a01ac1610069034e06980d51bcd0b1604c8a0a858709740b0844a8583142413f857c857f177c3dc42bd8702383a15cc88d30650ade6e99221052904be3618cfc81e717fc09740ad8bfe03ca046c5ff0159020e2ff808280bb17fc046401780ba005a091c123002d0abe3f38016807b00f400b400f801e005a153c7ef002d06362ff818c841f083c00b42018bfe080214ec6d9002d0a6e3928016853317fcc3c42978c32005a14ad2ab002d0a4e7758016851740a400b4285ac6a005a141c86f002d09b65ed801684d717fc1e942679d52005a132d2e7002d097e30e801684b73acc00b424f8ab6005a122c5ff0ea9090e6f1801684833a4c00b42179c52005a108cddb002d082e2ff8920841317fc6b142078bfe33ba0fdcca3002d07e6995801683eb17fc42841f1a8b6005a0f7d7d5002d07b6c18801683d758b400b41e5b012005a0efd81f002d0776b6d801683b717fc45b41cfa55e005a0e2d75f002d070e2068016838315a400b41b98bfe55420dbd325002d06be2bd8016835b15e400b41a78c46005a0d2c617002d066630880168317182c00b417d8bee005a0bbc5f5002d05ce2f9801682df175c00b416b883e005a0b4c6d7002d055620e801682a717fc214414d8c62005a0a5c62f002d051e3168016828b18cc00b41438fd603ca0a0d1c914d104fe26f86be827706f454541398bd63d54a8e88330bda4c8c4e0941914cd04c60ad81310d3a5ae4197976d00ba0abc3268655056237bc18f818705aa16a42d880dd016a220c2ec80c71cc637ec0cc413385061aca098d2bb2d720cbc14f800d02b60c7c10f80f3002e04cc15481310afa035c5418a910b86623c4198c1f14dd04c60ad831f043e0aa400b813108e21b3c36585c7049e167a098c0170b8604c43fe89c5065a312c53241318ce619bc09841338e1a082c5f7813315061b3c4e28a710bc20cb44324133827204cc2e586b308224a4c2178fc3107d04ce26f899b057204ca09cc57d1486035c53c8705311d04ce3398a3882634aec0ad82a9147904be0ad832f06a25db4bec98a106a503de36786b300fa123a07ac4fb10fe4a62079c81301e903be31b816e81c3038436e40b18b8a1752016c685005902862208360813f086c0a2407585fa1dda02cc64d08f100de01b86e2809f04bcafd4023865e214a00bc0590162144c03a80232cf60284b9580f3002e281c55f8b072eb629aa00bc0232e56)) (q (ReplayFast.packedGroup 6 0x627c415929b0a2600cc0a581491251052e056802100fa050c04984e3087e04c4419814b029205943ce83c709f6138431e8e552cf6177450297ff09d90596056802100fa14340a1414b89ee0c94019407d826220d43748093015a0084271832500fa47bc3ce84f702ba00ca0a1c32d114104c6056809326f6008207bc15511e10396257866b1eb21a32071c33f0c9a4912054c0a90b09037653e92cd09d902be09887d281530414306406f9e163e62031c14927c1015e2b58063095a015c01582770fbe1bc40ae96030b5e169c2b5866b095a00f40a58561056a1422031c56b095e14fc2b5802b00ae057427496030b5e0f5c031960f1dfe0414264806f3132157cc3d86f080df0574274960307ae3bfc07f8563054613542de8ab505fa20743d38769064a0b1a031c15d09aa13a48cb80630b7a0bf419a83490f4d018e0ae8f8f09aa13a4166803d22aa1e9c7fd8f1718ba0d247ae894d032a3c1c037402b804200ac031856b2c36215c3ed4063805600842b197e910ae024c27283c705ae1a5437786fb0a7e586c27d91971b3a400c0d987c90fae24a4031822b015d018e049961b1b3a1e7c29f86950b8a02549ab82030f620c343fb4053ada2143c1358a2880570084015803f0e8a0802015c0210056215c1058745040200a442b8053068e468c00d8567058251fc2af40578126139416b83a0805700842b585bd0126158c34a85c50056057402b88572c0612bc3cf961b07862ad46ce86f880af00842b182250a1100ae04980210ac6171427282d709f24e1421788270f921ed401585970456089444693570a7d00ae1e393850f92158c34a879f2ece1bc2010c09301520084b0d80570a2200ac07280f68057024c05480212c36015c288816701c6178c27b806301ba183c2578d890056455206ec09301520084b0d80570a22059c11585c501ba13dc071867f028605942fc81f30fad059e331807d0c7d059626e807d0d5e1ac4057414381ca024c05480212c36038c02b851101ba13dc2e280f7028614b42058fe51ede198a072c09301520084b0d80e300ae144406e84f70b8a166c07297410ac251fc2b381438aee01f42ed40e584961714402880324de1eac3d78167094e0e048dc80e50aee183c80d82b881cb4e142bf85da81c7015c288804080af46d4b7085dd00ae33fc02040579122015c33184ed19fe21b431f4057878a22442e2869500ae1acc2bb822b2dea200c7f24057912213fc6c9915900561b2c67f886d0d9d00ae34a83c50b8a08ac1ef873925ba129a010ccff004202a430780930dba18fc03185c52c360374273802b0d9e17f43c686dd095e102c8cb91930bb61b140f98823156900ae19b8818804302a401084f909f61992010c0a901ca00ac05480e50daa1c6439987590126137435886af0b8a586c33280e3096a00843d687b5036660cc2538057194d008625a84b3012613742e287c90fae208c01085232d2a02542ba84a73042224a072c07d012502a60d080a881bb0f141e384e681531434b9580930b8a037407281650d9e167c1e380a908e10396049852d0b8a010446e83c50ace1b7c0dd8803165d0376b9580930b8a039406e967b035e1b92072d67b0d9503762f2961b0126171402083c52cf6226c6ac84ed0de61b92054c1c11fc9024e06e80a90a7a050c23e869501ca077c0b481c50912120c15281f701264b84258838308e907de05480dd0a7a0abc072c0a901ba14f40728cff0911039605480dd0a7a039433f814308fa07dc049806301ba13e425780a90a7a12c4b0d8505232e464c6c484750d8e032e15180ca83ef0374054853d01ca068621b867f2dd2144c090800b0949039605480dd0a7a050c23e86950906586c67f848901ca024cb95967b0a26123c0d0847481cb0bf423784af085e14840318d892a22206a06ec0dd01ca07ac01e8169038a19ec1aa97d91fa2108c07dc29304360512072c0dd19fe03ec06e961b01ca018c2e18093028611f44868911167212bc19481f70bc64eac1308dc9226a136c5a88aad0ac2007478b947f13e903ee06e80e50126050c096847c81cb03740a1847d0a261434b3d96e9055e0ca4005988f0ca220cc1c087ed070e2d447078b3a81bb039406e847c81cb0394054967f026227f4b4e8b5c81cb02a406e847d065e00bc16589fd002e0cb488d40dd815214e44fe832912461a8c03d8b5c815302a407d869d02b64aec1978def063e16a42d8812301ba0622054c23504f202a407d802f1236614441e86e701da0cb40724235801a03ee11a847d04d209142fd878104f202a414484df06b22cec33393dd06524fec2f384c501f50a26054866716720ca43458c4a84f313f4c084245815211f4122833b065209a413c883d02be295a13cc8292fd2296a134c0a91db601ac0498501015208d4122847d2a420cec3d48c13258a165c2c4823f0292295c59c84e908da2cea122c0a908fa0c4c122809308fa02a42818269167621c49404269846a11f405485fb14ae21c47c142458a0202a4189847c846b11f4054980f08fa02a41948aa90cce312c073c5c9002102a607380a88407586c8ae40e7840600f43338245107e1f84073823502fa09e423a828905f225440e3847304d21002144c0e7046a080c122883f0fc2199c01e817d04f211d49cf8400846b08d433392bb08fa123c356847284e3) (q (ReplayFast.packedGroup 6 0x1f2000c00100ad042e000810a852700041df42018002080209dc00102750a26000885680ff000403f42798002229a08fc001023d09ce000887c809b0004026426b80020eea0d5c001035509a6000837a8033000400c40d78002035a130c0010a710956000879284a700043bf424d800230ca122c001205908e60008fcc846b00047bc41c980020722078c00101e108be0008272842700044de420b8002180a104c0011ac9080e0008a0e83ef000450641f580020aea0f9c0010e8907ae000930e83bf000438641db8002268a0ebc001129107560008982839b000444041c5800227c20e0c0010df506ee00086f08373000437741b38002290a0d7c001162d06860008a78832300044b4418d80022b0a0c2c001171505de0008b0a82e3000428a416980022b3a0b3c001154d05960008b2082c700044824151800224020a5c001150504d60008b9a826300045dd412f80022b62095c00116f9049e00085bc823300042be4117800215aa07dc0010ac50396000855e817f000429f40bd80021422056c00109c9028e00089ce813b0004505409b8002288204cc001142d023e0008a2e811b0004442408380022ca203ec001174501b60008b8480d300045da405d80022f1a02aca7b091901463d48a9a808f51fc2b0941902be2c0a021c5fb23725a9478796ed25c60e3c6764041837a08942e682a3106620c43ab8859198d00d601e84e905be601c2d78107042e12ea019c00102160d3c17c82e9058e03fc047402b89c6137431f4027a84a48ac941400b89c62c6c9bd400180020714005402189c61a9a009c10501f9002e0008177007a05a40f5867b06aa5f647e8800b084657840f6400b800205a401e80fa8003004c00580010a26017405680210b861a8c419883110561fcc013886b057e2e72013caff16da27fc493892b054601b2010c013001600042898511015a0104307874d0aee118c33183c90b8e0752009c00b0002144427b805d015a004c020874d0bc6009c22485c719c9004e2e186a3106620c441a87f30fc21ba48f38567022e01f2005c0010a22002c257866b09ee01745f780130d4603944198831106a1ed43f987bd0fc21ba411791e70ac215cc3e6838128aa12044b6897116ea04ac0eb80690a49004e000851109ee02b4020824d06660954212400b8cf617e400085110a2613dc02e80ad001601041e784630bc61ad2005cbef0d4620cc3f9800b10d607cc1e48b92801727fc32c8b6a80030004817800b00ba02b44488013033a05740bc8171006611949ff92230ca234341b58721245a011c3a3401380564ffc32986452dc2004c4488001205e01740568cff019200cc1b5819b11b650fca4680930042136c8e58833055a1eb43f980348057004c02180db19fe22446868001205e017405686b71d62011c278802a8087004c02191b52b1e2244686805d015a1adc67f8047005613c40ed40479b9215b43a08567175e04b45ce40439122407cac78013008e010c0c2819a808f00045f788911a1a40bc00580ad09e2024c010961b10ce01441f781cd04a63fc2021c001205e05e432e8eb0806b3f94b258b76806705e408c401381722244000902f00ba02b433e8e552e560234b7485a10bba0d24328843707021cf409380930042472c41988310fda1f846fb91cb10661ed402a816305fa2af2005c01d0003017400480330d8e13dc009800b00ba02b428885130e3200d4173961b09e2063407f8105008e0264041851d223239e400080cd19b2068c7a08135032243ac0c48cbf069a10ac77981b90532054411c80430e8644b2041c0831cf5026605680410bc6002c02e8fdd095e118c35a83ce808f1c642e186a3106620c43f9876b0fc2011c7ee9077095e2da45868b570d0e1d7a023c0471cf2147473d4047819a020c28e91190002068c09a88770c760b1a000d61b07ba000439787310e0e4c043ca812f1c2a06e414c9125008e44b2041c0cd2c360f74000913f223612d40d1872f0e621c1c9808795025e385c0dc8299224e011c89740358066144405687190a2613dc009800b00ba000475f84db09e2024c01081310b8a203c416883310561a9c73b813703664a6c05e892916d100ce005805d1d5e369c278961a8027004c005805d0326369c0098193031e00cc44880a300160174b2a80db004a32acb70865704123f4404c40339122002c02e867d0946020a009c05d0026002c88c8fd9006613c428e911a80670174b0d9116802700cc363800b00ba1a640098189030e563c08280351d7d02661a781f5017d00d604d961b004a0bd41168476802700cc02e80ad09e2024c01091cb106620ac3d687f3002613c4b0d809309b6065402e8fdb120600d43c2872f19b23cfa01ac6c5089a1a6422f853b053e13c4b0d805d1fb6478c0ca80ad0d6e00d404e82cd068a0d04bb5957f1e7d00d61258345059a00d2005c00b00ba002203ecb7710d62eba02ec05d015a1adc03e802b01325cec3ce40d1844a08ac2384099897a01f402e80ad0a2659ecb74804111360f2427d85670cd20f8c1c0800b0ca101f602e80ad2e561434255879d01320ca4057405d815a050c25780ad028601f4222879d085e13e406880410792141444d92e1112201742fc8bef042503462e184df01a1050e0a1889e80fb02b4010814b00fa050a0a5c0ad0042024c192850d0f3a) (ReplayFast.packedGroup 6 0x1401e817d06aa5f647e880f903da5784002803d06aa5f647e8817d01f207b43e2809f00ce039402d80010f360f2400694b501f6213c05c82e9033e055c0b880a1006103ee00087b51082057a07cc005007a0d540be800d084605340a282831b2e027c10d8583041e153c51488e702e207d424840e5800a003402d863f0546139c0008713007a1ea441f83550ed60be4233879d2812109202dc005007a0cbc1a9401d895e183a006c005007a0394000815d001a016c1aa80f923d6007438580fb01ff2c8c04940fb800a03ec000873f00361ea442087b526ae541405c82570702065c3a182a702363bca07dc0010b3e0cec347401d800a05748f5803d1b420d5400081c305d2007415b80930172030ca3c829b042203ec33284af040e006a07dc0010bda21349ab40f9800a00f41aa815d1fa25f6402b81c30846099c16f405b800a00340ae803d0002016c0e1835501260ba405c80c328f20a2c333870b01f21e6c1e287b681f3001401e8da1056e186a02dc005001a057401e800101f247ac1aa866705f2135427b805b107e20f43f091db29b6148433140f9800203ac281879a81d700043338e7f28521b7c1d5883f05fa0a840de876b0ee61f8416482db202e51a2072c005000200f40ae800d0896058412e91eb06aa118c17c85211036472492c8456817f10bc2ca8599274a1de205ed47f0bb502b617091ca81233ec47c9986a80ff17b42f38b76800303e408b8001024e0a8403f81bb017a173429582fd0cda02440f9967f005e046411080e5038e0b643ba80bf114a003405640e5800a000409382fd012207ccb3f8119054200bc45680e502e619b405e93f90ac2533ca0c4091800a0004093866d05fa0a8405e85cd0a5607040dc80790fc64cdc3b687670ac215c42b287570ee2478c07281dd038e0b7416c802f00ae03ec0bc824b0d2a089447580eb0e760924c3081a9051e0d74048954e81f301fc0dd80f901fe00140008127017a01e43b391e30eda1d5c15082fd266e15c4056852b024603ec0bc8695044a4ce44759511049208cc21880912c121d72091c00502460c4207fc0f9015a00340f940f98002049c05e852b0d2610bca888767000a0a8417e807905920c940f980d981fe056c00b8186800303e408b8001015a4aec07d82a30d2a03640728383017d036600280f9022e19ac00080ad085e4aec07d82a30d2a03641538381037614ac32187c128a9036607c81170cd64aec07d8001015a0a8c0f38119045610bc34a80bf079217c40dd80d90179000607c92bb164600020bcc0fb017a07cc9f0414b8cd2159415a40f9800a02fc0bf81850296024cbbc80ad079205bc07c84b9257603ec34a80bd02f208940d0817303f6093c0dd80770b9a158419041a1817e5de405683c902fe4aec07d80bd044a05e434a80e503761734b729770830b13ecbf480ac829702fc0a5817f8bd217c407285fb0231052e05e80bf078a03e495d80fb0546089419385d302964d5c05c81792b06052472841798a5606ea0a5d2bb01f6089434a92dd311a06ea07cd2bb01f602fc21b86952fd202b42a283c909f60e040a58093017a08942e980f902f254146f487b082f317a42f880e504d604620a5d2bb03e602f400281bb02de13c495d80fb0546052c1b5846501fe041cbd6978f01ca15840b981fb049e01da0a5c2a30fc60fcc17c80ff253a4912098c07b00d1042e03d806c81e707cc04c93e1035d03a60838290809f013c0b240d38cea2c02058c5fb0b4501be70383d080af00bc0e4405389fa1b7c057844b03960eaa014c11b020a0b4200ec15d23d61c2a002c28901e600a4002806f0035001614480f3000a024c029866704f6007408580b104321e74bf481428053001404980530cce0a24a6e88070fc25ac40144005851203cc02984f11646015c100801d003601bc002979129a500161448053000a13dc0e9885c80df014c00285610e9a15b41d5874702c251fc0084057851203cc0298005064a1e741a884fd05f2534c2b683ab064e0cca029c00500a6049c17e866d017e07a40dd4053800a4aec07d81bb0ada0a243a580bc809f04bc12c814a807f0cecc334025b0b213b2002c289000a00a417c802506a609ec02988d3007e12b402740538bc2170cb668822809f009400285e10b8603c426d92672f750096144800500520be42f085c3064a0074c479693003620c427b87e105e6234c2b98575095a12d428d90031d5a05e40c0817f00de066c0ce80d31d7603a4a54802503a21bd201fc2890402001433387fd01e60bcc46984ad007e5d743ce403f8ada001433387fd051203cc02982d2800b0a240798299064a0074c47801b10621dac3f0835505f2148411e8057049a1d7cc65946903fa04c4090803f1e2a3d9406a804f096600141284131813209fc0d04057847a0a64192988f10621f84144801d06aa0be4b80852110664c8c0988057013104c621b97e9007e17ec2a28185057a04c211ec2a5051203cc1498299064a00741aa8fd10416623c41887e105f25c0429087730ed6006c3af98cb28d20ab44478287047a35a46f3890f20050ab612e808f013219b4b4a831705b90a9614480f30526170c152825d04b2028a152c28901e60a4c14c8325003a0d5417c801b311e20c43b598cb04fe04ea14cc289053203ceb3f80f2853307cc10040579ed6)))) (q (q (ReplayFast.packedGroup 6 0x12b427b882f01a62caca8e85ef0271012e00285cf09c61a8441987ad00b600f4bec8fb101220d3c3e88b2b078e544cbbb84ad048a2354055818102f60faa01fc0050ac2003404985cf007600bc05380e905f2016c0564039800a00ec004818b001a00bc21b803d0b06527c04383b907661514183834f0072032424897a48073024c2718009064a0d2435280bb10563ec43338140801b0014278803b005e002401e85eb001a0c941a486a301d220ac8e4803f009609b40cc824f00a2373c14e803880a300148e4816f005e060c0288685024201540ec865b0502056411b848c80a300bc7d880512eee1ea411a4055800a05bc342812112a207640cb865b05020152025c005007e00240068349064a17ac278803b086e05ec0ba804b02fa05cc12092232b1e0164728854480b317740178fb12d25012e00280b3007a03a4278816f086e01dcb14824f08ca11ac72886472b1e043c10e403f801a00242f583250d4620ac1a4803b005e00fc0028009034e062c2b080e909e205bc01e80f720da52842018e4306d6060c4f580110d0a0164922403f800a00240c5800d0bd60c94351882b23920d2407484f1007600bc01e817b016a07940538d1912a200e67d88667258a312c012400d800a17ac278803b005e002401e834f2a46003405a80450072069cb45805b1d7d00e6002816f005e3ec402d86a31056472401c87a930d500e600280090d4620ac8e4929b007a0d3c01784df0fa2497c8a28fdf1a86451c85a9039007e052406a820500720914174828f003206543b0810f009612fc353405b8f3a49d42554045800a13c40b78009007a134c18284b706fa05540298241122a01da006c005007a0d3ca9184f102de0e2407b8105020e0034127830704da12a4a5096ab2bc1003600284f1031205241c48105007a00ec1a795232f9600bc181821b041a3ec40ee800d04de0a540c985b9045a23bc022847708b6121a006c667005e3ec42f58a69001a20f43ce9506808b00140c48149007a15bc7578d6f0f3a202c255403b808a59fc01d879d09be04fc41e86e701d9011602d883d0dce011426f80ec808b001402d883f0ee600ec192803d0f3a4aec00b96b902b603841a7829f008a19cca70405b827e016a01dc06b007601fc7aa882b2392060c94382ce80ff01ac01d8673013e59fc7d886bd107a1b9c9a082d280d7027c95d808b0bf6199c03f806b2491027e422813e8117016c41e86e70e0627a4bc589c480b75fd47c18a64807700ec41591c9027e5fd455c403b81ce1a8a010c00504620314132401b870a139a007c68f0b820e3422b400d8cce002e26f93fa80130014006803d0012006c045800f02c20d4c1aa832505f2027c2b0820500b6024c00584e30b9e035401d8021051e12d4b2b409f85e63b5c40e85892a0d016e002816f007a05140a3815502d6177427a80e72d25003e02d8005007a0d54002800d0012022c04f809302de00f417c80a10bda1ea476b883f107a15843f086e7028a06dc469815502d612b427a800f064a3e4c38189db1d79003e002800e8143001400680090116027c049816f007a0d4c002832513ca1744381977710621f4c3f081b70ac20bca04fc0050cce00f400d84e30b9e4dec37082f127a25014419882b0fc200bc3ab91c906a60d5446f88e30d720c944f282f90b2e17bc46982470141022e002800f000a003401e801b00120c94197809f02ee0714381883110561f8494d80af0fa60d5417c8521035e5fa40b2827907921f54265864102921d9417480b9011502be002800d0e0620cc3d685d102a205dc0b1803d0036002413e8221314605940ae91bf0126138c65d93b923a204dc2599820813f00340048325013e03ac96c809d019e02ba075c8371ea9033e0028325007a087c2c785970b3a08ac35180a3106605f413a87b504e102be002803d06aa0be404f82a3064a006c1878315015e027c151809d064a003406782c70ed620c47aa40cf800a00f400d8009001a022c387846f1012403c07f8170815f001412b80ce813f0c9404f40a1896612d4954409f800a0034381882b23c620c43f0876b044a174401e801b00120a8c11f94db06aa0be43b28521319607f4783808b8e1e403ca34870f1e2a065472d400989ee00340458009065e027c05084fb015e03ac090819b02ba0394151816481d713dca4781ea815f0034045809f014213ec27f8009065e13dc10580e5015e066c0ce88b303d503960a4815d0136223c0b240af800a00f41aa8fd12fb20be4006819b051652a43e2809b025e07c40ee866d07ee0a5411c40a1800a0024197803d013a05dc3bd82a310621dac1aa82f9281201b204fc08b00120cbc27b800d0a0613f4a478203140261ac58081210ba20894b79823e8117001401e832506a5003e01e8352801b001401e8353064a0394000800d0e26016c007806680a71a140908fb2801f00140078053007a0d546d0800d056e5abc04f85a702de4db46cb80c501860b9404584f5042202841078a290a8a05c2050c0c511863be42a2803102ae082204fc005036e5ed40e7400f800a00f40298353064a0394000800d0e26016c033800f052d019e02b80010e7e019c2cf847108220f24044c5cd02d9019e15182150001015e00086910d1e02bc044844a80a70394000800d0e26016c033805701d609740b0805280cf) (q (ReplayFast.packedGroup 6 0x7c00589f7051a223c3818a9d02522c32005c66709fa002a00fc00d0cce1a4400a825510ba007c151838d0daa10bc05f84ce803f00dc36f400f80260c94004819b02121354016800d11b60d24017800f0002082c00f812f02d204b40b3401f8002003400f84df0fe203b43b787050073026403c807c803f0004006813501360594257801e801f199c0078339006e00e4580810d13d100e600684df2a42407201bc1df001a095403a8662801f00343338037001e095436a8025085e12bc9e94037801a199c0738c4b30d6548455b402f800a00f47f78f8b21821c3c773402d801a080a009c005007a004c1a74027801a050c960879c802700347d28013001a009c06d800d01e23f441ea40279a3e04f40cf4013801a03c426d8da7001a050c0f980df202e19ac280881b0fc2472417892590f350036bf4800c8023137c013864128325f0c3439780801b077c0068013000a000427e8009007a004495d8685024200bc016809309e200dc033802100720d240748dc7037e038c12781b08073001401e834f060a0c0c022824f016a235201bc00509e205bc0178001007a0c941a782f9060a0c0c0228ed7049e02d42b0948b00ed00b600084fd09ba03bc016402f800217b42f380b10e7d00b601b92bb005a197c63d802f044a0eaa01bc00110823282017d2bb005a197c00084fd264631ec112804900ad00b632f83c709ba000427e83330896115c33384270a56221c3c181010d921ed404a9356802b0b0c0004011800213f400a879b0bda0f240128841107e20f43b587e1005a0bf436f80df04ba0224008402d8002199c46984b5005a112c32586df07560a8448f852b0b9a06f421a84330ff20b241138223006d00b600082a302c2013402f825c804b1ea40004015800a00f4197967f002e5ae40ad82d5296237bc1a7831f0c9a0c64bec85a90b623a7c05b8077015259547284013801a119c0098255065e056c15982a9084a53242ed4013801a119c0008667257601cc27385fb02be176c420842526465dc2006c00d002604ac009802d001a027400284df007a0054197802f002e5ae485f911b19ce08ea00ac4df01da20c43b5820b031a0bf4410806c802700b40068013002a137c07688310ed600940d980d7014604ec47b402589be13ec415929b2476190431c8e19039a02341e48833105622c494d863d086a10cc26582290bd6229200ac013001a026c002800d005a04bc2e881ab009e0a843b2832f01b1004e006967f004a59fc00681df08de137c27d83c900721e243c387850f221ca4397803b03e600fc00986a50bd608bc2f49517106620ac21a87f92536132c00a830d012e053a01fd67f03e6137c00986a500ba023c0ed805080770f2427d84df01260984c4097e101ea1ec409b81a32436019406686ab104e10542f48433071500e600680390027001401e94b5053a07bc2a083c909f6137c010967f049611bc0f986a50bd620cc41595170f5a4a6c21984cb029200ec04980130972412c728401389e210dc054864d007e306c08e8012807f10dc3fa8ec6807713ec41487b10792137cc408cbb23a260ec09b8095243610541f6872e80730f2427d84df2cfe092c006846f0072024c13098812fc203d43d8813703e61a84a8b8c0d106610cc04a87ad26ae10548e8983b0bd20e2c90d87a50e6d00e61e484fb09be59fc01c84cb0f9620d40f986a48073137cb3f824b03e61a9400a8343061a20ac2f5973f011e076c03d805c802b0014278817d049600f400490bf1fda446c38783491dca43d40bd8263002900b6002800d08de00f416692bb024200b412581f31eaa20cc415804b0f6a4a6c01c84df007600fc049834509e23d3485f8fed01aa480a01fd2bb03e63d54415929b10661ed4025803f0076024a025c1d7257605dc085809c807f001426f878b0ec61e2438f817d0496002409092bb059a11bc01e84f103e601847aa882b007e4a6c27d923b086a044c7888f431e5a03541a48152805b0014090868525760034004803909be07cc352882b2536012c049816f09e200fc27d83c9099605240cb82e32b1e0d24752802d0cb60aac05284a88097137c95d81f30d4a20ac94d88330f6a00ec01fc09d02ee075c085403b878e048427d9881125212b40a48053032e0e0405c84148073003495d802582ca075404d81310ef50036002803b001a024c27185cf00720204350882b2392009409083031b9e07ecba384f70cce29a2012c0050b9e138c017803f053a016c7d88025012100fe2e784e30d4220ac0178213007e199c37084fd078e03bc7f08244807f28ec3ce8183153900969259273258a009201cc039001a024c2e784e3007600bc02d803f0096140c7c9404b8d0a0b3400680930b9e138c350882b239220c43f088330fda00ec0178437009617ec02a92c509ee13f42998b7480ab61b45bf8a0500a301ec276404b805e173c02d84e30d42034c27e8b2b2a3a17bc0888a67113201ec139403f800a003404985cf09c600e4350882b23924a6c01d802f00b610dc01e8fb10122016496286e12eee24a41228149004200fc061802503de1a04142837703c601c424e88490916040c04280fc807f00849cc8197023a078a01cc039000a00fc00481a70ac20034049803b005e012c09085fb00a24ad41c9846102b20302028c02f0b9e016c21b8ec707e2) (ReplayFast.packedGroup 6 0x1ae441e926f05461a4405f80052a510046005800d0cce4aec307801d0a420be4176807308ce079c212814b0bb50026007881b000e000c00a82a30026002c00686670d2216542c885dd0bda17bc2f380090412052400b91e70022158405e4017801a1992008c42f04bd003e0038003002600348e4815f0412052433297e509cd001e00a832900060a8c009800d0cce17ac7aa951d1056165c8f18315000b05241044003802a000c41e86e7000a0ca47aa4005800a000c41f87e10f7a042400a80130016003433392bb007a001c0078011069e01cc192978b27de1aca008c0050016003417c82e505e614842b081f90aed003e00280150546004c006803d001e5e2c192834f05f214849cf83ce801f003409986ce800f000c4209323107e042400a82a30026003433386910496003c38e9309000e00442319771079d00462f384af182e10bc00d4003802a004c333815f258a1ae4bb785910bba000c00485a3001f0014005803d03f6079ca3f826b04de06b40c783d08013002c00686cb0d9e1acc34184af0195001e00686670d221f84984842d000e0024367842f0d650026002800b03f600f40f381f92d82617c0d6826b0b7216ac03740078bb610bc2bb4003800a002433386b90b124b140af800b0236042400a801325760b3419494c3106620d499186e900060b9400781e7000e069402a400f8cce1ae42c494c310621f843de85dd2ede4b14005800f095e54842408a7d0702479c2b08894801f003444e89c300f629ca003c005001600f4006802103ce007c04984e30a3e12bc5ca8b9d00222842001c005002a002400686670d721624a6188310ed631bc41a86e90fc216446bb842d0b2e08fc0a483292ede4b14005811502360a8c009803d002e008c007802104de0a540198031018606542dd83490006007c04994791286138c36980190a3e4214259800680470034011856123ce29c426f8a7306da270a011c00500164aec00681f914ea03742578406802f0014005803d001206946cb81f9139222a403d8a84802b0014009800b0cce4aec01e80170b5205bc0498025021200549bd80271056008c8e487d3005a0a52012c0050026002c95d801702de024c01585bf001a00240148025064a0d24176802d107a210c37386a319c6198a014c0050012005c0d285a10016003433392bb007a12b413b80290486134c17c83b10d1a2254a7d881a8053001400b800b001212b400992bb02de024c015834905da47540164017800a004c005800d007a005c13b802f042e134c6768028805f001400684ad0016199c95d85dd02e61ae4276883f0fc220ec58c83ab2a422c3a00bc0050026002c95d8017004a0c94014817d0fa6008c033863e804b0014009800b0cce4aec01e834f004a0c1496286b9005a13b42f781f90fa65d94053402980164aec004832506920bb4016883d00521b9c414877b13d100b6333800b25764b1435c84ed0bde079c3e94029801a002c95d8663095e18fc41f87bd0fc251548f383810ac222543a74017800a004c005800d0cce4aec01e8109002e00843e985ef0d7220fc3de8025064a008c33193ef0c7d0096002883f0fc2002c95d800d007a0d3c07882f909e21484049866324962c3200bc00500160424009800d0cce4aec01e8017069e03c417c84db09e2024c00a86e105e21f842908afe802f002c08d810900260034004866725760c941a480170126007c3e985ef0d7220fc3de802300e64fbc33140238cce17bc35c883d00164aecbbb85d1105227a200fc4f1001600340078043102a11da00bc32500260034333800b257600ac00a937b0b9e0bc49e8882b2eee54743c791c90fa6179c28f84ed008e3cca00ac00b2576003433193970c7d004e005800d0cce1a4495d82df164605742d383c30b5e0f641eb8093002e00c40078013004600543e99857003e1ae4084883f107a1ef4373937b0896198c11085d3095e216c23f401f800a00241a4800b007a30a412d80c8802b004c19282df07ae0f640ae80170062003c5918093001a0054bc5801f0d65008e00282df07ae0f640ae80170062003c2d785a7001a00f413b8217018e3d2a009c00505be169c274800d0025007e00686e10b9e2384531401585be0f5c1ec815d002e00c40078b230126199c257801509c62f6200bc0290015005600284af05460b7c1eb85af0b76169c34d800b001a002433382cd007a1cfc35c883f107a210c3f091db0dd214848f382f90ac20d3c03b80d1064a06d4052960f2f160c5429295ef1cb222543a1957f182d004e01a80f0801f0014005803d03c208b414a400b8012003c1a4800d1f4a03c400584e902e1003e002803d069e0cbc192800b09ee00340078b2305be024c2dd80130cce005412e85d3002e138c62593d123de2ada00bc005001613dc01e879b0dbe009424285ed1082094c3da8ff304c900561978325001a005c00a879b071a00943318125107d005e0068667065e0c9427185cf301e0bc4625812515fd004e002800f1646024c01e834f064a0034000937b10621dac00981290071004e000800d02d220240c6400f801600340b8400b80160014b3f80170045002e007814900160004105801302ba0034134888f03ed004e009800b041600040078149064a003407284df0d521a947a380f28017004c007814900120d24192815d001a))) (q (ReplayFast.packedGroup 2 0x1ec04c40058cd6002c00180012576001408f81d502ca026c3bd804100d10016001800100164aec26f812d03fe475c0414003801a000c27b850109fa140ca478b688007002c00686672576004c00a8003000e002435c883d23b6001410484630286018a002c013002a000c003800f1036004400686670012) (q (ReplayFast.packedGroup 1 0x20d437484e323de000c000800d000a10e49ef809326f6002c95d8191000e06ba002c00b0006000495d800d000a06440d781350652137c352800780fa) (ReplayFast.packedGroup 0 0x1400084f7291d00060018001000a10e49ef809326f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36847 : (runProg 6 (evenMask 217) (s36847,get4 s36847 0) p36847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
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
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h40 h48 h60 h64 h78 h79 h86 h90 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u26 Z2950 26) 57) 60)
  have good : Claims4 f s36847 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R (R Z7477 u40 40) u80 80),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R (R Z5140 u86 86) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1971,Z6022,Z1971,Z1971⟩,⟨(R (R Z2880 u40 40) u64 64),Z6824,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4185 u86 86),(R Z7596 u64 64),(R u68 Z169 68)⟩,⟨Z1189,Z5290,Z1189,Z1189⟩,⟨Z2214,Z6253,Z2214,Z2214⟩,⟨(R u121 Z3039 121),(R (R Z7008 u64 64) u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4417,(R Z7718 u40 40),(R (R Z462 u14 14) u42 42)⟩,⟨(R u60 (R u26 Z1410 26) 60),(R Z5534 u103 103),(R u60 (R u26 Z1410 26) 60),(R u60 (R u26 Z1410 26) 60)⟩,⟨(R u48 Z2407 48),(R Z6469 u40 40),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3376,(R Z7169 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z698 78),Z4646,(R Z7818 u40 40),(R u78 Z698 78)⟩,⟨Z1765,(R (R Z5739 u103 103) u114 114),Z1765,Z1765⟩,⟨(R Z2715 u114 114),Z6642,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3595,(R Z7342 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7510,(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R Z5171 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6082,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2901,(R Z6853 u95 95),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z208 65),Z4222,(R Z7632 u64 64),(R u65 Z208 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5426,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2236,(R (R Z6314 u80 80) u95 95),Z2236,Z2236⟩,⟨(R (R Z3179 u58 58) u64 64),Z7042,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z538 79),Z4510,(R (R Z7740 u64 64) u95 95),(R u79 Z538 79)⟩,⟨Z1498,Z5565,Z1498,Z1498⟩,⟨(R (R u48 Z2477 48) u64 64),Z6514,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3427,Z7217,Z3427,Z3427⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4706,(R (R Z7841 u40 40) u64 64),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1822 4),(R Z5805 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R (R Z6672 u40 40) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3645,(R Z7399 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R Z7535 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1092,Z5220,Z1092,Z1092⟩,⟨(R u121 Z2123 121),(R Z6134 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z6893,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z309 79),Z4322,(R Z7657 u95 95),(R u79 Z309 79)⟩,⟨(R u26 Z1302 26),(R Z5462 u103 103),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2302,Z6358,Z2302,Z2302⟩,⟨Z3237,(R Z7089 u40 40),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z586 68),(R Z4540 u103 103),Z7760,(R u68 Z586 68)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5662 u103 103),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2613,Z6554,Z2613,Z2613⟩,⟨Z3491,Z7252,Z3491,Z3491⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5062 u86 86) u103 103),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1865,Z5837,Z1865,Z1865⟩,⟨(R u53 Z2754 53),(R Z6725 u40 40),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3722,(R Z7429 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4135 u86 86),(R Z7563 u64 64),(R u4 Z152 4)⟩,⟨Z1155,Z5256,Z1155,Z1155⟩,⟨(R u106 Z2182 106),Z6193,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2944 121),Z6961,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4378 u103 103),Z7685,(R u68 Z379 68)⟩,⟨Z1369,(R Z5498 u114 114),Z1369,Z1369⟩,⟨Z2356,Z6409,Z2356,Z2356⟩,⟨Z3321,(R Z7136 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z632 78),Z4614,(R Z7788 u95 95),(R u78 Z632 78)⟩,⟨(R u1 Z1677 1),Z5700,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2666,(R Z6586 u95 95),Z2666,Z2666⟩,⟨Z3547,(R Z7281 u40 40),Z3547,Z3547⟩⟩,⟨⟨Z954,(R Z5101 u86 86),Z954,Z954⟩,⟨Z1931,(R Z5970 u80 80),Z1931,Z1931⟩,⟨(R u53 Z2808 53),(R (R Z6787 u40 40) u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3778,(R Z7450 u80 80),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R Z7483 u80 80),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R Z5146 u86 86) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1975,Z6034,Z1975,Z1975⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6833 u40 40),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z4194,(R (R Z7604 u64 64) u95 95),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),(R Z5301 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2219,Z6274,Z2219,Z2219⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R Z7021 u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨Z493,(R Z4470 u103 103),(R (R Z7722 u40 40) u64 64),Z493⟩,⟨Z1447,(R Z5540 u103 103),Z1447,Z1447⟩,⟨Z2415,Z6474,Z2415,Z2415⟩,⟨Z3384,(R Z7182 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4676 u114 114),(R Z7826 u64 64),(R (R u78 Z702 78) u80 80)⟩,⟨Z1788,(R Z5745 u103 103),Z1788,Z1788⟩,⟨(R u53 Z2721 53),(R Z6653 u40 40),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3609,(R Z7361 u64 64),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7516 u40 40),(R u65 Z30 65)⟩,⟨(R u53 Z1036 53),(R (R Z5182 u86 86) u114 114),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6098 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2905,(R Z6870 u40 40),Z2905,Z2905⟩⟩,⟨⟨Z225,Z4235,Z7640,Z225⟩,⟨(R u121 Z1274 121),(R Z5443 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2240,(R (R Z6326 u40 40) u80 80),Z2240,Z2240⟩,⟨(R Z3183 u58 58),(R Z7062 u40 40),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4518 u103 103),(R Z7747 u64 64),(R u4 Z551 4)⟩,⟨(R u26 Z1507 26),(R Z5576 u114 114),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2507,Z6526,Z2507,Z2507⟩,⟨Z3443,(R Z7226 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z833,Z4714,(R Z7847 u64 64),Z833⟩,⟨(R u4 Z1834 4),Z5812,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),(R Z6685 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3671,(R (R Z7405 u40 40) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3931 u103 103),Z7542,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z5226,Z1101,Z1101⟩,⟨(R u106 Z2164 106),(R Z6148 u40 40),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2932 121),(R Z6911 u40 40),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,(R Z4346 u114 114),Z7670,Z334⟩,⟨(R (R u26 Z1312 26) u58 58),Z5476,(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨Z2318,Z6370,Z2318,Z2318⟩,⟨Z3258,(R Z7101 u40 40),Z3258,Z3258⟩⟩,⟨⟨Z599,(R Z4551 u103 103),(R Z7765 u64 64),Z599⟩,⟨(R u96 Z1645 96),Z5676,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2637,Z6560,Z2637,Z2637⟩,⟨Z3501,(R Z7256 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z922,(R Z5068 u86 86),Z922,Z922⟩,⟨(R u53 Z1885 53),(R Z5858 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),Z6740,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3738,(R (R Z7433 u64 64) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4158 u86 86),Z7568,(R u4 Z156 4)⟩,⟨Z1165,(R Z5263 u103 103),Z1165,Z1165⟩,⟨(R u106 Z2186 106),(R Z6212 u40 40),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6972,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u1 Z392 1),Z4392,(R Z7691 u40 40),(R u1 Z392 1)⟩,⟨Z1381,Z5504,Z1381,Z1381⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6422,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3337,(R Z7146 u40 40),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z637 79),Z4619,(R Z7794 u95 95),(R u79 Z637 79)⟩,⟨Z1706,(R Z5717 u103 103),Z1706,Z1706⟩,⟨(R u60 Z2674 60),(R Z6606 u40 40),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3564,(R Z7289 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z964,(R Z5107 u86 86),Z964,Z964⟩,⟨(R Z1948 u40 40),Z5986,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2818 53),Z6794,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3786,(R (R (R Z7455 u40 40) u80 80) u95 95),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R (R Z7488 u64 64) u80 80),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R Z5160 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1996,Z6054,Z1996,Z1996⟩,⟨Z2893,(R Z6839 u95 95),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z180 1),Z4199,(R Z7618 u40 40),(R u1 Z180 1)⟩,⟨(R Z1208 u32 32),Z5306,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2223,(R Z6292 u64 64),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7025 u40 40),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4483,(R Z7731 u64 64),(R Z518 u15 15)⟩,⟨Z1470,Z5554,Z1470,Z1470⟩,⟨(R u79 Z2443 79),(R Z6490 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3413,(R Z7198 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z744 79),(R Z4690 u114 114),(R Z7833 u40 40),(R u79 Z744 79)⟩,⟨Z1799,(R Z5752 u103 103),Z1799,Z1799⟩,⟨(R u53 Z2726 53),(R Z6660 u40 40),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3620,(R Z7385 u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R Z7522 u95 95),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R Z5188 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2099 57),Z6106,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2909,Z6874,Z2909,Z2909⟩⟩,⟨⟨(R Z254 u14 14),Z4246,(R Z7646 u40 40),(R Z254 u14 14)⟩,⟨(R u121 Z1280 121),Z5450,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2249 48),(R Z6334 u80 80),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3207,(R Z7072 u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u4 Z560 4),(R Z4524 u103 103),Z7751,(R u4 Z560 4)⟩,⟨(R u96 Z1530 96),Z5582,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6537,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3470,(R Z7237 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),Z4719,(R Z7852 u64 64),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R Z5824 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R Z6698 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3682,(R Z7412 u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3971,(R Z7553 u40 40),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1132,Z5231,Z1132,Z1132⟩,⟨(R u106 Z2173 106),(R Z6166 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2936 121),(R Z6932 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4364,(R Z7675 u40 40),(R u4 Z345 4)⟩,⟨Z1346,(R Z5482 u114 114),Z1346,Z1346⟩,⟨Z2325,Z6382,Z2325,Z2325⟩,⟨(R Z3263 u95 95),Z7116,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4598 u114 114),(R Z7779 u95 95),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5682,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨Z2649,(R Z6566 u64 64),Z2649,Z2649⟩,⟨Z3527,(R (R Z7264 u64 64) u95 95),Z3527,Z3527⟩⟩,⟨⟨Z940,(R Z5088 u86 86),Z940,Z940⟩,⟨(R u117 Z1903 117),Z5865,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),(R Z6758 u40 40),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3758,(R Z7439 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4168 u86 86) u114 114),Z7578,(R u68 Z161 68)⟩,⟨(R Z1177 u95 95),Z5277,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2194,Z6224,Z2194,Z2194⟩,⟨(R u57 Z3011 57),(R Z6986 u40 40),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4403,(R Z7696 u64 64),(R u65 Z418 65)⟩,⟨(R Z1390 u95 95),Z5523,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6434,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3352,Z7155,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z684 78),(R Z4627 u114 114),Z7800,(R u78 Z684 78)⟩,⟨(R Z1734 u42 42),(R Z5723 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u60 Z2681 60),Z6618,(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3572,(R (R Z7306 u64 64) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z969,(R Z5114 u86 86),Z969,Z969⟩,⟨Z1957,Z5998,Z1957,Z1957⟩,⟨(R u53 Z2822 53),(R Z6800 u40 40),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3794,(R (R Z7459 u80 80) u95 95),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7502,(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z5166 u86 86) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2001 u40 40),Z6074,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2897,Z6845,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z193 1),(R Z4211 u103 103),Z7624,(R u1 Z193 1)⟩,⟨(R u96 Z1226 96),Z5419,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2228,(R Z6305 u80 80),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7033 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z529,Z4496,(R Z7736 u95 95),Z529⟩,⟨Z1490,(R Z5560 u114 114),Z1490,Z1490⟩,⟨(R u48 Z2458 48),(R Z6498 u95 95),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3420,Z7205,Z3420,Z3420⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4695,(R Z7837 u40 40),(R (R u79 Z753 79) u80 80)⟩,⟨Z1815,Z5794,Z1815,Z1815⟩,⟨(R u53 Z2731 53),(R Z6666 u40 40),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3639,(R Z7391 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,Z7527,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,Z5213,Z1079,Z1079⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6122,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2921 57),(R Z6880 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,Z4251,Z7650,Z281⟩,⟨(R u26 Z1294 26),(R Z5456 u103 103),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 Z2272 106),(R (R Z6346 u64 64) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3232 u64 64),(R Z7079 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4535 u103 103),(R Z7756 u40 40),(R u4 Z566 4)⟩,⟨Z1566,(R Z5655 u103 103),Z1566,Z1566⟩,⟨Z2576,(R Z6546 u40 40),Z2576,Z2576⟩,⟨Z3483,(R Z7247 u64 64),Z3483,Z3483⟩⟩,⟨⟨(R u26 Z875 26),Z4731,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u68 Z1860 68),Z5830,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),(R Z6708 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3716,(R Z7421 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4129 u86 86),Z7558,(R u4 Z145 4)⟩,⟨Z1138,Z5249,Z1138,Z1138⟩,⟨(R u106 Z2177 106),Z6178,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2940 121),(R Z6941 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4368,Z7679,(R u68 Z366 68)⟩,⟨Z1363,Z5487,Z1363,Z1363⟩,⟨Z2347,Z6394,Z2347,Z2347⟩,⟨(R u96 Z3305 96),Z7126,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4606,(R (R Z7784 u40 40) u95 95),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1659,(R Z5694 u114 114),Z1659,Z1659⟩,⟨Z2661,(R (R Z6577 u40 40) u95 95),Z2661,Z2661⟩,⟨Z3534,Z7275,Z3534,Z3534⟩⟩,⟨⟨Z945,(R Z5094 u86 86),Z945,Z945⟩,⟨(R u117 Z1917 117),Z5954,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),(R Z6779 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3762,(R (R Z7444 u80 80) u95 95),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4175 u86 86),(R Z7587 u64 64),(R u68 Z165 68)⟩,⟨(R Z1181 u95 95),Z5284,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2207,Z6238,Z2207,Z2207⟩,⟨(R u57 Z3015 57),Z6996,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4408,(R (R Z7704 u64 64) u95 95),(R u65 Z428 65)⟩,⟨Z1394,Z5528,Z1394,Z1394⟩,⟨(R u48 Z2402 48),Z6453,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3359,(R Z7161 u40 40),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z688 78),Z4635,(R Z7806 u40 40),(R u78 Z688 78)⟩,⟨(R u106 Z1740 106),(R Z5728 u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2698,(R Z6630 u40 40),Z2698,Z2698⟩,⟨Z3589,(R Z7326 u40 40),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z978 4),(R Z5134 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1964,Z6010,Z1964,Z1964⟩,⟨(R u117 Z2843 117),Z6815,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3805,(R Z7471 u80 80),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R (R (R Z7478 u40 40) u64 64) u80 80),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5142 u86 86) u103 103) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1972,(R Z6026 u64 64),Z1972,Z1972⟩,⟨(R Z2881 u64 64),Z6826,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4186 u86 86),(R (R Z7599 u40 40) u95 95),(R u68 Z170 68)⟩,⟨Z1192,Z5291,Z1192,Z1192⟩,⟨Z2215,Z6262,Z2215,Z2215⟩,⟨(R u121 Z3040 121),(R Z7010 u40 40),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4418,(R Z7719 u40 40),(R u78 Z467 78)⟩,⟨(R u96 Z1425 96),(R (R Z5536 u103 103) u114 114),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u48 Z2409 48),(R Z6470 u40 40),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3378,Z7170,Z3378,Z3378⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4647,(R Z7821 u40 40),(R (R u78 Z699 78) u80 80)⟩,⟨Z1770,(R (R Z5741 u103 103) u114 114),Z1770,Z1770⟩,⟨(R (R Z2716 u114 114) u124 124),Z6644,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3596,(R Z7347 u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7511 u64 64),(R u65 Z27 65)⟩,⟨(R u53 Z1030 53),(R (R Z5178 u86 86) u114 114),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6086,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2902,(R (R Z6855 u64 64) u95 95),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z212 65),Z4224,Z7633,(R u65 Z212 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5427,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2237,(R Z6318 u80 80),Z2237,Z2237⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z7047 u40 40),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z543,Z4511,(R Z7742 u40 40),Z543⟩,⟨(R Z1499 u95 95),(R Z5572 u114 114),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),Z6518,(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3428,Z7220,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4707,(R (R Z7842 u40 40) u64 64),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1827 4),(R Z5806 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6674,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3649,(R Z7400 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R Z7536 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z5221,Z1093,Z1093⟩,⟨(R u121 Z2126 121),Z6138,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z6895 u40 40),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4326 u103 103),(R (R Z7659 u64 64) u95 95),(R u79 Z315 79)⟩,⟨(R u26 Z1305 26),(R Z5463 u103 103),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2308,Z6361,Z2308,Z2308⟩,⟨Z3242,Z7092,Z3242,Z3242⟩⟩,⟨⟨(R u68 Z587 68),(R Z4546 u103 103),(R Z7762 u64 64),(R u68 Z587 68)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5672,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2623,Z6556,Z2623,Z2623⟩,⟨Z3495,Z7253,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z5064 u86 86),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1871,(R Z5853 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R Z6730 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3733,(R Z7430 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4142 u86 86),(R Z7565 u64 64),(R u4 Z153 4)⟩,⟨Z1156,(R Z5259 u103 103),Z1156,Z1156⟩,⟨(R u106 Z2183 106),Z6202,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2945 121),Z6964,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4379 u103 103),(R Z7686 u64 64),(R Z384 u80 80)⟩,⟨Z1370,Z5499,Z1370,Z1370⟩,⟨(R u48 Z2362 48),Z6410,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,(R (R Z7139 u40 40) u95 95),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z633 78),Z4615,(R (R Z7790 u64 64) u95 95),(R u78 Z633 78)⟩,⟨(R u65 Z1689 65),Z5703,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z6594 u95 95),Z2667,Z2667⟩,⟨Z3548,(R (R Z7282 u40 40) u64 64),Z3548,Z3548⟩⟩,⟨⟨Z956,(R Z5103 u86 86),Z956,Z956⟩,⟨Z1933,Z5974,Z1933,Z1933⟩,⟨(R u53 Z2809 53),(R Z6789 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3780,(R (R Z7452 u64 64) u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R (R Z7485 u64 64) u80 80),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R (R Z5147 u86 86) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1976,(R Z6042 u80 80),Z1976,Z1976⟩,⟨Z2890,Z6836,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z174 68),Z4195,(R Z7606 u40 40),(R u68 Z174 68)⟩,⟨Z1205,(R Z5302 u114 114),Z1205,Z1205⟩,⟨Z2220,Z6278,Z2220,Z2220⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R Z7022 u40 40),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4478,Z7724,(R Z514 u15 15)⟩,⟨Z1450,(R Z5541 u103 103),Z1450,Z1450⟩,⟨Z2418,Z6478,Z2418,Z2418⟩,⟨Z3385,(R Z7191 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z703 78),(R Z4678 u114 114),Z7827,(R u78 Z703 78)⟩,⟨Z1789,(R Z5746 u103 103),Z1789,Z1789⟩,⟨(R u53 Z2722 53),(R Z6654 u40 40),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3610,(R Z7367 u95 95),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z7518,(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R Z5183 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2082 u112 112),(R Z6099 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2906,(R Z6871 u40 40),Z2906,Z2906⟩⟩,⟨⟨Z228,Z4236,Z7641,Z228⟩,⟨(R u121 Z1276 121),Z5445,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,(R (R Z6328 u40 40) u80 80),Z2241,Z2241⟩,⟨Z3200,Z7065,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z554 4),(R Z4519 u103 103),(R Z7748 u40 40),(R u4 Z554 4)⟩,⟨Z1509,Z5577,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,(R Z7232 u40 40),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),Z4715,Z7849,(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z5813,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R Z6686 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3672,(R Z7408 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3954,(R Z7546 u40 40),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,Z5227,Z1129,Z1129⟩,⟨(R u106 Z2166 106),Z6154,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2933 121),Z6914,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4354,(R Z7672 u64 64),(R u4 Z335 4)⟩,⟨(R (R u26 Z1313 26) u58 58),Z5477,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2319,Z6374,Z2319,Z2319⟩,⟨(R Z3259 u95 95),Z7104,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z618,(R Z4552 u103 103),(R Z7767 u64 64),Z618⟩,⟨(R u96 Z1647 96),Z5678,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2639,Z6561,Z2639,Z2639⟩,⟨Z3503,(R (R Z7259 u40 40) u95 95),Z3503,Z3503⟩⟩,⟨⟨Z928,(R Z5069 u86 86),Z928,Z928⟩,⟨(R u53 Z1888 53),(R Z5859 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2759 53),(R Z6742 u40 40),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3739,(R Z7434 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4165 u86 86) u114 114),Z7575,(R u4 Z157 4)⟩,⟨Z1167,(R Z5264 u103 103),Z1167,Z1167⟩,⟨(R u106 Z2187 106),Z6214,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6976 u40 40),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4398 u114 114),Z7692,(R u1 Z398 1)⟩,⟨Z1387,Z5505,Z1387,Z1387⟩,⟨(R u78 Z2383 78),(R Z6426 u40 40),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3339,Z7150,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z639 79),Z4620,(R (R Z7795 u64 64) u95 95),(R u79 Z639 79)⟩,⟨Z1712,(R (R Z5719 u103 103) u114 114),Z1712,Z1712⟩,⟨(R u60 Z2675 60),(R Z6608 u40 40),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3566,Z7290,Z3566,Z3566⟩⟩,⟨⟨Z966,(R (R Z5109 u86 86) u114 114),Z966,Z966⟩,⟨Z1949,Z5989,Z1949,Z1949⟩,⟨(R u53 Z2819 53),Z6795,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3787,(R (R Z7456 u80 80) u95 95),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R Z7495 u40 40),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z5161 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1998 u40 40),Z6058,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2894,(R Z6842 u40 40),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z181 1),Z4200,(R Z7620 u40 40),(R u1 Z181 1)⟩,⟨(R u96 Z1213 96),Z5308,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2224,(R Z6294 u80 80),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7026 u40 40) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4490 u114 114),(R Z7732 u64 64),(R Z519 u15 15)⟩,⟨Z1471,Z5555,Z1471,Z1471⟩,⟨(R u79 Z2446 79),(R Z6492 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3415,(R Z7200 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z746 79),(R Z4691 u114 114),(R Z7834 u40 40),(R u79 Z746 79)⟩,⟨Z1805,(R Z5790 u114 114),Z1805,Z1805⟩,⟨(R u53 Z2727 53),(R Z6661 u40 40),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3632,(R Z7386 u40 40),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z7523,Z35⟩,⟨(R u117 Z1067 117),(R Z5189 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2100 57),(R Z6110 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2910,Z6875,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z263 78),Z4247,Z7647,(R u78 Z263 78)⟩,⟨(R Z1282 u90 90),Z5452,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u60 (R u48 Z2259 48) 60),(R Z6338 u80 80),(R u60 (R u48 Z2259 48) 60),(R u60 (R u48 Z2259 48) 60)⟩,⟨Z3208,(R Z7075 u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4530 u103 103) u114 114),(R Z7753 u64 64),(R u4 Z561 4)⟩,⟨(R u78 Z1536 78),Z5583,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6538,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,Z7238,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),Z4720,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R Z5826 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z6702,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3683,(R (R Z7414 u80 80) u95 95),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4122 u86 86),(R Z7554 u40 40),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,Z5233,Z1134,Z1134⟩,⟨(R u106 Z2174 106),(R Z6168 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2937 121),(R Z6934 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4365,(R Z7676 u40 40),(R u4 Z346 4)⟩,⟨Z1347,Z5483,Z1347,Z1347⟩,⟨Z2342,Z6386,Z2342,Z2342⟩,⟨Z3292,(R Z7117 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4600 u114 114),(R (R Z7781 u64 64) u95 95),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z5685,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨Z2658,(R Z6568 u64 64),Z2658,Z2658⟩,⟨Z3528,(R Z7266 u40 40),Z3528,Z3528⟩⟩,⟨⟨Z941,(R Z5090 u86 86),Z941,Z941⟩,⟨(R u117 Z1905 117),Z5868,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z6761,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3759,(R Z7441 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4170 u86 86),(R Z7582 u40 40),(R u68 Z162 68)⟩,⟨Z1178,(R Z5279 u114 114),Z1178,Z1178⟩,⟨Z2196,Z6226,Z2196,Z2196⟩,⟨(R u57 Z3012 57),(R Z6991 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,(R (R Z7699 u40 40) u95 95),(R u65 Z421 65)⟩,⟨Z1391,Z5524,Z1391,Z1391⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6442,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3353,Z7156,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z685 78),Z4630,(R Z7803 u40 40),(R u78 Z685 78)⟩,⟨Z1735,(R Z5724 u103 103),Z1735,Z1735⟩,⟨(R u60 Z2683 60),Z6620,(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3575,(R Z7314 u40 40),Z3575,Z3575⟩⟩,⟨⟨Z970,(R Z5129 u86 86),Z970,Z970⟩,⟨Z1961,Z6002,Z1961,Z1961⟩,⟨(R u117 Z2833 117),Z6801,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3800,(R (R (R Z7460 u64 64) u80 80) u95 95),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7506 u40 40),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R Z5167 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2003,(R Z6077 u40 40),Z2003,Z2003⟩,⟨Z2898,(R Z6847 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z202 65),(R Z4212 u103 103),Z7627,(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),(R Z5420 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2232,(R Z6306 u80 80),Z2232,Z2232⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4498,(R Z7737 u95 95),(R u79 Z531 79)⟩,⟨(R Z1495 u95 95),Z5561,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u48 Z2461 48),Z6502,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3422,(R Z7209 u40 40),Z3422,Z3422⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),Z4702,(R Z7838 u40 40),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R Z1816 u103 103),Z5795,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2732 53),(R Z6668 u40 40),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3641,Z7395,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,Z7528,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,Z5214,Z1087,Z1087⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6126,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2922 57),(R Z6882 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4252,(R Z7651 u64 64),(R Z302 u15 15)⟩,⟨(R u26 Z1296 26),(R (R Z5458 u103 103) u114 114),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z6348 u64 64) u80 80),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3233 u64 64),(R (R Z7081 u64 64) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4536 u103 103),(R Z7757 u40 40),(R u68 Z574 68)⟩,⟨Z1568,(R Z5658 u103 103),Z1568,Z1568⟩,⟨(R Z2581 u58 58),(R Z6548 u40 40),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3486,(R Z7248 u95 95),Z3486,Z3486⟩⟩,⟨⟨(R u26 Z879 26),Z4732,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u68 Z1862 68),Z5831,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z6710 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3718,(R Z7423 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4130 u86 86),(R Z7560 u64 64),(R u4 Z146 4)⟩,⟨Z1141,Z5250,Z1141,Z1141⟩,⟨(R u106 Z2178 106),Z6182,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2941 121),(R (R Z6945 u64 64) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4374,(R Z7681 u64 64),(R u68 Z367 68)⟩,⟨Z1364,(R Z5494 u114 114),Z1364,Z1364⟩,⟨Z2348,(R Z6398 u64 64),Z2348,Z2348⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7127 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4607,(R (R Z7785 u40 40) u95 95),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u1 Z1663 1),(R Z5696 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R (R Z6578 u40 40) u95 95),Z2662,Z2662⟩,⟨Z3543,(R Z7277 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z948,(R (R Z5096 u86 86) u114 114),Z948,Z948⟩,⟨(R Z1919 u103 103),Z5958,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2805 u86 86) u114 114),(R Z6781 u80 80),(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3763,(R (R Z7447 u40 40) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4182 u86 86),(R Z7588 u95 95),(R u68 Z166 68)⟩,⟨Z1182,(R Z5286 u114 114),Z1182,Z1182⟩,⟨Z2209,Z6242,Z2209,Z2209⟩,⟨(R u121 Z3036 121),Z6997,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4414,(R Z7706 u40 40),(R u65 Z430 65)⟩,⟨(R u26 Z1397 26),Z5530,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u48 Z2403 48),Z6454,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,(R (R Z7162 u40 40) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z695 78),Z4636,(R (R Z7807 u40 40) u64 64),(R u78 Z695 78)⟩,⟨(R u106 Z1743 106),(R Z5730 u103 103),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2699,(R Z6632 u40 40),Z2699,Z2699⟩,⟨Z3591,Z7329,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z980 4),(R Z5136 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,Z6014,Z1965,Z1965⟩,⟨(R u117 Z2845 117),Z6818,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3806,(R (R Z7474 u40 40) u80 80),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R Z7480 u80 80),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R (R Z5143 u86 86) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,(R Z6028 u64 64),Z1973,Z1973⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6828 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4187 u86 86),(R Z7601 u95 95),(R u68 Z171 68)⟩,⟨Z1195,(R Z5298 u114 114),Z1195,Z1195⟩,⟨Z2216,(R Z6270 u40 40),Z2216,Z2216⟩,⟨(R u121 Z3041 121),(R Z7015 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4419,(R Z7720 u40 40),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u96 Z1426 96),(R Z5537 u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2412,(R Z6471 u40 40),Z2412,Z2412⟩,⟨Z3380,(R Z7171 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4648,(R (R Z7822 u40 40) u64 64),(R (R u78 Z700 78) u80 80)⟩,⟨Z1782,(R (R Z5742 u103 103) u114 114),Z1782,Z1782⟩,⟨(R Z2717 u124 124),Z6646,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3606,Z7350,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z7512,(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R (R Z5179 u86 86) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2079 u103 103),Z6094,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2903,(R Z6863 u40 40),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z213 65),(R Z4230 u114 114),Z7635,(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,(R Z6322 u80 80),Z2238,Z2238⟩,⟨(R (R Z3181 u58 58) u64 64),Z7048,(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨Z546,Z4512,Z7743,Z546⟩,⟨Z1500,(R Z5573 u114 114),Z1500,Z1500⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6520,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3430,(R Z7221 u40 40),Z3430,Z3430⟩⟩,⟨⟨Z811,Z4708,Z7843,Z811⟩,⟨(R u4 Z1828 4),Z5807,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z6678,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3651,(R Z7401 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R (R Z7538 u64 64) u95 95),Z88⟩,⟨Z1098,Z5223,Z1098,Z1098⟩,⟨(R u121 Z2128 121),Z6142,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),(R Z6900 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4327 u103 103),(R Z7661 u40 40),(R u79 Z321 79)⟩,⟨(R (R u26 Z1310 26) u58 58),Z5473,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2313,Z6362,Z2313,Z2313⟩,⟨Z3243,Z7093,Z3243,Z3243⟩⟩,⟨⟨(R u68 Z592 68),(R Z4548 u103 103),Z7763,(R u68 Z592 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5674 u114 114),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2634,Z6557,Z2634,Z2634⟩,⟨Z3498,Z7254,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z5065 u86 86),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u53 Z1874 53),(R Z5855 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R Z6733 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3735,(R Z7431 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4146 u86 86) u103 103),(R Z7566 u64 64),(R u4 Z154 4)⟩,⟨Z1158,(R Z5260 u103 103),Z1158,Z1158⟩,⟨(R u106 Z2184 106),Z6206,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6965 u40 40),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z387,(R Z4380 u103 103),(R Z7687 u64 64),Z387⟩,⟨Z1375,Z5501,Z1375,Z1375⟩,⟨(R u106 Z2379 106),(R Z6414 u95 95),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3327,(R Z7141 u95 95),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z634 78),Z4616,(R Z7791 u95 95),(R u78 Z634 78)⟩,⟨(R u65 Z1698 65),Z5704,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u60 Z2668 60),(R (R Z6598 u64 64) u95 95),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3550,(R Z7286 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z958,(R (R Z5104 u86 86) u103 103),Z958,Z958⟩,⟨Z1942,Z5978,Z1942,Z1942⟩,⟨(R u53 Z2810 53),(R Z6790 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3783,(R (R Z7453 u80 80) u95 95),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3831,(R Z7486 u80 80),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R Z5157 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1990,Z6046,Z1990,Z1990⟩,⟨Z2891,Z6837,Z2891,Z2891⟩⟩,⟨⟨Z175,Z4196,Z7615,Z175⟩,⟨(R Z1206 u32 32),Z5303,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2221,Z6286,Z2221,Z2221⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7023 u40 40),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4481,Z7727,(R Z515 u15 15)⟩,⟨Z1461,Z5551,Z1461,Z1461⟩,⟨Z2439,Z6482,Z2439,Z2439⟩,⟨Z3388,(R (R Z7196 u40 40) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4686 u114 114),(R Z7829 u64 64),(R (R u78 Z704 78) u80 80)⟩,⟨Z1790,(R Z5748 u103 103),Z1790,Z1790⟩,⟨(R u53 Z2724 53),(R Z6656 u40 40),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3611,Z7380,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7520,(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R Z5185 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,(R Z6100 u64 64),Z2083,Z2083⟩,⟨Z2907,(R Z6872 u40 40),Z2907,Z2907⟩⟩,⟨⟨(R Z249 u14 14),Z4238,(R Z7642 u64 64),(R Z249 u14 14)⟩,⟨(R u121 Z1277 121),Z5446,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R Z6329 u80 80),Z2242,Z2242⟩,⟨Z3205,(R Z7068 u80 80),Z3205,Z3205⟩⟩,⟨⟨(R u4 Z555 4),(R Z4520 u103 103),Z7749,(R u4 Z555 4)⟩,⟨(R u26 Z1518 26),Z5579,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6533 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,Z7234,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z843 65),Z4716,(R Z7850 u64 64),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z5816,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z6690,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3675,(R Z7409 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3959,Z7549,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1130,(R Z5229 u114 114),Z1130,Z1130⟩,⟨(R u106 Z2169 106),Z6158,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2934 121),(R Z6916 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4355,(R Z7673 u40 40),(R u4 Z339 4)⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨Z2320,(R Z6377 u40 40),Z2320,Z2320⟩,⟨(R Z3260 u95 95),(R Z7112 u40 40),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z619,Z4590,(R Z7768 u64 64),Z619⟩,⟨(R u96 Z1650 96),Z5679,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2645,Z6562,Z2645,Z2645⟩,⟨Z3505,(R Z7261 u95 95),Z3505,Z3505⟩⟩,⟨⟨Z935,(R Z5071 u86 86),Z935,Z935⟩,⟨(R u53 Z1891 53),(R Z5862 u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2760 53),Z6745,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3741,(R Z7437 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4166 u86 86) u114 114),Z7576,(R u4 Z158 4)⟩,⟨Z1174,(R Z5266 u103 103),Z1174,Z1174⟩,⟨(R u106 Z2188 106),Z6218,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z6977,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4400 u114 114),Z7694,(R u1 Z401 1)⟩,⟨(R Z1388 u95 95),Z5508,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u78 Z2384 78),(R Z6428 u40 40),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3341,(R Z7151 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z641 79),(R Z4625 u114 114),(R (R Z7796 u64 64) u95 95),(R u79 Z641 79)⟩,⟨Z1718,(R Z5720 u103 103),Z1718,Z1718⟩,⟨(R u60 Z2677 60),Z6610,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3568,(R Z7292 u64 64),Z3568,Z3568⟩⟩,⟨⟨Z967,(R Z5111 u86 86),Z967,Z967⟩,⟨Z1952,Z5990,Z1952,Z1952⟩,⟨(R u53 Z2820 53),Z6796,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3789,(R (R Z7457 u80 80) u95 95),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,Z7498,(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z5163 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1999 u40 40),Z6061,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2895,Z6843,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z186 1),Z4206,(R Z7621 u40 40),(R u1 Z186 1)⟩,⟨(R u96 Z1216 96),Z5309,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2225,(R Z6298 u80 80),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4492 u114 114),(R Z7733 u95 95),(R u79 Z525 79)⟩,⟨Z1472,Z5557,Z1472,Z1472⟩,⟨(R (R Z2448 u103 103) u112 112),Z6493,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3417,(R (R Z7201 u64 64) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),(R Z4692 u114 114),(R Z7835 u40 40),(R u79 Z749 79)⟩,⟨(R Z1813 u103 103),Z5791,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2728 53),(R Z6662 u40 40),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3633,(R (R Z7387 u40 40) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R Z7525 u40 40),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5192 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2102 57),Z6114,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2911,(R Z6877 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z269 78),Z4248,Z7648,(R u78 Z269 78)⟩,⟨(R u26 Z1290 26),Z5453,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u60 (R u48 Z2261 48) 60),(R Z6342 u80 80),(R u60 (R u48 Z2261 48) 60),(R u60 (R u48 Z2261 48) 60)⟩,⟨Z3209,(R (R Z7076 u40 40) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4532 u103 103) u114 114),(R Z7754 u40 40),(R u4 Z563 4)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5586,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6541,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R Z7242 u40 40),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),Z4729,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),(R Z5827 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z6704,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3684,(R (R Z7417 u40 40) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4123 u86 86),(R Z7555 u40 40),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z5234,Z1135,Z1135⟩,⟨(R u106 Z2175 106),Z6170,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2938 121),(R Z6935 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4366,(R (R Z7677 u40 40) u64 64),(R u4 Z351 4)⟩,⟨Z1349,Z5484,Z1349,Z1349⟩,⟨Z2344,Z6390,Z2344,Z2344⟩,⟨(R u96 Z3294 96),(R Z7122 u40 40),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4604,(R (R Z7782 u40 40) u95 95),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z5686,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨Z2659,(R Z6570 u95 95),Z2659,Z2659⟩,⟨Z3530,Z7269,Z3530,Z3530⟩⟩,⟨⟨Z943,(R (R Z5091 u86 86) u103 103),Z943,Z943⟩,⟨(R u117 Z1907 117),Z5871,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2781 117),(R Z6763 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3760,(R Z7442 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4171 u86 86),Z7585,(R u68 Z163 68)⟩,⟨(R Z1179 u95 95),Z5280,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2198,(R Z6230 u64 64),Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z6992 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4406,(R Z7701 u95 95),(R u65 Z424 65)⟩,⟨(R Z1392 u95 95),(R Z5526 u114 114),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u78 Z2394 78),(R Z6446 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3355,(R Z7159 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z686 78),Z4632,(R Z7804 u40 40),(R u78 Z686 78)⟩,⟨(R Z1736 u42 42),(R (R Z5726 u103 103) u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u60 Z2684 60),Z6622,(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3577,Z7317,Z3577,Z3577⟩⟩,⟨⟨(R u4 Z973 4),(R Z5130 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,(R Z6006 u40 40),Z1962,Z1962⟩,⟨(R u117 Z2834 117),Z6803,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3801,(R (R Z7462 u40 40) u80 80),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,Z7507,(R u65 Z24 65)⟩,⟨Z1018,(R Z5168 u86 86),Z1018,Z1018⟩,⟨Z2068,(R Z6078 u40 40),Z2068,Z2068⟩,⟨Z2899,(R (R Z6850 u40 40) u95 95),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z206 65),Z4219,(R Z7629 u64 64),(R u65 Z206 65)⟩,⟨(R Z1231 u86 86),Z5423,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2233,(R Z6309 u80 80),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4500,(R Z7738 u95 95),(R u79 Z532 79)⟩,⟨(R Z1496 u95 95),Z5562,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u48 Z2467 48),(R Z6510 u40 40),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3424,Z7212,Z3424,Z3424⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),Z4703,(R (R Z7839 u40 40) u64 64),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R Z1817 u103 103),(R Z5802 u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2735 53),(R (R Z6669 u40 40) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3642,(R Z7396 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R Z7530 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z5217,Z1088,Z1088⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6129,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2926 57),(R Z6883 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4315,(R (R Z7654 u40 40) u95 95),(R Z303 u15 15)⟩,⟨(R u26 Z1299 26),(R Z5459 u103 103),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨(R Z3234 u64 64),Z7084,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4538 u103 103),(R (R Z7758 u40 40) u64 64),(R u68 Z580 68)⟩,⟨Z1571,(R Z5659 u103 103),Z1571,Z1571⟩,⟨(R Z2582 u58 58),Z6549,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3488,Z7250,Z3488,Z3488⟩⟩,⟨⟨(R u26 Z882 26),(R Z5058 u86 86),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1863 68),Z5833,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),(R Z6716 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3719,(R Z7424 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4131 u86 86),Z7561,(R u4 Z147 4)⟩,⟨Z1143,(R Z5252 u114 114),Z1143,Z1143⟩,⟨(R u106 Z2180 106),Z6186,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2942 121),(R Z6953 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4376,Z7682,(R u68 Z372 68)⟩,⟨Z1365,(R Z5495 u114 114),Z1365,Z1365⟩,⟨(R u48 Z2350 48),Z6402,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,(R Z7131 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4608,(R (R (R Z7786 u40 40) u64 64) u95 95),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u1 Z1668 1),(R Z5697 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2663,(R (R Z6580 u40 40) u95 95),Z2663,Z2663⟩,⟨Z3545,(R Z7278 u40 40),Z3545,Z3545⟩⟩,⟨⟨Z950,(R Z5098 u86 86),Z950,Z950⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨Z2806,(R Z6782 u80 80),Z2806,Z2806⟩,⟨Z3775,(R Z7448 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4183 u86 86),(R Z7591 u40 40),(R u68 Z167 68)⟩,⟨Z1183,Z5287,Z1183,Z1183⟩,⟨Z2210,Z6246,Z2210,Z2210⟩,⟨(R u121 Z3037 121),(R Z7000 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z436,Z4415,Z7710,Z436⟩,⟨(R u60 (R u26 Z1398 26) 60),Z5531,(R u60 (R u26 Z1398 26) 60),(R u60 (R u26 Z1398 26) 60)⟩,⟨(R u48 Z2404 48),(R Z6458 u95 95),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3373,Z7164,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z696 78),Z4642,Z7809,(R u78 Z696 78)⟩,⟨(R u106 Z1749 106),(R Z5731 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6634,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3593,Z7335,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z982 4),(R Z5137 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,Z6018,Z1966,Z1966⟩,⟨(R u117 Z2847 117),Z6821,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3808,(R (R Z7475 u40 40) u80 80),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3828,(R (R Z7482 u64 64) u80 80),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R (R Z5144 u86 86) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨(R (R Z2884 u40 40) u64 64),Z6831,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4188 u86 86),(R Z7602 u95 95),(R u68 Z172 68)⟩,⟨Z1198,(R Z5299 u114 114),Z1198,Z1198⟩,⟨Z2217,(R Z6272 u40 40),Z2217,Z2217⟩,⟨(R u60 Z3072 60),Z7018,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4420,(R Z7721 u40 40),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5538 u103 103),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2413,(R Z6472 u40 40),Z2413,Z2413⟩,⟨Z3382,(R Z7172 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4674 u114 114),Z7824,(R (R u78 Z701 78) u80 80)⟩,⟨Z1787,(R Z5743 u103 103),Z1787,Z1787⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6650 u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3608,(R Z7352 u64 64),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7514,(R u65 Z29 65)⟩,⟨(R u53 Z1033 53),(R (R Z5181 u86 86) u114 114),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6097 u64 64),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z2904,Z6866,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z214 65),Z4234,(R Z7637 u40 40),(R u65 Z214 65)⟩,⟨(R u57 Z1250 57),Z5430,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2239,(R (R Z6325 u40 40) u80 80),Z2239,Z2239⟩,⟨(R Z3182 u64 64),Z7051,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4517 u103 103),Z7744,(R u4 Z548 4)⟩,⟨(R u26 Z1505 26),(R Z5575 u114 114),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z6521,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3441,Z7224,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),Z4713,(R Z7845 u64 64),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z5809,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3670,(R (R Z7402 u80 80) u95 95),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3907,(R Z7540 u40 40),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R Z5224 u103 103),Z1100,Z1100⟩,⟨(R u106 Z2163 106),(R Z6146 u40 40),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2931 121),Z6907,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4340,(R Z7666 u64 64),(R Z330 u103 103)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5475 u114 114),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2316,(R Z6366 u95 95),Z2316,Z2316⟩,⟨Z3245,(R Z7094 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R Z595 u80 80),(R Z4550 u103 103),Z7764,(R Z595 u80 80)⟩,⟨(R u96 Z1643 96),Z5675,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2635,Z6558,Z2635,Z2635⟩,⟨Z3500,Z7255,Z3500,Z3500⟩⟩,⟨⟨Z917,(R (R Z5067 u86 86) u114 114),Z917,Z917⟩,⟨(R u53 Z1879 53),(R Z5856 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z6734,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3737,(R Z7432 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4154 u86 86),Z7567,(R u4 Z155 4)⟩,⟨Z1161,(R (R Z5262 u103 103) u114 114),Z1161,Z1161⟩,⟨(R u106 Z2185 106),(R Z6210 u40 40),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6970 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u1 Z389 1),Z4388,(R Z7688 u95 95),(R u1 Z389 1)⟩,⟨Z1377,Z5502,Z1377,Z1377⟩,⟨(R u106 Z2380 106),Z6418,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3331,(R Z7142 u95 95),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z635 78),Z4618,(R (R Z7793 u64 64) u95 95),(R u78 Z635 78)⟩,⟨(R u65 Z1700 65),Z5707,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 Z2671 60),Z6602,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3563,Z7287,Z3563,Z3563⟩⟩,⟨⟨Z961,(R Z5106 u86 86),Z961,Z961⟩,⟨(R Z1945 u40 40),Z5982,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2817 53),(R (R Z6792 u64 64) u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3784,(R (R Z7454 u80 80) u95 95),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R (R Z7487 u64 64) u80 80),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R (R Z5159 u86 86) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1995,Z6050,Z1995,Z1995⟩,⟨Z2892,(R Z6838 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z176 1),Z4198,(R Z7617 u64 64),(R u1 Z176 1)⟩,⟨(R Z1207 u32 32),Z5305,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2222,(R Z6290 u64 64),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7024 u40 40),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z517,Z4482,Z7728,Z517⟩,⟨Z1469,(R Z5553 u114 114),Z1469,Z1469⟩,⟨(R u79 Z2440 79),Z6486,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3412,(R Z7197 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),(R Z4689 u114 114),(R Z7831 u64 64),(R u79 Z742 79)⟩,⟨Z1794,(R Z5749 u103 103),Z1794,Z1794⟩,⟨(R u53 Z2725 53),(R Z6658 u40 40),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3613,(R Z7383 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z7521 u64 64),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R Z5186 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2095 57),Z6102,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,(R (R Z6873 u40 40) u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z250 u14 14),Z4239,(R Z7643 u95 95),(R Z250 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5448 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u60 (R u48 Z2248 48) 60),(R Z6330 u80 80),(R u60 (R u48 Z2248 48) 60),(R u60 (R u48 Z2248 48) 60)⟩,⟨Z3206,(R Z7071 u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z557 4),(R Z4522 u103 103),Z7750,(R u4 Z557 4)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5580,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6534 u95 95),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3469,Z7235,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z845 65),Z4718,(R Z7851 u64 64),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z5823 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z6694,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3680,(R (R Z7410 u64 64) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3967,(R Z7552 u40 40),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1131,Z5230,Z1131,Z1131⟩,⟨(R u106 Z2171 106),Z6162,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2935 121),(R Z6931 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4362,(R Z7674 u40 40),(R u4 Z340 4)⟩,⟨Z1344,Z5480,Z1344,Z1344⟩,⟨Z2321,(R Z6378 u40 40),Z2321,Z2321⟩,⟨(R Z3261 u95 95),Z7115,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4592,(R (R Z7770 u40 40) u95 95),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z5681 u114 114),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨Z2648,(R Z6565 u64 64),Z2648,Z2648⟩,⟨Z3506,(R Z7262 u95 95),Z3506,Z3506⟩⟩,⟨⟨Z938,(R Z5072 u86 86),Z938,Z938⟩,⟨Z1893,Z5864,Z1893,Z1893⟩,⟨(R u53 Z2761 53),(R Z6747 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3756,(R (R Z7438 u40 40) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4167 u86 86) u114 114),(R Z7577 u64 64),(R u68 Z160 68)⟩,⟨(R Z1176 u95 95),(R Z5267 u103 103),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2189,Z6222,Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R Z6981 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4401,Z7695,(R u65 Z415 65)⟩,⟨(R Z1389 u95 95),(R Z5521 u103 103),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2391 106),Z6430,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3351,(R Z7152 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z683 78),(R Z4626 u114 114),(R Z7797 u40 40),(R u78 Z683 78)⟩,⟨Z1724,(R Z5721 u103 103),Z1724,Z1724⟩,⟨(R u60 Z2680 60),Z6614,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3570,(R (R Z7301 u40 40) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z968,(R Z5113 u86 86),Z968,Z968⟩,⟨Z1954,(R Z5994 u95 95),Z1954,Z1954⟩,⟨(R u53 Z2821 53),Z6798,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3792,(R (R Z7458 u80 80) u95 95),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,Z7501,(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R Z5164 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2000 u40 40),Z6070,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2896,Z6844,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z192 1),(R Z4210 u103 103),(R (R Z7622 u40 40) u64 64),(R u1 Z192 1)⟩,⟨(R u96 Z1217 96),Z5312,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2226,(R Z6302 u80 80),Z2226,Z2226⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7031,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4494,(R (R Z7735 u40 40) u95 95),(R u79 Z526 79)⟩,⟨Z1473,Z5558,Z1473,Z1473⟩,⟨(R u48 Z2455 48),Z6494,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3418,Z7204,Z3418,Z3418⟩⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),Z4694,(R (R Z7836 u40 40) u64 64),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨(R Z1814 u103 103),Z5792,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2729 53),(R Z6664 u40 40),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3635,Z7389,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,Z7526,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5211 u103 103),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6118,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2920 57),Z6878,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4250,Z7649,(R Z277 u86 86)⟩,⟨(R u26 Z1293 26),(R Z5455 u103 103),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u106 Z2270 106),(R (R Z6345 u64 64) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3211,(R Z7077 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z564 4),(R Z4534 u103 103),(R Z7755 u40 40),(R u4 Z564 4)⟩,⟨Z1564,(R Z5654 u103 103),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6545 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,Z7243,Z3475,Z3475⟩⟩,⟨⟨Z859,Z4730,Z859,Z859⟩,⟨(R u68 Z1859 68),Z5828,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R Z6706 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3686,(R Z7420 u80 80),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4124 u86 86),(R (R Z7556 u40 40) u64 64),(R u4 Z144 4)⟩,⟨Z1137,(R Z5247 u103 103),Z1137,Z1137⟩,⟨(R u106 Z2176 106),(R Z6174 u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2939 121),(R (R Z6940 u40 40) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4367,Z7678,(R u68 Z361 68)⟩,⟨Z1358,Z5486,Z1358,Z1358⟩,⟨Z2346,Z6392,Z2346,Z2346⟩,⟨(R u96 Z3299 96),Z7123,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4605,(R (R Z7783 u40 40) u95 95),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z5693 u114 114),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2660,(R Z6574 u95 95),Z2660,Z2660⟩,⟨Z3531,(R Z7272 u40 40),Z3531,Z3531⟩⟩,⟨⟨Z944,(R Z5093 u86 86),Z944,Z944⟩,⟨(R u117 Z1914 117),Z5914,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2782 117),Z6776,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3761,(R (R Z7443 u64 64) u80 80),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4174 u86 86),Z7586,(R u68 Z164 68)⟩,⟨(R Z1180 u95 95),Z5283,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2204,(R Z6234 u80 80),Z2204,Z2204⟩,⟨(R u57 Z3014 57),(R Z6995 u40 40),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4407,(R Z7702 u95 95),(R u65 Z427 65)⟩,⟨(R Z1393 u95 95),Z5527,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2401,Z6450,Z2401,Z2401⟩,⟨Z3357,(R Z7160 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z687 78),Z4634,(R Z7805 u40 40),(R u78 Z687 78)⟩,⟨(R Z1738 u42 42),(R Z5727 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2689,(R Z6626 u64 64),Z2689,Z2689⟩,⟨Z3579,Z7322,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5132 u86 86) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R Z6008 u40 40),Z1963,Z1963⟩,⟨(R u117 Z2836 117),(R Z6805 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3803,(R (R Z7468 u40 40) u80 80),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7509,(R u65 Z25 65)⟩,⟨Z1023,(R Z5170 u86 86),Z1023,Z1023⟩,⟨Z2072,(R Z6080 u40 40),Z2072,Z2072⟩,⟨Z2900,(R Z6852 u95 95),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z207 65),Z4220,(R Z7631 u64 64),(R u65 Z207 65)⟩,⟨Z1235,(R Z5425 u114 114),Z1235,Z1235⟩,⟨Z2234,(R Z6310 u80 80),Z2234,Z2234⟩,⟨Z3158,(R Z7038 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z535,Z4506,(R Z7739 u95 95),Z535⟩,⟨(R Z1497 u95 95),Z5564,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),(R Z6512 u40 40),(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3425,Z7213,Z3425,Z3425⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),Z4704,(R Z7840 u40 40),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨Z1818,(R Z5803 u114 114),Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R (R Z6670 u40 40) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3644,(R Z7398 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R (R Z7533 u40 40) u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,Z5218,Z1090,Z1090⟩,⟨(R u121 Z2121 121),Z6130,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),(R Z6886 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z304,Z4316,(R Z7656 u95 95),Z304⟩,⟨(R u26 Z1300 26),(R Z5460 u103 103),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2299,Z6354,Z2299,Z2299⟩,⟨(R Z3235 u64 64),Z7087,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4539 u103 103),Z7759,(R u68 Z581 68)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5661 u103 103),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2585 u58 58),Z6553,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3489,(R Z7251 u40 40),Z3489,Z3489⟩⟩,⟨⟨Z887,(R Z5059 u86 86),Z887,Z887⟩,⟨(R u68 Z1864 68),Z5834,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z6719,Z2753,Z2753⟩,⟨Z3721,(R (R Z7428 u40 40) u80 80),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4134 u86 86),Z7562,(R u4 Z150 4)⟩,⟨Z1146,Z5254,Z1146,Z1146⟩,⟨(R u106 Z2181 106),Z6190,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2943 121),(R Z6958 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4377 u103 103),(R Z7684 u64 64),(R u68 Z373 68)⟩,⟨Z1367,(R Z5497 u114 114),Z1367,Z1367⟩,⟨(R u48 Z2351 48),Z6406,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3319,Z7134,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z631 78),Z4613,(R Z7787 u95 95),(R u78 Z631 78)⟩,⟨(R u1 Z1672 1),Z5698,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z6582 u95 95),Z2665,Z2665⟩,⟨Z3546,(R Z7280 u40 40),Z3546,Z3546⟩⟩,⟨⟨Z952,(R Z5100 u86 86),Z952,Z952⟩,⟨Z1929,Z5966,Z1929,Z1929⟩,⟨(R u53 Z2807 53),(R Z6783 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3776,(R Z7449 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4184 u86 86),Z7594,(R u68 Z168 68)⟩,⟨Z1186,Z5288,Z1186,Z1186⟩,⟨Z2212,Z6250,Z2212,Z2212⟩,⟨(R u121 Z3038 121),(R (R Z7003 u40 40) u95 95),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z440,Z4416,Z7715,Z440⟩,⟨(R u60 (R u26 Z1409 26) 60),(R Z5533 u103 103),(R u60 (R u26 Z1409 26) 60),(R u60 (R u26 Z1409 26) 60)⟩,⟨(R u48 Z2406 48),Z6462,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3375,Z7167,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z697 78),Z4644,Z7812,(R u78 Z697 78)⟩,⟨(R Z1761 u114 114),(R (R Z5738 u103 103) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6638,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3594,Z7340,Z3594,Z3594⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5139 u86 86) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1969,Z6020,Z1969,Z1969⟩,⟨Z2859,(R Z6823 u40 40),Z2859,Z2859⟩,⟨Z3809,(R (R Z7476 u40 40) u80 80),Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36847 ok36847)
