import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38835 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227961) (lf 8191183115727181119514) (lf 155653)) (node (lf 127005875314855) (lf 136348502523990) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311491) (lf 14630649946) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117020816129425608) (lf 720654007852498958) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1646737) (lf 3457383) (lf 1153029267484344352) (lf 1646737)) (node (lf 792728653582860428) (lf 1008918473160097822) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062962225558880396) (lf 139646433362006) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 114358739238926) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 139646903238686) (lf 8560262118987189125158) (lf 1204243)) (node (lf 31339638579237) (lf 11677859886) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 1022425977131155478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956054201) (lf 1044931877552914452) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18144022421519) (lf 13690830853) (lf 114362497417276) (lf 18144022421519)) (node (lf 1116994424628740248) (lf 12214517814) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1153045214564909264) (lf 127550328954940) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211529) (lf 6789194535126662774806) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3227973) (lf 6125057710773940551712) (lf 1204359)) (node (lf 3825541157) (lf 125353251962980) (lf 3825541157) (lf 3825541157)) (node (lf 126457260597382) (lf 136354877866086) (lf 126457260597382) (lf 126457260597382)) (node (lf 1007659) (lf 7305586271203111387150) (lf 1007659) (lf 1007659))) (node (node (lf 11476787339) (lf 3457393) (lf 1153049058693939232) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 119854284357662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1144039658134306916) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 972891878251495438) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 47832447049751) (lf 95666571952174) (lf 7969876242132420296752) (lf 47832447049751)) (node (lf 12349513892) (lf 981880383795314734) (lf 12349513892) (lf 12349513892)) (node (lf 1567320846489067610) (lf 87967574491168) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329235005) (lf 118761215164436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572064459407374) (lf 15301640199) (lf 140753058463804) (lf 86441664369572064459407374)) (node (lf 105015911211163) (lf 9298276005921082507318) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280644) (lf 17181728976) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 882787994900594710) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1351813) (lf 3408215) (lf 6789194540624220913696) (lf 1351813)) (node (lf 3154485291) (lf 94563771711518) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 9298194953222417596492) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 6789122473134578204686) (lf 1941613) (lf 1941613))) (node (node (lf 13758505101) (lf 3187075) (lf 936857585150640164) (lf 13758505101)) (node (lf 1450033) (lf 810742496161595436) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 124808529543180) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 82467398795284) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 981883683739484212) (lf 1153049059767681072) (lf 5972959257)) (node (lf 135802505339063) (lf 125356405981236) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451407) (lf 1022413883576811558) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358953199) (lf 7305604289999667413014) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12013838499) (lf 17046741118) (lf 1044949475913433156) (lf 12013838499)) (node (lf 34638576148511) (lf 1135009369001164858) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563297027211302) (lf 936831195260567564) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178789) (lf 936857584211116054) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3244381) (lf 8560118000500578123808) (lf 335889)) (node (lf 33538124898341) (lf 1035927976698888222) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 1135030259721961550) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906480301) (lf 936839991487938574) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 95666571690014) (lf 936849888703348774) (lf 1140973581)) (node (lf 97318323159184) (lf 94565516886060) (lf 97318323159184) (lf 97318323159184)) (node (lf 12691900407449987498008) (lf 124805575901204) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781943) (lf 972865486348091412) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 100064618528822) (lf 999913478834339896) (lf 14698111123)) (node (lf 66524279136309) (lf 1144013269855027252) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690051105) (lf 101161714024504) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224751841) (lf 8191075027137100775446) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125905692598437) (lf 126452763508814) (lf 127557308317788) (lf 125905692598437)) (node (lf 139650796044462) (lf 15435874382) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642343) (lf 8560117989505461846028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 1153043560464629782) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 936853186432974874) (lf 548871)) (node (lf 127005875364007) (lf 1008926172224684122) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 125359358771296) (lf 15369576645) (lf 15369576645)) (node (lf 1117020816129196200) (lf 972855590743343118) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7379454317793767374980) (lf 3260777) (lf 972891879459455008) (lf 7379454317793767374980)) (node (lf 1062944631225090188) (lf 123151745400862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920480632667160590) (lf 9298167939321234718810) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1657386792662171696) (lf 140747018305550) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403111059) (lf 11543830572) (lf 936849889374437424) (lf 10403111059)) (node (lf 33538930286613) (lf 8043699246124900122670) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610245066907) (lf 1130525562327777302) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153058410315055288) (lf 140749836845076) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 52229017165839) (lf 1089614) (lf 118761215164476) (lf 52229017165839)) (node (lf 1531963) (lf 126456051843126) (lf 1531963) (lf 1531963)) (node (lf 9445746397715736690848) (lf 124808529952830) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326217) (lf 7969786155846221561878) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3162439) (lf 7231862355198526914592) (lf 1335435)) (node (lf 7046897705) (lf 1144039658738401380) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 16912449648) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 8559964868217642598414) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 792723700545093668) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 1035951066443415582) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728707) (lf 16845135932) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 140751448162318) (lf 2056403) (lf 2056403))) (node (node (lf 819738705199775878) (lf 1035923580867362862) (lf 972891880533196848) (lf 819738705199775878)) (node (lf 31339772698647) (lf 1035923579323858990) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690034767) (lf 1044959918857977888) (lf 53332690034767) (lf 53332690034767)) (node (lf 14020088513050138345532) (lf 17181573140) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1297054836638023696) (lf 15435874311) (lf 999913479236993086) (lf 1297054836638023696)) (node (lf 1126002723126591642) (lf 119859250413626) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307766132901) (lf 140754334498910) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 999881586957058070) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3178841) (lf 792721501521838112) (lf 188423)) (node (lf 11611234467) (lf 918829986595848222) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 119852807929934) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 7305631307199385174030) (lf 7584194605) (lf 7584194605))) (node (node (lf 43432789811215) (lf 3416479) (lf 1044949473765949476) (lf 43432789811215)) (node (lf 62125695672361) (lf 11543363628) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 1022405085873045518) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 1044917583901540372) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877015) (lf 1026919680013271092) (lf 140749836877880) (lf 14563877015)) (node (lf 100617327796375) (lf 138550545711156) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641437727) (lf 114360350171174) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304358887615) (lf 1153006177068728342) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8338730055520019054755) (lf 981896877879017548) (lf 114362497597510) (lf 8338730055520019054755)) (node (lf 69823216705567) (lf 119860458373196) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108608413863) (lf 1153003977374351372) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 1153030366324899862) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3408225) (lf 87967104729120) (lf 598057)) (node (lf 33538393350157) (lf 13690830878) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124504285601153036) (lf 126451354222670) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523751535) (lf 792711603769704462) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 245767) (lf 1044926379994873894) (lf 3288473613)) (node (lf 3959873587) (lf 810743595673223214) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 6644269076) (lf 16711950553) (lf 16711950553)) (node (lf 66527500640313) (lf 140748226035732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 981886983751221386) (lf 100064484524086) (lf 8560262128882793775160) (lf 981886983751221386)) (node (lf 11511025036863824265240) (lf 8486529193584326639668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1585320401457348640) (lf 124808529903672) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 141304291885280) (lf 738672806287671318) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 8412490009117514285188) (lf 136348368306254) (lf 140753059315816) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 17046683726) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1153025967607234572) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260721) (lf 7010483408616565243930) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 114359544807450) (lf 286739)) (node (lf 8486322024707362447494) (lf 119855693824090) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 47834058006599) (lf 138553498501216) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007725) (lf 5682272792713718054926) (lf 1007725) (lf 1007725))) (node (node (lf 2885787659) (lf 3391851) (lf 140751448309792) (lf 2885787659)) (node (lf 34637904994347) (lf 139646433083422) (lf 34637904994347) (lf 34637904994347)) (node (lf 123709085556937) (lf 1135026961187209306) (lf 123709085556937) (lf 123709085556937)) (node (lf 958547) (lf 1153025967741452302) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 1026915281966759980) (lf 855780690384879664) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 1026916379263615022) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1126021967331803290) (lf 1022425977399590938) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1040507) (lf 17180360724) (lf 1040507) (lf 1040507))) (node (node (lf 52228882915351) (lf 14630821978) (lf 17181573180) (lf 52228882915351)) (node (lf 32439015923739) (lf 139650191573046) (lf 32439015923739) (lf 32439015923739)) (node (lf 811075) (lf 999907975571947590) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 7010591492808599076886) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3391821) (lf 1153011675298037792) (lf 1597603)) (node (lf 15637749927) (lf 1135033558995271782) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 139654889193596) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 7010456380421731205134) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 936849888569131044) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 125351842578462) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564352197) (lf 1022401787203895308) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 140747018567694) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 12080021509) (lf 140751448440880) (lf 1677910037)) (node (lf 93696104703966975552176150) (lf 9297978767246163886132) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 69825498701911) (lf 1022418281489170468) (lf 69825498701911) (lf 69825498701911)) (node (lf 140754468946156) (lf 1044957166320730132) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1297089471455625232) (lf 16643981317) (lf 1153040264614051902) (lf 1297089471455625232)) (node (lf 68723570860077) (lf 12483166266) (lf 68723570860077) (lf 68723570860077)) (node (lf 1062977070778040484) (lf 936826797213990924) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293463) (lf 936853186164539414) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3293529) (lf 828750296393383968) (lf 1237127)) (node (lf 12550791339) (lf 98961281417246) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 138546787303502) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 8560009904213916385294) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370651179753903570950) (lf 3539325) (lf 999889283538714660) (lf 81605370651179753903570950)) (node (lf 11216124826914795094032) (lf 125355869110316) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038389123694614) (lf 114358739558414) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 738678302235164692) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1116991671687872519) (lf 1153025970560024632) (lf 1269787)) (node (lf 7010591510958326464662) (lf 9298077846437966217268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139653010940122) (lf 140754334040102) (lf 139653010940122) (lf 139653010940122)) (node (lf 9445881521099734106334) (lf 6789122477532624715798) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274378863047984037892) (lf 1117004866700378188) (lf 1153040265150922822) (lf 88255274378863047984037892)) (node (lf 69823216607263) (lf 13691125836) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266394278) (lf 1153009474932572172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 1044949472826425366) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384583) (lf 3375461) (lf 855771896305139744) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 15033171998) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1135043453861691470) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 1153018271159943182) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 9060401182) (lf 8560145025396877279270) (lf 11879456911)) (node (lf 12148170899) (lf 102266258800686) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930377) (lf 15235416084) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643491687329514818043960) (lf 792724797103849492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1310874) (lf 12483338298) (lf 1153043562746331192) (lf 1310874)) (node (lf 101717107974313) (lf 9150620987438333214772) (lf 101717107974313) (lf 101717107974313)) (node (lf 123710025179297) (lf 140754334187576) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195139) (lf 747680005542428694) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 139647037456462) (lf 1153049062452035672) (lf 1368103)) (node (lf 8338874188302428700867) (lf 15435874390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 999913475881549836) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522869) (lf 8191075029336124031002) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 8191327230915257237530) (lf 1204357)) (node (lf 3288670247) (lf 1026943869269082208) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 136354743648356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 6789077437138304417806) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3285391) (lf 999887084515459104) (lf 10403029131)) (node (lf 34637904994319) (lf 136347495612446) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912656949392) (lf 1026943867859796064) (lf 114912656949392) (lf 114912656949392)) (node (lf 974899) (lf 936857583674245134) (lf 974899) (lf 974899))) (node (node (lf 1243022085866012676) (lf 1144008872412823596) (lf 936853187909369904) (lf 1243022085866012676)) (node (lf 101167217918116) (lf 1144009971320078382) (lf 101167217918116) (lf 101167217918116)) (node (lf 68725987057755) (lf 1022408385615937568) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089211) (lf 114362363183124) (lf 2089211) (lf 2089211))) (node (node (lf 34636696838159) (lf 15033475168) (lf 122052099670076) (lf 34636696838159)) (node (lf 94905178115550791936065562) (lf 9150566945342316298294) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859779) (lf 122059750137950) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 8191183113528157863958) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3408207) (lf 7305658338692754096160) (lf 172037)) (node (lf 12416589993) (lf 1135043454599921784) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 9298140910026889052236) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 8191048001141289992206) (lf 1859755) (lf 1859755))) (node (node (lf 11610988683) (lf 3424633) (lf 90166127984676) (lf 11610988683)) (node (lf 8781442908838841073806) (lf 138546787516446) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1720516) (lf 1022413881831981068) (lf 1720516) (lf 1720516)) (node (lf 8121131061) (lf 720658405899026452) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797333) (lf 918833288956182580) (lf 999895880608481328) (lf 2214797333)) (node (lf 101717107957927) (lf 12080234548) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701855) (lf 124808529739812) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093884496544902529086) (lf 6493947550754970746902) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1335331) (lf 16912449541) (lf 936857587298123844) (lf 1335331)) (node (lf 1423205656064114732) (lf 102262098214970) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1892455) (lf 114358604693516) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 1153025968278323222) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335879) (lf 3440987) (lf 936849888300695584) (lf 335879)) (node (lf 6862972516324592599178) (lf 918834384642424862) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981896882577490058) (lf 1135026961187029070) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676941) (lf 1153011674090078222) (lf 15906676941) (lf 15906676941))) (node (node (lf 79174434898054) (lf 3441023) (lf 8191147093527231856678) (lf 79174434898054)) (node (lf 97318457409704) (lf 138550008840236) (lf 97318457409704) (lf 97318457409704)) (node (lf 66526426882121) (lf 140754333843470) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 87964957016084) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404224882845061103626) (lf 12214919222) (lf 8191246182614638837816) (lf 10404224882845061103626)) (node (lf 9076653869361651826838) (lf 1116991671688085556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17047486687) (lf 999895880944042032) (lf 17047486687) (lf 17047486687)) (node (lf 9408965512754617893054) (lf 7305631311597431685142) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413499043) (lf 119855693643854) (lf 999917878491463768) (lf 99517413499043)) (node (lf 140200551833775) (lf 704590) (lf 140200551833775) (lf 140200551833775)) (node (lf 1908841) (lf 7010555458514021908492) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 1153040261929697302) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384581) (lf 3539301) (lf 7305793446681575456800) (lf 1384581)) (node (lf 97318390243469) (lf 16643981342) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 123152819290198) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 8191183109130111352846) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 8926396446) (lf 114360350113830) (lf 14026940557)) (node (lf 12550824099) (lf 119858445107246) (lf 12550824099) (lf 12550824099)) (node (lf 52233044189211) (lf 138004279394324) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905775456441) (lf 891809487940616212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18144022454295) (lf 1008908580038639674) (lf 999903577189630012) (lf 18144022454295)) (node (lf 136901614280873) (lf 837769591484006454) (lf 136901614280873) (lf 136901614280873)) (node (lf 141302345441489) (lf 13959454780) (lf 141302345441489) (lf 141302345441489)) (node (lf 3514795) (lf 7969741119849947774998) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 125353251864662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512599404548) (lf 17046683734) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835915977) (lf 140746884349964) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506487) (lf 8191147086930162090010) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 548869) (lf 3277113) (lf 8560117997202043240474) (lf 548869)) (node (lf 100617059360931) (lf 138547525812310) (lf 100617059360931) (lf 100617059360931)) (node (lf 15369543875) (lf 136354072559706) (lf 15369543875) (lf 15369543875)) (node (lf 1117020816129425576) (lf 792711602964168718) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1384601) (lf 3506535) (lf 936857584882204704) (lf 1384601)) (node (lf 1062946280693907620) (lf 1135019264605519902) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027648652) (lf 1144052852273938518) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657386792662171752) (lf 78071500079118) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 139647037456414) (lf 1153040263003439142) (lf 1543675923)) (node (lf 33538661834789) (lf 136351119769646) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 124808529625110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136904835801273) (lf 140749299908628) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636831121431) (lf 13691297868) (lf 972886377069330492) (lf 34636831121431)) (node (lf 9150418326558640242840) (lf 119858981978166) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1013431976446263456) (lf 17180680252) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227913) (lf 792716001816215574) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3260741) (lf 6493992592248802672672) (lf 1335431)) (node (lf 7046766629) (lf 1117018060839911524) (lf 7046766629) (lf 7046766629)) (node (lf 126457193447558) (lf 138553901154406) (lf 126457193447558) (lf 126457193447558)) (node (lf 614443) (lf 936831195394785294) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3482023) (lf 936839992964333604) (lf 13624270987)) (node (lf 105015240155307) (lf 1135026961187029022) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107619411) (lf 9298276031209849946212) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 114358739501070) (lf 2023651) (lf 2023651))) (node (node (lf 84022336846697872777953286) (lf 95666572017710) (lf 1153029268558086192) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 9298140893534214635566) (lf 1499191) (lf 1499191)) (node (lf 1567320846489067596) (lf 1022421579755667488) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 14020088513050675347548) (lf 13959397396) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1318945) (lf 15301927012) (lf 1153030369009254462) (lf 1318945)) (node (lf 1126004372998078634) (lf 112162668904506) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 107598678076773038304280612) (lf 999917871176597592) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 891795194289553430) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3424599) (lf 792721499374354464) (lf 1613957)) (node (lf 3959791659) (lf 1035922479140667422) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 1135019264605814860) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 720654009731645454) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758734477) (lf 3219847) (lf 1153030367264423972) (lf 13758734477)) (node (lf 62125695688749) (lf 100067101294636) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 1044959917515800588) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 855766396733407252) (lf 8523817079) (lf 8523817079))) (node (node (lf 5973155865) (lf 981883683873701940) (lf 114361557811256) (lf 5973155865)) (node (lf 101717107859607) (lf 126455917625396) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909873183) (lf 1022418281623388198) (lf 52232909873183) (lf 52232909873183)) (node (lf 141304358953183) (lf 936833394954944534) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11476983971) (lf 17046757502) (lf 140751448604740) (lf 11476983971)) (node (lf 69823216705591) (lf 1144016568390123578) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777095) (lf 7969669056758351577100) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 7969885235038023893014) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3342685) (lf 1153022670414479392) (lf 598033)) (node (lf 24741897609229) (lf 12482723870) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601153092) (lf 1144037459110920270) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413527748780) (lf 8191102044336818536462) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2214731791) (lf 100064618266654) (lf 8560118003799113007142) (lf 2214731791)) (node (lf 1466419) (lf 8486529189186280128556) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 124805710135316) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1144050661371723958) (lf 87967104499732) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12550627467) (lf 981884783251111990) (lf 1044949475108126776) (lf 12550627467)) (node (lf 66524279136281) (lf 9298140896832749518900) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690018337) (lf 124806918275128) (lf 53332690018337) (lf 53332690018337)) (node (lf 1157564759124410592) (lf 8560009908611962896406) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125906229469349) (lf 126452897726542) (lf 17181573212) (lf 125906229469349)) (node (lf 139650796011694) (lf 917582) (lf 139650796011694) (lf 139650796011694)) (node (lf 62129454243913) (lf 1153022669072302092) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522863) (lf 1153049058022850582) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 8191210137324945391642) (lf 155659)) (node (lf 6715398561535624495238) (lf 1026940570734198874) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369609413) (lf 126458870415456) (lf 15369609413) (lf 15369609413)) (node (lf 1117020815994978472) (lf 999877188910219278) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1138699) (lf 3309929) (lf 114359947460640) (lf 1138699)) (node (lf 1062946280693858444) (lf 7516831774) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12322920488879339945998) (lf 9371954915616207143002) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792527921200) (lf 936853185627668494) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12013723795) (lf 94566926172204) (lf 8191183127821809025072) (lf 12013723795)) (node (lf 31339638464533) (lf 8265060175009817395246) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245001371) (lf 1044959918186889238) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531562716496056) (lf 13959135252) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 52231030448159) (lf 1105998) (lf 13959397436) (lf 52231030448159)) (node (lf 34638710399019) (lf 12214730806) (lf 34638710399019) (lf 34638710399019)) (node (lf 1153045214162190496) (lf 999903577525436478) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3178765) (lf 8191147084731138834454) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3260743) (lf 7305649331493499338784) (lf 1597579)) (node (lf 11342766245) (lf 126452763590758) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 17046683760) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 1153003977508569102) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 3424627) (lf 8560081973902582349860) (lf 1155085)) (node (lf 105015240155279) (lf 1135030259721961502) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728659) (lf 1022395190134030348) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 8191327224318187470862) (lf 2056371) (lf 2056371))) (node (node (lf 83573018345606) (lf 95666572230702) (lf 114361021202480) (lf 83573018345606)) (node (lf 34638307581975) (lf 1135002771931398190) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 140752723378208) (lf 69825498701915) (lf 69825498701915)) (node (lf 114852565098911132447113276) (lf 1044953867785797652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10625756950164884619280) (lf 15436144742) (lf 140751448555582) (lf 10625756950164884619280)) (node (lf 9224227823600260169882) (lf 123157785346106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 5534662810227242549260) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 1044917583901851670) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3211609) (lf 8191147090228696973344) (lf 319495)) (node (lf 12550774955) (lf 95665028186142) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 123151745466446) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 936836692953006094) (lf 8389501029) (lf 8389501029))) (node (node (lf 43432789794827) (lf 3441021) (lf 140751448342564) (lf 43432789794827)) (node (lf 62125695672337) (lf 11543429164) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151174) (lf 1022407284896333838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 140747554865172) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458905) (lf 1026919677798285319) (lf 936853188446240824) (lf 12416458905)) (node (lf 105015642742935) (lf 139650057355316) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418591) (lf 124808529756198) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358756543) (lf 6051252714582900473878) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 1008918475643289676) (lf 999913479773864006) (lf 1351717)) (node (lf 34638307647519) (lf 123158993305676) (lf 34638307647519) (lf 34638307647519)) (node (lf 131407143297191) (lf 936836692818788364) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 972891878788366358) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3473761) (lf 999887084515196960) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 639006) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124504285601103884) (lf 1117019159478976590) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211023) (lf 7010555459613533536270) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 1105950) (lf 140748628918310) (lf 3288604689)) (node (lf 12282405043) (lf 8412526041208705155118) (lf 12282405043) (lf 12282405043)) (node (lf 15101272217) (lf 15234203668) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164312) (lf 882795691481792532) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805797005) (lf 100064618741814) (lf 1153040264211398712) (lf 10805797005)) (node (lf 94300641405253634983526424) (lf 1026919678603984948) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1585320401457315872) (lf 999900278990553144) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 141304291852512) (lf 936838892513165334) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 8412526037914533249156) (lf 136348502523982) (lf 999917870841036888) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 14630469718) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 936857583540027404) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309873) (lf 7305631313796454940698) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 999913476821073946) (lf 548883)) (node (lf 8486322024707295297670) (lf 119855828041818) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 139653010145376) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 5903633721598635327502) (lf 893003) (lf 893003))) (node (node (lf 5033271307) (lf 3441003) (lf 8191327234213792120864) (lf 5033271307)) (node (lf 26941189349391) (lf 119852807929886) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085556881) (lf 1144034160576168026) (lf 123709085556881) (lf 123709085556881)) (node (lf 958515) (lf 936856484162600974) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 1026915279751708679) (lf 114361020940336) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 1035923578652573742) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1126020317460381850) (lf 124808529657882) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007707) (lf 114361960480788) (lf 1007707) (lf 1007707))) (node (node (lf 34636696870927) (lf 14630469639) (lf 118753430536252) (lf 34636696870927)) (node (lf 94905178124558541550665770) (lf 9150503894947532996662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811043) (lf 118761215254616) (lf 811043) (lf 811043)) (node (lf 3293453) (lf 7305739397988488773654) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 6494001599448057430048) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 138547391594608) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 112157702864972) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 7305604285601620901902) (lf 1958091) (lf 1958091))) (node (node (lf 9887797121270128132100) (lf 3252619) (lf 828752497564123172) (lf 9887797121270128132100)) (node (lf 131403384938639) (lf 1117018059967332382) (lf 131403384938639) (lf 131403384938639)) (node (lf 14497235140) (lf 1022405085738827788) (lf 14497235140) (lf 14497235140)) (node (lf 1126035161941164210) (lf 8560289127390813863950) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214797335) (lf 12080685108) (lf 972874282710007856) (lf 2214797335)) (node (lf 93696104730989123407757334) (lf 102266661453876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332690001951) (lf 90166597746724) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980590828) (lf 140752387293204) (lf 16980590828) (lf 16980590828))) (node (node (lf 15100813465) (lf 16644087928) (lf 140750239793214) (lf 15100813465)) (node (lf 68723570810925) (lf 136351925076026) (lf 68723570810925) (lf 68723570810925)) (node (lf 8707908163813707907236) (lf 8190993956846249820172) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162395) (lf 855766398747000854) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 3342681) (lf 7010591498306157215776) (lf 1368199)) (node (lf 11745452171) (lf 98963563118622) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 139646433149006) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 1153009475066789902) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 1153043561404153892) (lf 81605370723237347941498886)) (node (lf 97318524526761) (lf 126455380754476) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777753) (lf 124808529559566) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 747685501624123412) (lf 7986798647) (lf 7986798647))) (node (node (lf 50029859659795) (lf 1135006071204577332) (lf 936856486981173304) (lf 50029859659795)) (node (lf 9076653869361651925158) (lf 9371864822732938641460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034212570) (lf 1022418282294476848) (lf 15034212570) (lf 15034212570)) (node (lf 9445881521099734106302) (lf 720658407778156566) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414891845003001860) (lf 1135019265209892940) (lf 1153043563685855302) (lf 88255274414891845003001860)) (node (lf 105015911309487) (lf 136353133035596) (lf 105015911309487) (lf 105015911309487)) (node (lf 8781695141208057757862) (lf 936838891842076684) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 140751448227862) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3391845) (lf 8191210140623480274976) (lf 1646727)) (node (lf 97318390292645) (lf 15301640222) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 1008926169741606998) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 828740400788733966) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 119855827861534) (lf 1153025969352065062) (lf 14026940559)) (node (lf 12550856883) (lf 112161863598126) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930329) (lf 16846028820) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956299993) (lf 114360349671444) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10738679948) (lf 12482723847) (lf 1153049060304551992) (lf 10738679948)) (node (lf 101717107974297) (lf 9298194940028278063156) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490641) (lf 104460248924220) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227907) (lf 7010510428015306260502) (lf 3227907) (lf 3227907))) (node (node (lf 30239724216359) (lf 119855693643862) (lf 140752387293276) (lf 30239724216359)) (node (lf 1613893) (lf 917590) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 1044949472155336716) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408183) (lf 1153009475872096282) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 999883785980575770) (lf 1335429)) (node (lf 3825541159) (lf 1035951068658057312) (lf 3825541159) (lf 3825541159)) (node (lf 109964519030918) (lf 138553766936676) (lf 109964519030918) (lf 109964519030918)) (node (lf 909355) (lf 675618013457858574) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3375473) (lf 140748226527264) (lf 11476770955)) (node (lf 34637770711055) (lf 138546787303454) (lf 34637770711055) (lf 34637770711055)) (node (lf 123159329734800) (lf 9298185957018279116896) (lf 123159329734800) (lf 123159329734800)) (node (lf 811091) (lf 8191246159524894654478) (lf 811091) (lf 811091))) (node (node (lf 1243022086067363844) (lf 11677319173) (lf 8191210149419573297200) (lf 1243022086067363844)) (node (lf 12349513906) (lf 95665028513838) (lf 12349513906) (lf 12349513906)) (node (lf 68725718605901) (lf 792721501991600160) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056411) (lf 140750642249748) (lf 2056411) (lf 2056411))) (node (node (lf 52228882882575) (lf 15033171975) (lf 17180622908) (lf 52228882882575)) (node (lf 94905178124557991190806554) (lf 9298140897932261146678) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 124809469624414) (lf 1859747) (lf 1859747)) (node (lf 3260687) (lf 8560117995003019984918) (lf 3260687) (lf 3260687)))) (node (node (node (lf 303109) (lf 3440975) (lf 936839992695898144) (lf 303109)) (node (lf 15637815465) (lf 1144052852877934716) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 1008918474234003532) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 1153006176531857422) (lf 2056395) (lf 2056395))) (node (node (lf 13758472331) (lf 3449251) (lf 999889283538452516) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 139646433361950) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1769668) (lf 1022418279878557708) (lf 1769668) (lf 1769668)) (node (lf 8389566565) (lf 738672804676943892) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 918833289090400308) (lf 1044931877553274928) (lf 3825410069)) (node (lf 101717107957911) (lf 12080300084) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909938767) (lf 1044959919126413348) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902398014) (lf 6789095455934860443670) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2617548835) (lf 16912523388) (lf 1153030369411907652) (lf 2617548835)) (node (lf 1423205656064065580) (lf 102262098280506) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 57731273252903) (lf 1044912086343385100) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211553) (lf 936856484699471894) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598023) (lf 3473755) (lf 7969822190140798730272) (lf 598023)) (node (lf 1417261) (lf 100060793061406) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1144034160575987790) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 6494001589552452780046) (lf 15906676909) (lf 15906676909))) (node (node (lf 95667176464518) (lf 3473791) (lf 8560081975002093977638) (lf 95667176464518)) (node (lf 797232803100295312) (lf 139649520484396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526426882073) (lf 124804636262420) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130743) (lf 882793492458504212) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368998033136959498) (lf 918834388467810358) (lf 8560181064089500958776) (lf 10404368998033136959498)) (node (lf 9076653868811560468630) (lf 1135006070466002996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17047478490) (lf 1044959919931719728) (lf 17047478490) (lf 17047478490)) (node (lf 141304359002361) (lf 936836693489877014) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125905692565667) (lf 119855827861582) (lf 1044953874765250648) (lf 125905692565667)) (node (lf 105015844192430) (lf 14630469710) (lf 105015844192430) (lf 105015844192430)) (node (lf 62129454243941) (lf 936845488911941644) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457325) (lf 999881586957320214) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3359079) (lf 936856485370560544) (lf 1646725)) (node (lf 130304007577765) (lf 16912449566) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 1135030259721961558) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718439) (lf 8560117990604973473806) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 9060614174) (lf 999913477626380326) (lf 11879587985)) (node (lf 12550824083) (lf 123156980039726) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905947) (lf 17181728788) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905775325369) (lf 114361020842004) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18144022454287) (lf 102263507779642) (lf 140750239547452) (lf 18144022454287)) (node (lf 136901614280857) (lf 8264979114614571089974) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622460577) (lf 15235416124) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 8191102048734865047574) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 126452763508822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940561512800755716) (lf 123159932829786) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835915945) (lf 1153043559793541132) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522871) (lf 1153018271965249562) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3309881) (lf 1153022670011826202) (lf 90119)) (node (lf 127005338427555) (lf 139646903238742) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758963909) (lf 138553095848026) (lf 13758963909) (lf 13758963909)) (node (lf 1049465172316979368) (lf 855761998686879758) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1646745) (lf 3539303) (lf 8560181050895361425440) (lf 1646745)) (node (lf 8707655931444491223180) (lf 5772001310) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 8486511200076538052698) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 999877188910546958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 11543085061) (lf 1153043561538371622) (lf 1812111379)) (node (lf 29140480991253) (lf 138550143057966) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584816600607743361050) (lf 999881587292880918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153058410315186392) (lf 114361557778452) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 52229017165847) (lf 13690830855) (lf 999907975236206652) (lf 52229017165847)) (node (lf 1116994424628641944) (lf 123157516910646) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1153045214564909216) (lf 17181925436) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260681) (lf 7010555464011580047382) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3293509) (lf 6789140497428692369440) (lf 1597575)) (node (lf 3825606697) (lf 1117018059967332359) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 139653412798566) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 675618015605342222) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3539313) (lf 7010555471708161441828) (lf 11476885643)) (node (lf 105015240155303) (lf 1144034160575987742) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839151171) (lf 1135033558256975974) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 999913476015767566) (lf 2023635) (lf 2023635))) (node (node (lf 84023517438318590189256710) (lf 981880385338818606) (lf 936857585955946544) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 8486511175887282241582) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 1022425977802244128) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 122059750096916) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 53328528793625) (lf 15435874309) (lf 972891881472720958) (lf 53328528793625)) (node (lf 1126004372998078618) (lf 12482887738) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 107598678076771388835266596) (lf 122052435230812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 114359276109846) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3473751) (lf 936845490254118944) (lf 1105927)) (node (lf 3959808043) (lf 94565516541982) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 1144026463994773580) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 7010483402019495477262) (lf 8389533805) (lf 8389533805))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 114360215896100) (lf 7527046280383705464964)) (node (lf 62125695688745) (lf 102266124582956) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106488855) (lf 140752723214348) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 114359275798548) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 1008905281503756340) (lf 101161244262456) (lf 10805780631)) (node (lf 135802102669463) (lf 12080513076) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451359) (lf 91266109374502) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358953151) (lf 693636812161368086) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013854883) (lf 112159112151116) (lf 1153043563551637572) (lf 12013854883)) (node (lf 34638576082975) (lf 13690847308) (lf 34638576082975) (lf 34638576082975)) (node (lf 131407277777063) (lf 8191029985643268849676) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227941) (lf 891795195766030358) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3318163) (lf 855771894291857440) (lf 335897)) (node (lf 33538393350181) (lf 102259816349726) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249052438445024641036) (lf 125351842578510) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 8560036925811680657422) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 245765) (lf 1153022670817132582) (lf 3288473615)) (node (lf 3691421747) (lf 9150620983040286703660) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987383320) (lf 124806381305876) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2039929) (lf 999887084514967572) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 1008906381015384118) (lf 140751448506424) (lf 14698111115)) (node (lf 66524279119913) (lf 9371927873127721943092) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555800609) (lf 855785090914435128) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304291885304) (lf 1153009475603660822) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 125906229502117) (lf 8926396494) (lf 1044957173300133982) (lf 125906229502117)) (node (lf 4765294659) (lf 16643981390) (lf 4765294659) (lf 4765294659)) (node (lf 66527500754985) (lf 114358605021196) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211569) (lf 6493974574551758274586) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 1153025968546758682) (lf 286731)) (node (lf 8486285992611741450374) (lf 1026940570868416602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 15033303136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 1044913185855012878) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3342697) (lf 999913477223727136) (lf 1006739467)) (node (lf 1433647) (lf 136347495546910) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339913230) (lf 9298185953719744233562) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 974965) (lf 855762000700489742) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 94567060389932) (lf 8560118009296671146032) (lf 14161207443)) (node (lf 33538661720085) (lf 9298077843139431333934) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126021967331868874) (lf 140752723296278) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153058409375531192) (lf 122052099407892) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 17044242358287) (lf 1089622) (lf 122059750096956) (lf 17044242358287)) (node (lf 34638710399003) (lf 136351656640566) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 140754334236734) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 1153018271696814102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3342663) (lf 936838893184253984) (lf 1335443)) (node (lf 11879653543) (lf 126452897808486) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 138555109113976) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 5903651735997144842254) (lf 1941707) (lf 1941707))) (node (node (lf 9887652990688889487364) (lf 3473779) (lf 1153018272636338212) (lf 9887652990688889487364)) (node (lf 131404458762415) (lf 1144037459110920222) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569923) (lf 124803965157388) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 1153040261392826382) (lf 1859795) (lf 1859795))) (node (node (lf 100065759912070) (lf 1116988374160179246) (lf 999913478297468976) (lf 100065759912070)) (node (lf 93696104730989123407855654) (lf 100067638165556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690034719) (lf 1022408385884373028) (lf 53332690034719) (lf 53332690034719)) (node (lf 140754468946156) (lf 140751984590868) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1297089471455674392) (lf 1089648) (lf 8191327250706466537534) (lf 1297089471455674392)) (node (lf 33539064504365) (lf 125356808634426) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497435301) (lf 5903597691702104670220) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227927) (lf 140747555176470) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3227993) (lf 8560081971703559094304) (lf 581639)) (node (lf 11611234443) (lf 837768490630152222) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 126450683002958) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 720654011879129102) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863667727) (lf 3473789) (lf 8191327236412815376420) (lf 43433863667727)) (node (lf 11215841098488869093392) (lf 119858310889516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 78071969841166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 114359544266772) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942553) (lf 1035926879402246196) (lf 7969849224932702535736) (lf 14563942553)) (node (lf 135802505322647) (lf 8043699249423435006004) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364353055) (lf 1022435873809694758) (lf 69825364353055) (lf 69825364353055)) (node (lf 140204310257855) (lf 6125039690877872898070) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 55528894341157) (lf 1026932874152804428) (lf 1044949476047650886) (lf 55528894341157)) (node (lf 69823216672815) (lf 125358016593996) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805189808295) (lf 7969714092754625363980) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 114359276371990) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187975) (lf 3490145) (lf 140748226265120) (lf 1187975)) (node (lf 59926403915789) (lf 704542) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 138546787516494) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 936845489046159374) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 112159246352414) (lf 936853187238281254) (lf 9731956877)) (node (lf 12550840499) (lf 100067235512366) (lf 12550840499) (lf 12550840499)) (node (lf 16711885001) (lf 124807857881108) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164280) (lf 114360215437332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10738679948) (lf 1135007170716205110) (lf 1044936275599786040) (lf 10738679948)) (node (lf 11511308765289750265880) (lf 9150611980239078457396) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025179345) (lf 1044959920468590648) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304157634784) (lf 8191093041535610290198) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 8412526040113556504708) (lf 138547525812302) (lf 140751984623704) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 15033172054) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 1153030365653811212) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424565) (lf 936836693758312474) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 1044949473094860826) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1117012563281772634) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 126459138850916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 6124994650483552600078) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 3457387) (lf 8560262115688654241824) (lf 1812062219)) (node (lf 34637904994343) (lf 123151745466398) (lf 34637904994343) (lf 34637904994343)) (node (lf 123159329734856) (lf 9298276025712291807322) (lf 123159329734856) (lf 123159329734856)) (node (lf 974947) (lf 8191237152325639897102) (lf 974947) (lf 974947))) (node (node (lf 1243006692703223812) (lf 94566926385196) (lf 999895880608219184) (lf 1243006692703223812)) (node (lf 93091568025198314593222676) (lf 95665028448302) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956382669815962) (lf 1044959918455324698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007675) (lf 1044939574134423572) (lf 1007675) (lf 1007675))) (node (node (lf 52228882915343) (lf 14630838362) (lf 999917870841004092) (lf 52228882915343)) (node (lf 94905178124558541550665754) (lf 9298077847537477845046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876195) (lf 124809066971224) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 936849887629606934) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3490125) (lf 6789149504627947126816) (lf 1089541)) (node (lf 12416524453) (lf 138547525812336) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 1135019264605536332) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 936833394418073614) (lf 1958059) (lf 1958059))) (node (node (lf 9887797121270329483268) (lf 3375481) (lf 855774093315112996) (lf 9887797121270329483268)) (node (lf 7010555477762724118670) (lf 126451354222622) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1769682) (lf 1022407284762116108) (lf 1769682) (lf 1769682)) (node (lf 8389599349) (lf 1153043559927758862) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410071) (lf 12080021511) (lf 8191327243009885143088) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 837768491972378676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825498701903) (lf 124805576097828) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089087) (lf 140753058463764) (lf 2089087) (lf 2089087))) (node (node (lf 15100813457) (lf 16643981319) (lf 1153043563148984382) (lf 15100813457)) (node (lf 1423171021246464044) (lf 138550948364346) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1044961022799544484) (lf 1152999579327774732) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195163) (lf 8191210135125922136086) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1630343) (lf 3359067) (lf 7231952427191074488352) (lf 1630343)) (node (lf 12550758563) (lf 1144013269854748702) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1008926169741606990) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 936838891976294414) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590043142) (lf 3383707) (lf 6789194543922755797030) (lf 81605370723245044590043142)) (node (lf 97318524526737) (lf 11543642156) (lf 97318524526737) (lf 97318524526737)) (node (lf 66526963769431) (lf 1044959917650018318) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 792721498568917012) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029859659787) (lf 12214255621) (lf 936857586492817464) (lf 50029859659787)) (node (lf 9076653869361651925142) (lf 1026919677798498356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139653010940122) (lf 96763667513392) (lf 139653010940122) (lf 139653010940122)) (node (lf 9445881521099733975230) (lf 7010483406417541988374) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274414894044227608580) (lf 8926183502) (lf 1153049061244076102) (lf 88255274414894044227608580)) (node (lf 140200551866551) (lf 138552156323916) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076843046387410583718) (lf 1153011673955860492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326247) (lf 8191327228716233981974) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187973) (lf 3424613) (lf 8560145022098342395936) (lf 1187973)) (node (lf 97318390292621) (lf 15435874334) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 119854284357718) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 7010591488410552565774) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 125353386082334) (lf 936856485773213734) (lf 10805715085)) (node (lf 12282388643) (lf 11677581358) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454455960) (lf 122052435230740) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 141303956299961) (lf 1044926379994693652) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1261708) (lf 12483354682) (lf 114361960480828) (lf 1261708)) (node (lf 136901614297269) (lf 1116991671688364084) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025113761) (lf 107758783856700) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260675) (lf 7305658333195195957270) (lf 3260675) (lf 3260675))) (node (node (lf 56628540203047) (lf 123154228576342) (lf 140753058463836) (lf 56628540203047)) (node (lf 11953832472922519257092) (lf 16643981398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751456828358694338600) (lf 140751448145932) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 738675005310926874) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 140747823874074) (lf 1597573)) (node (lf 7046766631) (lf 123154228707424) (lf 7046766631) (lf 7046766631)) (node (lf 1035937878814244998) (lf 139653278580836) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811083) (lf 7010438366023221690382) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3408241) (lf 8560289137286418513952) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 139646433148958) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123159329702032) (lf 1135030259722092640) (lf 123159329702032) (lf 123159329702032)) (node (lf 811059) (lf 8560181040999756775438) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 11678031918) (lf 1153025970023153712) (lf 1237015)) (node (lf 101167217918116) (lf 1135002771931185198) (lf 101167217918116) (lf 101167217918116)) (node (lf 68725987057741) (lf 1022413883174158368) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056379) (lf 114362497417236) (lf 2056379) (lf 2056379))) (node (node (lf 52231030431767) (lf 15033491552) (lf 1044957166320730172) (lf 52231030431767)) (node (lf 105015911276715) (lf 9298167919530025418806) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 127558584238184) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 1153022669743390742) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3457359) (lf 8560036935707285307424) (lf 565253)) (node (lf 15637881001) (lf 11543085086) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 9298167931624653324364) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 6125039686479826386958) (lf 1663147) (lf 1663147))) (node (node (lf 112711552835723) (lf 3473785) (lf 140748494700580) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 95669054717996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587207) (lf 76972458213388) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566517) (lf 792716001010696212) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 98965106835508) (lf 140749300269104) (lf 5972893717)) (node (lf 105015777091751) (lf 119858847760436) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 140752723410980) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544365527102) (lf 693636810013884438) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11208532131) (lf 16912449543) (lf 114362363379780) (lf 11208532131)) (node (lf 1564735) (lf 981886980865081402) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 5903633720499123699724) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 8191237156723686408214) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204805) (lf 3490139) (lf 828750298540867616) (lf 204805)) (node (lf 33538393350187) (lf 100061329932318) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132458688581) (lf 1035951066443415630) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980484301) (lf 6789149494732342476814) (lf 16980484301) (lf 16980484301))) (node (node (lf 95667109314694) (lf 3506559) (lf 1153018272770555942) (lf 95667109314694)) (node (lf 97318457409680) (lf 9150503889449974857772) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900407449987498056) (lf 124804904730644) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17114783975) (lf 891800691847462932) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404369013426299748362) (lf 100064618463286) (lf 972891881070067768) (lf 10404369013426299748362)) (node (lf 1515577) (lf 98963563397172) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 140752723509296) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 7969714098252183502870) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229436579) (lf 123154228576334) (lf 140751985573976) (lf 125906229436579)) (node (lf 1144019321196298414) (lf 15033172046) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66527500755045) (lf 1153018271025725452) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 140747555438614) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3408231) (lf 8191237162221244547104) (lf 1253521)) (node (lf 130304007577741) (lf 17046683678) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 1144037459110920278) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911023) (lf 1153022669206519822) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 136348502523934) (lf 1044949473900167206) (lf 14027071633)) (node (lf 6863008549520194945170) (lf 125356003328046) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033349713947) (lf 1022405086409916438) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185305) (lf 972874282441244692) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 34636831121435) (lf 102263641997370) (lf 114362363183164) (lf 34636831121435)) (node (lf 833265998702641304) (lf 112162400469046) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345441441) (lf 118753900298300) (lf 141302345441441) (lf 141302345441441)) (node (lf 3383707) (lf 8560036930209727168534) (lf 3383707) (lf 3383707))) (node (node (lf 100616656707747) (lf 9060614230) (lf 100616656707747) (lf 100616656707747)) (node (lf 13490495683) (lf 125358956118106) (lf 13490495683) (lf 13490495683)) (node (lf 136904835899593) (lf 1153049057351761932) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178809) (lf 7010591495007622332442) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155655) (lf 3326265) (lf 140747823611930) (lf 155655)) (node (lf 127005875298467) (lf 139647037456470) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840344261) (lf 139652607492186) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150634525732254580904) (lf 114358738911246) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1646761) (lf 3211625) (lf 1153030366995988512) (lf 1646761)) (node (lf 1062946280693907596) (lf 119852807864350) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12322920488879339946054) (lf 1008926170815397978) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577312605488510992432) (lf 1044913185855340558) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 11543814188) (lf 1153049059096592422) (lf 1812127763)) (node (lf 33538930286629) (lf 139649654702126) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825607806998102042) (lf 1022439171270885398) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410315186360) (lf 1044936275599491092) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 34636831121423) (lf 13691314252) (lf 140750776483900) (lf 34636831121423)) (node (lf 1116994424494424216) (lf 125356540198966) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1153045214564843680) (lf 114361960783934) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293449) (lf 936845489583030294) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3342661) (lf 738678303845810208) (lf 1204363)) (node (lf 7046832169) (lf 1144039658604183652) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 16643981424) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 8191029986742780477454) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3359091) (lf 936845490522554404) (lf 13624369291)) (node (lf 97318524477583) (lf 1026943867054456862) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794259) (lf 9372081032898448162936) (lf 1794259) (lf 1794259)) (node (lf 2023603) (lf 1044949472289554446) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546404981246148614) (lf 1008901983103090734) (lf 1153030368069730352) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 9298167915131978907694) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690034775) (lf 124808529707040) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020088513050675216444) (lf 127557308317716) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 53328528793617) (lf 15436128358) (lf 114361960726590) (lf 53328528793617)) (node (lf 1126004372998013082) (lf 12482953274) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 130307766132933) (lf 140752387334238) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 972859988790181910) (lf 3326229) (lf 3326229)))) (node (node (node (lf 122887) (lf 3490135) (lf 7969786161343779700768) (lf 122887)) (node (lf 11745468587) (lf 11677319198) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9298276018015710412876) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 7231844330904412749838) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 3391869) (lf 999913477492162596) (lf 1171471)) (node (lf 62125695688721) (lf 112161729380396) (lf 62125695688721) (lf 62125695688721)) (node (lf 47834326425623) (lf 124804099375118) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 999881586956746772) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 1008905281637974068) (lf 1044936275599523896) (lf 12416393367)) (node (lf 105015642841255) (lf 136351522422836) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364418639) (lf 1022425978204897318) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887647) (lf 8191048005539336503318) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12013887651) (lf 112159112216652) (lf 972891882009591878) (lf 12013887651)) (node (lf 69823216705583) (lf 13690912844) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288167) (lf 8559964867118130970636) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260709) (lf 8191246163922941165590) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3375457) (lf 114359947198496) (lf 598041)) (node (lf 26941055082509) (lf 102262098051102) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 1117018059967332430) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 1153012773601722382) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 1089566) (lf 114360349851686) (lf 2214731789)) (node (lf 3959857203) (lf 98967723868206) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 124806918242324) (lf 15101272265) (lf 15101272265)) (node (lf 66528305946681) (lf 1044923081459761172) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373275) (lf 1008906381149601846) (lf 8191327247407931654200) (lf 14698373275)) (node (lf 66524279119897) (lf 8486511179185817124916) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585320401457348696) (lf 114361558130744) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157564759124410592) (lf 6789140491931134230550) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 6641602578041397330052) (lf 9060614222) (lf 140752388227166) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 16912449614) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 140746884087820) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244337) (lf 6789122479731647971354) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 1153030366593335322) (lf 548875)) (node (lf 8486322021408760414342) (lf 1035947769988956250) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 140747017977870) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3359083) (lf 1044949473497514016) (lf 1812045835)) (node (lf 26941189349415) (lf 138546787237918) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 1035947768579670106) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958563) (lf 8191210130727875624974) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 981879285827190828) (lf 1153022671488221232) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 95663283617838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1126021967331868826) (lf 84669039607834) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1024123) (lf 127550328635412) (lf 1024123) (lf 1024123))) (node (node (lf 34636696870935) (lf 1106006) (lf 127557308317756) (lf 34636696870935)) (node (lf 33539064487979) (lf 138550679928886) (lf 33539064487979) (lf 33539064487979)) (node (lf 843875) (lf 124808530018374) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 828744798835245078) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3375437) (lf 8191093047033168429088) (lf 1597587)) (node (lf 12416524455) (lf 1117019160351539302) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 139654620758136) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 6789095451536813932558) (lf 1941675) (lf 1941675))) (node (node (lf 9887797105876965343236) (lf 3506547) (lf 828752495416639524) (lf 9887797105876965343236)) (node (lf 105015105904783) (lf 1035953265466703902) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569875) (lf 1022399588180606988) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 999877188910809102) (lf 1859763) (lf 1859763))) (node (node (lf 100065692762246) (lf 1144009971924451374) (lf 1044949474571255856) (lf 100065692762246)) (node (lf 93696104730989123407855638) (lf 8486322028001467220020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690001999) (lf 1022413883442593828) (lf 53332690001999) (lf 53332690001999)) (node (lf 17181942010) (lf 17180622868) (lf 17181942010) (lf 17181942010))) (node (node (lf 1297089471455674384) (lf 1106032) (lf 8560262132181328658494) (lf 1297089471455674384)) (node (lf 68723570860085) (lf 126456320278586) (lf 68723570860085) (lf 68723570860085)) (node (lf 1062977070778040516) (lf 6789041407241773760524) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3277079) (lf 7305766419586253045782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171591) (lf 3277145) (lf 1153018272367902752) (lf 1171591)) (node (lf 11745452195) (lf 12080021534) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 7516897358) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 8191075022739054264334) (lf 7315693613) (lf 7315693613))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 1153040262869221412) (lf 81604190059559036492267526)) (node (lf 91882494582086001678942224) (lf 123156845821996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215052822) (lf 1022425976594284558) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800631) (lf 1044919782924828692) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139161) (lf 98964972896308) (lf 8560145035292481929272) (lf 14564139161)) (node (lf 135801968320663) (lf 8265060178308352278580) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862875) (lf 1044959919260631078) (lf 140202833862875) (lf 140202833862875)) (node (lf 140203773386943) (lf 6493974572352735019030) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88253503491431971867082756) (lf 112159112429644) (lf 140751448621126) (lf 88253503491431971867082756)) (node (lf 69823216672799) (lf 126457528238156) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870068535266394310) (lf 8191075021639542636556) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 999913476552638486) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3514795) (lf 936853186835628064) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 14630469662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 139646433361998) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 8191147080333092323342) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 9060335646) (lf 8191210143922015158310) (lf 10805715087)) (node (lf 12148170915) (lf 7527091332868290822190) (lf 12148170915) (lf 12148170915)) (node (lf 16711884953) (lf 13959454740) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466033208) (lf 90166127788052) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10738679948) (lf 12482723845) (lf 140749837140024) (lf 10738679948)) (node (lf 11511308765289616048152) (lf 1035926877858742324) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 141302345490649) (lf 140752723574840) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162371) (lf 6789149499130388987926) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113757855876) (lf 139646903238734) (lf 1153043564893814872) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 15301640278) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 972891878117277708) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473717) (lf 720660608948895770) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3309885) (lf 140751448260634) (lf 1138821)) (node (lf 2751782949) (lf 1135026961925505114) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 15301738596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 6493929531958414721038) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3506539) (lf 1153040262600785952) (lf 9597722763)) (node (lf 26941189316623) (lf 7516897310) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229187940496) (lf 9372081016405773746266) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974931) (lf 1153029266276384782) (lf 974931) (lf 974931))) (node (node (lf 10182836929063844724740) (lf 1135001673158066220) (lf 140749300006960) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 1135002771931119662) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555817037) (lf 140752723329050) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072827) (lf 140750239547412) (lf 2072827) (lf 2072827))) (node (node (lf 52231030431771) (lf 15033171973) (lf 140751984590908) (lf 52231030431771)) (node (lf 94905178124558541550600218) (lf 100061330128950) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892579) (lf 13959454812) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 7969822184643240591382) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3359055) (lf 7231871362397781671968) (lf 106501)) (node (lf 15637749925) (lf 1135043454465704056) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 1135019264605601868) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 693632414114856974) (lf 1859787) (lf 1859787))) (node (node (lf 9731940491) (lf 3408249) (lf 114360215633956) (lf 9731940491)) (node (lf 8781505959783715651750) (lf 1117019159478976542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14497235140) (lf 1022408384273760268) (lf 14497235140) (lf 14497235140)) (node (lf 8121131109) (lf 1153049057485979662) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893719) (lf 12080701492) (lf 1153040263674527792) (lf 5972893719)) (node (lf 105015777091763) (lf 112162266251316) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332689936415) (lf 114360215953444) (lf 53332689936415) (lf 53332689936415)) (node (lf 14093884496544902529118) (lf 5903651740395191353366) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123156108083344) (lf 16644104312) (lf 1153049060707205182) (lf 123156108083344)) (node (lf 1423205656064114740) (lf 139650460008506) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1062975421309026468) (lf 882782497342128140) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490079) (lf 8560145016600784257046) (lf 3490079) (lf 3490079)))) (node (node (node (lf 204807) (lf 3391835) (lf 7305739403486046912544) (lf 204807)) (node (lf 12550758539) (lf 12214255646) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 119854284357710) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 8560027918612425900046) (lf 16980484325) (lf 16980484325))) (node (node (lf 783705509597364358) (lf 3408255) (lf 792724797909237798) (lf 783705509597364358)) (node (lf 797232803100295312) (lf 136350985551916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348761) (lf 140752723230734) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114800375) (lf 828750296124751892) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738740763) (lf 12214902838) (lf 7969885253729721565240) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 1035926877187457076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139653010940122) (lf 124808529838128) (lf 139653010940122) (lf 139653010940122)) (node (lf 9445881521099197104318) (lf 7231844335302459260950) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517145063587) (lf 9060401230) (lf 118761215197272) (lf 99517145063587)) (node (lf 140200551866543) (lf 139651667968076) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 8560036924712169029644) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375405) (lf 8560262110191096102934) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3457381) (lf 1153025968949411872) (lf 1253509)) (node (lf 95119232770189) (lf 917534) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1144034160575987798) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 936849887092736014) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 126452897726494) (lf 1153030367398641702) (lf 11879456909)) (node (lf 12282388627) (lf 11677646894) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 127558583386132) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 140748628738068) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1310860) (lf 918836587491065914) (lf 104459779162172) (lf 1310860)) (node (lf 136901614297257) (lf 102266795671606) (lf 136901614297257) (lf 136901614297257)) (node (lf 141302345490593) (lf 108858295500860) (lf 141302345490593) (lf 141302345490593)) (node (lf 3416479) (lf 936839992024809494) (lf 3416479) (lf 3416479))) (node (node (lf 88858040197222780681601030) (lf 123154362794070) (lf 1153049062854688862) (lf 88858040197222780681601030)) (node (lf 11953940559313576148996) (lf 16912449622) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835916005) (lf 1153040261258608652) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473719) (lf 792718200839471130) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1153043560733065242) (lf 1138823)) (node (lf 3288670245) (lf 1144037459715145824) (lf 3288670245) (lf 3288670245)) (node (lf 1035937878814244998) (lf 15435956326) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811051) (lf 7231799294908138962958) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3441009) (lf 1153043561135718432) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 1008926169741606942) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229187940496) (lf 9150621013826612281444) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 679987) (lf 1153030365788028942) (lf 679987) (lf 679987))) (node (node (lf 30238650327059) (lf 11678048302) (lf 936856486444302384) (lf 30238650327059)) (node (lf 12148162724) (lf 8265123225404600696878) (lf 12148162724) (lf 12148162724)) (node (lf 1567305453124927564) (lf 1022418281220735008) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2072701) (lf 972886377069330452) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431759) (lf 15301910628) (lf 140752387293244) (lf 52231030431759)) (node (lf 105015911276699) (lf 8486529194683838267446) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731139018789) (lf 17181573219) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 855766396733718550) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3490127) (lf 1153012774809681952) (lf 1155205)) (node (lf 1400875) (lf 94563234840606) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 9298185946023162839116) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 6493974567954688507918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11611021453) (lf 3506553) (lf 936856485638996004) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 98967589650476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587159) (lf 1022425976460066828) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 828744798566531092) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825475609) (lf 98964972683316) (lf 1153043562209460272) (lf 3825475609)) (node (lf 105015777091735) (lf 123157382692916) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909938719) (lf 140754334023716) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457101795695841518534718) (lf 7010456384819777716246) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11476967587) (lf 16912539772) (lf 999913479639646276) (lf 11476967587)) (node (lf 34638576148527) (lf 1026922977138868282) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798886) (lf 675616913946230796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 1153029266813255702) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204817) (lf 3539291) (lf 8191183119025716002848) (lf 204817)) (node (lf 26941055131661) (lf 1008906378532012062) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 123152819290190) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484269) (lf 7010510423617259749390) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 3539327) (lf 7010591501604692099110) (lf 1187857)) (node (lf 97318457376912) (lf 9298077842039919706156) (lf 97318457376912) (lf 97318457376912)) (node (lf 12691792317210438467608) (lf 124805307432980) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783927) (lf 114359946969108) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550627475) (lf 100064484311094) (lf 114361558073400) (lf 12550627475)) (node (lf 31339772813337) (lf 1135006070466068532) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332690051161) (lf 140754334122032) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358969569) (lf 720658409925640214) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 99517413531813) (lf 125353251864654) (lf 122059750096988) (lf 99517413531813)) (node (lf 139650796044470) (lf 15301640270) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731273498665) (lf 936849886958518284) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 8560289131788860375062) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384593) (lf 3424615) (lf 8560172043696106668064) (lf 1384593)) (node (lf 130303739076749) (lf 981896874993221662) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 138546787516502) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718383) (lf 855761998687207438) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 138547525812254) (lf 140751448358950) (lf 14027202705)) (node (lf 1482805) (lf 126455514972206) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961290) (lf 82470016352278) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185273) (lf 999895880608120852) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52229017165851) (lf 1135009369739460666) (lf 140750642249788) (lf 52229017165851)) (node (lf 1116994424628740264) (lf 12214452278) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 141302345375905) (lf 122052435230780) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178761) (lf 1153012774138593302) (lf 3178761) (lf 3178761))) (node (node (lf 127005338443943) (lf 136348368306262) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758931139) (lf 126458467762266) (lf 13758931139) (lf 13758931139)) (node (lf 136904835899561) (lf 675618010907705358) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211577) (lf 936849887898042394) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p38835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53c044535f84860ec41cb47338e2e1cca9aec3971026141a9adc3ef08354d661ad83530212051c0955357843e073a9aad32d0a2618fc25784ad049a4d4e1248032a6a30fbc1f384b2a69f03f40db808509394d3617d82f9089d4b7e38c867f25bd204e409881b10bd4d2e38c86dd0cf61d4a91ac71507864ba242ac569246a2152995c6d526551cb638d872ca6931c5c396534781f606da984d3090ea5210e45d8842a56b129c286488f8c4a1a0c95a888e912319ac3128891090d4d16437883ea68747142cf90d2a68319a429e86cd25ad4cfe40d8812a67b1fdc440c8a311014a4e38a83c32525234e38a82e907820e4a39cc8d310121c4439c869907254cee91c88c4a6731a1416082b6a66f128c29384fea66b1c540ab852d0a054cce07f849f010e0b8241bc8c511aa20da94fc58f253d37661358dd8a6631b2c3378736a65f03c406c532d8c6e1ab4289532b82420cd2994c4130b794afe43692bea64f0ffc01953258c064c8e11c8386a64310fc044531f88a2129c28952c78e3a47fc1d4920105f20bec963531d8e3a1dac39747b391821eca98dc7bf26334a0403551ff8e3a18f412a825723fd4c5e3de88019166200298ac2370c114c4e0668eb4912322444648838a6232144402c86510094c3e25184cca61b1c741eb8756a61719a497853098d4e0e8a983c6690e6d225644a8624a60b04847f048c78e3a231c28753038e3a059c288850f0c7a231e35883aa8eef1ddc46352b18e26112c32892b08efb1df44628724a603094431f52ff8e3a09441eb867f0eb21a9c1d552fd881611ea978c71310da4bc495f52fb8d6212d297cc71d04a20f5c33f83a30d4e1d62979c66125e54bde26984b4a5eb092c979c0c3050d4bc642a87370efa1a344628722a5df235442a52bf8e26140c2808619257d1cf6388873ca5db21a42b452eb8cea1cf2916c71d24594ba6367873a90db1c3c46988d70efa1ddc462885725d11de63bc886ca5d3140c28086130d221c8a973c109025d4b9633486cf0e6d0b7625484ab00650b6616e807f05b14b8e09083cb03ea3dca970c2c10d1117062c785c0a5bf0f5c3a952dd87b21d4a96dc231045616c296cc5970b36083296bd20b0e6d4b563be888f0c494b4e31288c511aa223a42ec77910b94b462758088a59f1c7439952cd8ca2146c914c5410e224b2c39188c50efa21544699228a597150422686750e221a343488737093613fa964c8c910ad4b1e22b84550065113e229844f00654b1639b849b8936215a961c65f05054b0695088d8a57f1a5c39b52bd8b32166c01952bb8d9a151c39b4833914620ca398c65d0e614ae646388c911394ade902889aa56b235444d52b38cc24972958c8d70eee215c469877d118a146c391869109fd4abe33492ad8e221ce2955c5950cae16c2954c1c505e6084a953c25105754a962ca865b24b94a8e06182848fc74a24469477b8ef61f8a950c8bb10fd0e061c08624a53f104c2e0529d9102228c422529b85124a6607b82dea52f189442d88a311294a560618288a5270ba41c952918c2a188c344829309154a3e12282e907351cde3888736905f13fc234885511aa20ba946c14f070d4a2e42a928991aa23123efc8a30fbd4a1e06e80db004e01f4095528580a6082c33e9244a5070db40358803250322643c2527f85ee1acc0868354a4fb0f9c20e45c580a61714154820ca4f7010411581bd03d549e61a086f5070949de3cf88c30f7549d617683a2a4e70bac1aa51fd8dc247f2938c435093149be937904104524132937c225044e4182936d0890862423a935c5c90872493a934c5970b9618fa933c1bd03d1498602a9260a4cb497431f871b02d1497e92f908ea4c7420c213907aa4c30fb420d525f885e41ea92ec71d049618fa810c219043e408292dc219044e40f2927c053249d4966029822f0111495e1ed867f07bd49561128368a4a7142c31f5251848e1984228863ea49f083c018841ea49b10d424e524b80aa10e404452498b2e1c6436e86b28f87230c3e1524584564912923c14b036d491602981bd041d20a646088288923124404452438e1e4904281839510aa1a4c3be88c50e554906387880910221df43bc88c510ba140428186910c261caa91fc7110d9e0f3c39f523d8886022291dc60f0c2a1a841c98897915622ec4064835906a18943bc8896a47323544045237a44a159a91ac8d510cd126e3bb88d6892b1254040849aa467112423452318e220f1c33b82450e7a48841cb52198b1a1afc3279218a45f0bb418f45af8b2a16ba916c3a70c5e1cca915c71b08a2144a914c7110cea113439b869709fd489e0ab839aa44b481443352238b2a102c2db521d8d7a194c1d98724a42f1c44911480b8e2248743be88c5242e202c3bb88d724471cec39e868d0c1a1c9290bc3950d26485a910c8d7243f2324405521d8e22202446983950d321cea90dc2e7072548660e685a4a42f0e5c30a8724a42b10fc30452138e22215442b877d0eee231446b87230c1a1cda908c24b074d483e1b086eea41b0bcc1f1520b8c4a235c1c0c8c911210dfe1c0808306fd482635a86510e49481e3898157072d481646a88d2a4071de446e52018a261ac41d451ff8a2612b42578032a3fb165c33e82090bad47ee36f8758a3f314bc2248413090d180e03e808305c1180630080870c05) (ReplayFast.packedGroup 6 0x2c601b80b0816700dc05940ad806e02b2057c037015d02d601b80b4824f0124093412580920492091c0490245045e01c8116819f011c06740d3808e034a068c04701a1035602380d483f3012c0fc41fb809607ea0fbc04b03ed046e01c811a87f700f41fd41d58076075208cc0390231045601c8114882f013420b4419809a106220ac04d08291cee388873a8b7f163c2df4831919220c2439c8c910e51e1e46a878690df235443d401591320052411c89910451f4644c87d08f8f22643e3479191321e42415c89911111fa644c87e88f3722643cd4821913220aa3b9c8b30ee5206e45988208f9f22cc3e747ad91661eb23d0c8b30f411fee40d87fa8fe3206c3f847dd90361f72423c86f108d1ede43787b6912b228c44a488d9146228243ac8bb11711fb645d87ec90c722ec43a48199032218a413c819104d222e40c888c90a72064429482d903220b2432c8651115205e43288168fd721943f547d390ca1f4a3e4c8650f911dc64618770903f230c40f47b591861ed23b7c8c10edd1f2e46087ca8d4322c43504893915e1a823c4c8ad0d411e1e45386a08c4b224c312406b8f1201aa3c0c78700d51dfe3c0806a8eeb1dfc03540158eea00523b9c77300291dc63b88014a7e3072c2d253ef91be1cfa9f6c5450792055c1ca869f0e220e5c31186990c361cfc42bc8d71192215c28352eb8e224baa1c9c71507250e6e38a839a872b1c541ca43998e2a0e62391c70f0e451cae387872a8e531c3c39452098e1e482239fc7110e7d140e38985028a0f1c4c28344ff8e2613fa280c7130a01141638985048b4716342d145a58b1a16929efc05527bd4f7602793dca79316649e4537980a24de2997c04f265d4bd633092f4a6b701549ad52118e3a4842986c67f26194aa602992a88b8b08b42e2528584564a1296dc59525b549f602a927ca587092c96152e780a24b9a398c7170e614aee33a92baa4eb1c7493a52678456499a935c23124d5082e029820a841b014c106420f80a6083a109c0530425108e02a8422883b015420e441b80aa106a210c05508411d5638c87548ea71c643a947578e321d5a3a8c7190ea11d6638c8758a3f71c648fd421180a608420f4c04103d1144638d85108a1f1c6c28743ab8e3a0eaa28ac71b0a29143638d850c8a271c6c28952b58e364ad2397c7170e5d07262cd81c887e316641f840dd809e03722ebc5970bad04ae028812a825f0144097412d80a204b206dc04f01b5035e02780d681b3013c06c40c5807e0312094c051025116c62ca85b08b6b16542da45d58b2e17522e9c5970ba517462cb85d08b9f165c2e741e78082079a0f7c04103dd07ae02081ea83db01040f6440d808610321d1c71d07450e9638e83a4874f1c741d343a98e3a0ea290ec70f243916ce2ca85b28b6f16542db53e1809e4f829ebc70f27ad4c7e38d931ea77f01049df532d8e364cb296cc05325b1375613482651ba91dbe3b78014a7d703ac82c53e994ee04845f953e781ae02849f2c0a30c7d044e03581130f3e1e029f1cc29160a0b0c56c441f883e16641f786b2a40705dc0b88099018920fe388867509161cfc901883ea7c303cc9ee53df87da10729eec0a301b14f6e2ca85b10e0e08d49e24a9ba7b6151c2a68a9aa7b72a3c2a58c50a7b3193c0e6826ea7af1c4c3888c96a7ab112424553d389de1c229e8ce91052e43ca9e6cc5927994f3e125816b050d316629a852b18b14f36630854119114f2e279858aa79310dc21e83f089e713c427953c78292051c38453c58e0a1c1c0a7837ca787129c35953c19846104c5fb53bf80e2008c0f553bd80a2014c1ad53bb89da1c123bec70f0ef94ee69028870a76f163c33986d303ea16fa39cc70f0e714a0e09d9282a763010c9d853b58d76192c392c70f0e494ece36b92de8fb7228c3ed53b189d212ea9d7c07700ea15c40db53ad86ba0c8286fc1f521bd1c9e3878726a437091490d52898a9a262239cc72525121ce241ec8a31079202629e87368efb1df440453ab8c7a12029d4c2fd0d654e9e38a8245077e0e4a43bc041245d1fbe187887711461fba3ecc87511761f629d2c7df101d22ae45d84a11155225e44b86a0a7470104175837506394e8610b8d4ea70701ac9c180b4a73f129c25c487f90fe22ec41d539d914621da9cdc4e9096d4e665319397879e2dda9cac66f0b791e0e459878300d54e4e52383c714c52136459884d09c94e460a38088a71f0a94106538da6d64da4384538b90921ea646087a889e713cc04453899102216a9b4c14b26d122a646488a90d414e1e9c38ac5075e2afa9c3c3b107662cca3c2c78500d54e16425879f91861e7a9c1c78d0f014dee3de81b098ab1c6c38c8c549b53040c0924c558aa236a438c8c5518e731cc29385290a56314a639d37b18c614ec63e4c558e361c649c18c8b18aa151c63953838e361c64624938198ee14bc62d4c498a6214d4624537f98264df65fd937b8a7a2fb29bcc14902514dde61883c716091fd645d87f4a6eb1afc9b9c8bb115722ac3505371916621329b7c7b90f2b23043ca536d9102203a94ec6d109964a742de478d91861e329b5c14d26d303ec0444a0d81fa0222505ca0d141602229b3d21f0fe51e163c2811511321e8a9b2c42925031394514c06b2502213a3e2c8b30f89289e5138a2901114d8e0798088a6c3)) (q (ReplayFast.packedGroup 6 0x1a74ac8d2ad2b1f48841c9558d846607aaac5c31b063e08d40f455898a3214aca73558781f6491aac2c1bb03a607ec2ce85b90c0d4c86021932080274c6403587af105a049c0098414ab074e1c5a48ad9075a2ed2ac0c097018955fe43a86ec89971b1c26a8527099555f630692acaaf71e1c45a46998d320e4aabcc0e501c64112775c039007a00ec7755577867e04b293ec43324f955d643a88d8aae706ec0e7557184f207a2ab7c73d244a15a2aaac2f32aa955b60a2812caad703bc06d5569822e559e3cf87aaaacb19dc39f5563831a3912ab0c2f306a9557e1289274aabb088c98c553b85e60f54a9d953caab70bcc1ea83a4aab31e443d1555780fa0b7aaaac3d32aa709441d5554da6325532aa8c6c30e75553e46e9530a3f30f5c8fc554d909e138aa8cc6db2a31552e3288728aa930424095554785ca0cbaaa2c24129c1550e1ba9520aa832374467873d0e7618343468722aa7f0484197553d8dbe0f543a9553b8c6a0eaaa9cc3c9176154de17986b2aa53217c42e933f11ba54a2a9ac23f075154ce0e686bf0b4554c61e78888aa5f0b949b9552d8c460e6aa95c3d10e7554a61e4873d0e76186c34c839aaa470f44a9155278d321cfaa92c3af1181548e33b873caa430bac18d48c38dbe19fc461551f8d8a4dcaa8ec2f50419546e1e282451b5154661ba8708aa2f18543955515848e0aeaa89c0e7016954460ab8398aa1f0734187550d8dae542e2748704aa1319fc1eb8758aa0f079418f550585da5244a74550384660b7aa80c44d0cf2123aa7fc44b266953f624d8502a9f71fec35048018fce20041b754f98e461f8c39d54f78eaa1d5c35394c0a9db1af432994ec9877194461d54f58dae1d52a79c6d90bad53ae17286bd29d553c60f28320a9df07942d8533da67a0cb2a76c3b30e5553ae2c786d326e553a617683a497870f045e154e790da1cea994c679265153962ec85d0a9c7090c1d888d2a9c3033433c829ea9bf04bc973810b074953763c388c4a9b70b0497a54d98d36225298dd31b0351535e174932aa9ab033433c93d4a9a7211c26654d18d6a5012a67c63d050d533609086d5261d532e22680cd0cf2122aa64c2e90729531e9208394a98b052409654c3845e0842a60c635074547e633f825123f152fe040840ca97b02040db54bb8c46141aa5cd28b0a0552de0a58384a96b0bbca59c1d9063d52c61ff84b2a95f030c0bb54ad80fa127aa55c2ed063552a60a28128a94f1e7c3bf54a583ca528e32d85b6a58f059c96354a188a251caa4fc1672455527612182e70731526e32f8732a9330d7437754978972053421e84f4a92b092c1d1549385da1acaa48c3a904a20f8aa47c6610186120aa46c40b0975522e46b87770e45522632586bb0e45521e05080dca90b092c93a548384aa520612b82dca8ff052c044547d88a21432a2ec6d928b951ee079849ea8f312fc9b954778bee5002396d2b50c5a1cb2a3ac6dd0cf61d42a39c661018611fa909d21309fe184c30c87230fc61cdaa38c5d90e0951be2ec840f0b9d51762fb92daa833114432c840b283215b423d52db8b9e1754313867d25b65174105546d8bb251ae26986eaa8d3129c25954678fc61c92a32c67d0b9d518e0e081e6a8c303cc15d545f8cc618faa2ec1bd0b61516e1739459875e224aa2bc3e7083551562539453881612e29f9c51d280a4fcc467532785de4c9c25c48938e4a4cec1ca4847908e224aa28c67b0dba10dc22285cea89f19ec36e85d70b9e08c4305544d836a162aa25c1791f71512620684b2a88f08c41055445919e1c8aa21c1c50415510696484fea87f0fd4413806aa87b21bc45a44078cb2101c2d7543b9152235aa1cc35d063150de42e8892a86b195c2d75433813e035aa18c4ed0e1150be0a38128a85b08f4302542b8d6e1774376542984960ea2a13c23d0c11509611c837c91071134251887d11064b249a288470a0e123c0c684d0a847210c42c47eb8fd61e02a10c2510745506ea0d8502a35f42547eb8183235d507e04f80dc85a31e043f582d0a83b3ee426291b0a8374a2c3955419894e102c25954178ee21e5a97ec65925f9505604f932ea827027c06c54118cfe503e36b8750a81b145c22588aca817145c9e154098cfe1d5aa03c2e70735501628e94038ca21c8aa00c659081616ba9ffc65726914ff635a93fb8ca2146c9f3928b0e454fe607980daa7ef20f442d53f582f615a29f9c7790acd4f9e251851b2787112c27f53959ca6060c715538f846607ba9c1c23b0c094da622684fea6bf0424094535d89aa1baa9acc24507354d5e11d8608a6ab20ec9a0c84309954cde07880daa653090444a5309a20616ec8e852e98bba1baa96ec76f0ee94a7601b9382a52b1c6c9aa52918e2a4d72947c711268122462248890a50f19e4948482f8e2620ba91dc04f27cd489e2c7929ca4374ef49ac46118c2248ea900c6d1265147e638c93089db31c749004da98e2a489a46ac67123f1232638d93c291871c6496e48c18e2a486a45dc0491b5122e62c793949167014c9c748b184724da2457c71526bd22b63899336914f00ec9ab48a380a24a1a450c661252922661df928e91131c44974487b82d63b621cbc715072d16862c685a08b7b163c2de41d1807607420e9c03b03a5073e01d81ce87f300f41fc43f5807a0fd21fbc03d07ed) (q (ReplayFast.packedGroup 6 0x4ab202dc04900b638aa100ca2909bd016e66c8cd7009a012c74f8e67144a17242e585cd00b61c14b12870680b7335c66c804b1cce013474f8a250b9a58842e495cf1296016c756937906920804ae585af0b6a196cb5f405b92961674ae7804b1cce581c73e8cd719b2013474f8a250b9a58842e48eb70b72015c02d80590dd217d4445882b100e213cb60812906460db24a5d5cf0096399cb038e7d009a3a7c51285c91d6e49ec72c894b12a23ab2927c1c505f9252e0258e672b9e49ec72c8cd719b2013474f8a250b9a58842e48eb726f20d24ae5894b1d2d2896ae7804b1cce0144927834f06920d0c512494b8b3e5b144a54a25809a3a7c93e8e7d0096399c66c841f010e10dc21c94311d5a289493d96bf2d8f196c2d74a259d6e3a5c72c85b51449493e0258e67009a3a7c66c8cd72d8e083c016924f025125463748950ad8f013474f808701061074017812892a32544b62c30b1c1d573e0258e67009a3a7c66c8cd72d8a573c0a38149249e39f475685c90dd23adaae7d5cf0096399c0268e9f19b2335cb63834f06924d6c35956c5ad8a26d2b60c05700b6052475696c109c95b16ae7804b1cce013474f8cd919ae5b1493596c7028e052438655cf809a3a7c21c8eb7086e3ab4219808505fe012c733800700ae016470784b7022e12ac3d28129100a0c8c1a195cf1cf92896374859f14495b26411884ead8f04a401796210b9a1072b62c051069e0d241a187070b92107aad9d621025d493e0428083083a493c1f7834f2b655b0e117820ead83012c733804d1d3e336466b855d1d5210d420d8421005e0fbc2e686b3069204a403e924cad7f06f40f344cb8946132a575c6bd0d762baab5ec1eb24f608dc2e856bb85f209541d154478bae511c2e756b98b6e08dc2d756b78cc20a222d0c6b70b415ad637a86b2ad6703d423f56b181de50cab57c4a30a0d5ab61ea91faad571b3c956562fac5e22d2b54c6db06a95a9636684a32d495a9ea338736ad37128cb4d56a58a32484a900c58f24015a8e1b0916aad430514095569f8d6214248ff83aaad3b4a2c282569b8a325a66391928b26d15a5e17286d50f0d5a5636f9536a7eb113433586450a321c8c46688c5119e20f4977877909164fd4281569390ba1914a225691805a082ab47d66d0d055a3621a8420ad17051c0965689919a2234341568780fa04a2404c6cd10114dee3c1937aad0b1b6ca9b56838cb60a1ab40c5d90d0559fe2f386eaacfb0c1c2d155378e3a54daaccc249049a5662b3dd33f11be4ab2b3bd6410b450b3e11380e9015a59dc167567981d20b3405696778f1a1f92b3ad6410dd559ce375943d0b7959c6178831eacdf4ab430d8392acdb21d444f566b85e60e8a1c8c61f072222a23c4c8950f1159a645b86ecaccf153c3a85665846e07bab31c2e50f0d598635284a90e0a597e21f840cacbb104c95d854711b6596e41e8486acb321744678728acaf1a4c34686910fea210c19784cd06ba134c38452278826489ab2ac7190dbe594e17586b2aca319a43238682ac9f090c1c9564d8bb2592e1608684ac9306f410556278cd21b0c2f3962725595206358961b29020ea2b23c45108aa1032a1cc8db11b24e7443a85a30dda072ca1c5633ac66236ab22c873113955feabf88d8ac87179c2d196410dd916862f385a0ac8321cc45b563f829a58f607e81b6ac774814956563985e20c6ab1bc28b050e07641268032ac6b129c25a5633911a1a12b18c6a50e1549ce36d837524e558be9028736ac5b1af41d78724ac574adc39b562982ce4c7aa77c65b29dd589e95b86828ff74edc0fa88850ff60cd2a21c5fb2886175a0e7c30b039d58960a387030df617441a1962382525886086810b0d65587e0a4812aa9e7040c08b44838c0a53cc305447d890618b423e561d85de0bd41be561b85f209541d45619822e585e1b49615900a1e92b09c42707ca0454af183f4ac2316ec0fc560f805200c420680c52c1b076cb05c65b0b61582623a8496ac0f051c1178343070558162d384730819170e2e1841cac07039c01b804902061e12b00c62f0c7a11faaffc14b01de4c82afec3e507e957ee02680491f8d572633d87588f8357243e055f98c1257de04184f4abeb110c2208087010a1c141c255f381fe127a984d30923e157c607c849caaaf020caab55ef824600440fb55ed85be08e411d870cabd710e421055e988a24ad2af3c6a509695796313863308fd578e41387a6abc3053427a55df810e01fc24e55dd8e061822aedc42b0f05576607f849d2baf021c16f55d58dc219f410485d086b311bc23b863e86a30d643538350aba708f422287030c15574609e8103098a049aae7c6e906d557360dd805f00c21f4c40287c903f60dac2ee81d2ab9712c435955c98f9607e2ac0c0ed2b01571e08786b2ab8b00bc20d55c382060452ae0c6f70c1556fe04580acab7b07040f555bb8b56182a3c9c06700c601a40e787c90f4a1e4cadcc117001602b2ad8c06700c6003400895b0ab6f172430255b5868a0cec35955b386921acaad8c0ad2ab20452ad7c105022956b62129456ab5722ecad4c7ab2b4f1e7c08a55a580ce01a40e995a382361f243d255a1865206ec0fd559f8f1a1e5aacecc1317ae1474618559b822e559c092559985e200caacbc06300d209a41665595812e03b406c55938d2a) (ReplayFast.packedGroup 6 0x312beec23304f20b82bedc4432fb308ec30556c9826e0f9426283f72d92138a270c8a90fe60cb226ec3430251019e26e806709c15f5e32e8732802700a40624003809a1314009800300021ebc09357d1809204dc3c157c78b5e07a20e8c1bb03a15e5e00780d28567094c15993e4adf303cca0955a38472555c1c24fa18b5607aa7b8c105027a0452760c1430f050fd60a186e909c9002601e881b0f0600241fa4dbf81e250ca3c9c7931f4210b47d38fa51ee23b043c98fa1085a3e9c21284f500fa36fc7d24f3d8616046a760c7931f4210bc7d5842d2f8e3e9a6dfc42509391e4e7d296f901fa568c03387931e7a3b0408281150f461e4403184252c12127cbcb8dbeaf9f513c30056f98f2605c2ad6c17b2df11e4ead68fa31f4a10a47d38f710f255f2631386350505568ead68fa31f4a10a47d38f718af23eb23c9d5ad1f4610ac7d58fa500ce01a476097d11ed25f2411e823104763e3c7b88f83061606ec3c98dbf0132571c12d95a32ae55f2676097d11ed25f3c2ce840b2f911f1603380630f895f267d2806700c61094b0495f32f9236fabe7d5ad1f4610a47d3842b1f561094be757d5808603e423a80892fa7009420657d1ab5a3e8c2158fab08523e9c21285ab046e5f3e7d686fd0c155f3607980d6ab8f03e4ae3523d847648f2be5c0a7014a18fabe4c7c51f055f1e37e8facaf8b0bbc019479384ce1e4abe1c03103d15f0607f8498941b05145065781af020fd2a49c71d29254976a14925d257b058c0af92bcaf7f11242314c5ba5721a22629c6a50e112a466298a9d152214ec5524c5398b6314c2a18c7698b7152429f8c5a857b1c6433f87510d4618fa15ac2bd0c6a0ad214fc66d053d5ef62c7866725a95eee2fb95d4af73195c39957b7a4ea5ed63178732af67237c39e57b19d56131474d57af83b60722bd6c2f32841489698392250ad55eae0779412af535c44aa48512af4f1914b1657a58d6a5a9a9d0c10327415e8e09895c2af43051c19f8128ab8f11d406241118222571abcdc08d2f355e7e30092238cb2488abcec08300fe06dabcdc0e1015d09de13b863eaf3310dc044573382665ccabcbc45b2edd5e562ba81b6af270ac4a195791885e1e0abc7c74b0aad5e363799620af17110c32d860aaf13009c06c578781e60362bc2c80506dd0a2e222978285030a04317828aaf070534b8e55a78b5612e2425c4e32b4e212abc0d6c909bd5dfe0a7870307055df62e4820eaef710d420d5779829e0e12bbbc14f2e895dd626184deaee7079cb6381eaaee310e420d56d5adaa06a2bb7c08f015d5db609c81852e995dae11e8088aed356a47345767894e144abb2c14d2b5303bc0db47b1900a1ec29d0c1312b524e82bb1c0f5036d5d861a1975f845e0df2baec0ef01b15d6eb10812aaeb3040cbaa575783524c5c1b65755822a1e7c3dd81a8aea7053c92c5751886e106aba7c7bb03615d360819700ae970d0419b86b2ae9308dc92557478dbe1d52481c4a70a1d2406481890101115c0e2649702ae8b08f41c35743888215ec27a5741809a576ab9fc01900420222b9ec1c105f95cee00b801f01115ce618b86b2ab731e34adc573782760c2492a9615ac2a046ab9ac07d010213d2b99c04902f24c6ab98d6212c3d5cbe220972d81fa125a1f4c3e9081956c6454887d0b8150fe02683e5287d1f1603482672b6207443e287c70f1e1e8c056800b02295cae18b81eaae5304e4ad7409d8136027431f4007807206c43dd87bd0f3e1e0c0038114a6231394988836eae4f16ac20657258536033ab5fc22b2d7d5c8e3de81a8ae43063414b80ce8f0b00e43c2571f82925522b8ec03f01ea0222b8dc4410af2127ab8cc4c502495c5e04180850b921822addc43f2b755c563c0880506d15c4e0829385827a04549c284deae230434095570f82124de2b86c4210846020401580d6ae170534b84d4bd2bc15c1e10b81bb03a55c1611e82350b615c0e0988103032256aa001c8212632000c20a5701835649dc08a56ff8866515a91ec0ff24795bf6153820d0052035ab7dc03d085a4c62b7cc095019d5bde04f92bca733013c03682bf05bd358e6b18bb717220f0453e4d63a7320f0c1e48a569a630f245274ceb99d634c46b1830d19cd5bd60718cd2ade704c49d0c103024534ee2f08c1496db223442d4b6b8b2a165c5b48b6d0bc22daa696cd2d274234eab78c30d2ae55bbe3d181149ab703b46ad56ed808200fc14456eba6321ba4401836eadd3023c0564d358b2a166cac64b7581ca334a5b8cb7516e133ae69a8ceb060e338269ac309061634d2b73c31f06fd34b6111821d1a595b8eb71877eadcb1e0c3bf878f2b731e7cadc56e38f3e046a6adc09701ad353eb718d5b0432353ab71c227043a3502b70c4372d955b7e3d78124adbb22544078398adb701fc03e8386adb302140438386ac4f190cb13538b824a4e2c26f56d78bb630825bac5db16e95b563dc87a902455b4e2228606ada3188c28256cf8b2a166c11b81eaad9b149c2518500ad97165c2cc841cad8b10ec20656c18a26300a6b6cd3b19ee0c2c6b65609887603e4b04562591ae487c1ca55cf8fd60b32a18d27b056d28a65148a950a8e2a22514c54b0a9a312a512c23d06f9254604280830c09252e42f933f0729213e221880781fe12722e6c16502c200ca2e5c6690d86)))) (q (q (ReplayFast.packedGroup 6 0x633ab26c2052c99219643285f4b19f0d7438558cd85da0ea2a9fc6d52a7d632e2ec83f30b5d632636c85ceb18f1a9c38558c588922252c61c679112963062ec95d4b17f014c02a85d68fa318f414247af83ee1f443d747b5810e08320acc7b502b162f62258468b177059cc0358b9837a0d5ac5bc1bd041916fe33385e10d8a16fac5ac3d52909536ea6d8684b167059cc2a536fa6de06aaab4d569024562c693b81aab15f178436286ecb15b19642d9583587aa60d2c0cc2f530314ea60178031275162ae061960125e562a60188401305d629e17b8032b14b5afc37096ff0ba9628e37085d4b143188c1cb589f8cd61a0ac15d5d5305647f2c4ec33d0575626e04280830c15455e07b9156b133190cc4bc5e70d0562562d09645ac8a1a0ac49c80d0a0a624630e9372a9cb1f7c446829d0d0a07c4a72588381866214c41580985de6022c47c67b0dba1742c46c71510b2217c9b9933f0c3e0e6ac45c1db0505220e2098883240162262a784aeb10f02e40b95885836652bac41c6610c6a5794b5b96ed03be124284ed09d1ca2066c7b1580984926022c40c62d0c7a0a22c3fd59502e561f61278205039161ee020803f05010e3e1c79372b0f319fc1ec91fab0ef07c42e85121a24215e488f4c3f8c8e190c61f5875805e05a2c39c11102d154be364952eb0e303dc0624fe5a0963f940c88f4eb0df195444a586d84720b5ac35c1d90511391e723819b1ead61a67218f53033641aabd0c1092f41619e7268f5f03364262c32d8631f52062470d5863830a060474257e7afce417c7a8819b1c815f9ebf38f9903123862700cfe720be06447a84dbd9d723b940cd8e009b5b373c6d6819b1b793e460bc8f90b0c319ac344585f830a61760c48e16b0b701fc03e8384a217442c73797a103023e2ac2cc3d730af09441d358558a1e1444358863d0751614e23884790c7d554e1eb9552b0a3223434456438c86590ac27c6430bce1684b228684b09b189c319847ab09708e41c25849af6a0ea2c23c66d0d0961162fb97ad8db217426acc17701ee480a68dc3d32f590a7e3ef86490cda090444a829f1a3606246ac5491a9220e92c21c1492e2161062ec81cb0b6160fe117820cb07b4a5c282583b90de226a8abc23b05c1324e8b38f970992455a463c8c70c7a1442637cc6f192614ec640532f856e4cbc15f58398c1216c2c1bd82f010e10fc0f385b0b06b59ac31a91fab06711f423f8043089d170633884131106170290ac5b1242a16dac18c385063960be2db96b903cd60b644085c0a8832024251853d2882235ac15c23d0872182ac14c7df0fed609e9ce888d0b460994342582585d60764c0c5823828e04aab26c67d056e59342e858218bb21a12c0fd41f01ba02841d4581d82f63a22c0dc2e902ae128c44b94c8b033093c10181c8a6b757548fe843926b6498428958178c364ab2c0ac64b0d76168a257d80f0b9a143c28884af3027115c0195811840e0722c07c4ad08aa1432c06c4510186198424054b98896146ca5c9488adcf5b9c18c580b80620fbca23580983b20722c03c2ed285112462498490b00b1c9499d88d2b007092c1415801aafe172ab6ec7152db95ffe11e860aac6719a432185cb0bce58cabfed53d0c6a5f9299cc67d2baa08242ec9338aff7092cb3552918a8a055c39e873b0c36186434b9290aff347f4bb895d4afef1afc2f397a4ab1b1984b5b958d050d506e225851b28355fd632786bf0bce5e94b209532afe70ecc12082c3243a4f64bf4c7dd11a1519ea3392aca67b191435e86c30b96179c46d88d911ae4e7443a87770b461bb418387248da71b4c0fa933d2fd15496b16933b2a495fa62ed93b6ac9f0b9c1d6964eaf4b0d8436486ecab0b085cac255b18b1e56c2003c139000d4c460a193108c7718ecbf4548b8c8a522a9a9c64526a5000e2148002af0310b4bc0574d82665d32425c13d109550fe213943ea73301c49cc570182725c02b30c4b12cc1586609d9618a8871a9ca2155c1887a5702441c5431105107e02a841e9123191c448482f889620bab3dc6cf2cf55b2621496c8aedb1b0cbd257218ac25db2b2ec0952e41580e09996028c4319d4b2e43918c420e42afcc4452bf11fee36987faa7eb14dc9fa57f18876515aac9c6172b25511e33d9446ad5719a4b5544dd829213721fac43107e93cf609d8f3cafab10ecbea4a0d80a22832b8cc1372e315bc610b96f0adfb03c4b7e57ef82720452affc23d2bfd57f621495fcafdb04dca795611843a58420e7c221039d577611e95dca8571b14a1554d58a6e5352a86c75f2a195f7607b97dc9f4308dc7d0560588865812ba1c14d2e855cae11a972aab7708dcadd577f847a5dfab93c43f2e4d5df6118977cae5f15ecb975573842e55ca2d0c6430b41170e21c85c2a40319c49005571846655c2abbc1472aed22ee09888ba91731b2c45c48b3845a22ca44cc71511315fae3b08730ac9308acb24405b808e016aae4c6dd2b914f7e21a93dea50b06f494252678082499ab3dc3c32cf64a4aa23c6dd288d5fa608880a702d15f9e0c081851cf15f961ea966aa917522cb5557c585e25f129a6c44f269a057c1d45353a8ce5aaa94ac0c30b2a114494a84810c7e05840b2840126a5532e2a194caafc74cfc4688726ab23183430a9590afc31b842eb536184724d82befc40d0056) (q (ReplayFast.packedGroup 6 0x125c46b921f11b64e7446c83c30d920ba438a87330cae17344558ad52c9e2d122e6cad12c9e2d0227dd49b092f0f0c36482e90712125cac8996309f64e1c35a88d910ea1c54cbc8ad10b9a2b343078ac708165004a3684ba8b9b241c48486b511ae1ddc46c8875094e58d4a3584b909a610f456384030dde50141ae8acf064213ac0f181dd01121734c1644fb892e1ad446b921f11b20f0c36482e90e2a13eccb6860f2a5a65e45e680c302ea05441cd861f26e6128c5f7596d892e13ec1e187350d921b94174871507120c8ccb6997917fa129cb1a84b9087a591c289971f07be29cc3b28fb902422fbacbcc6b50c964eb2cb6c4972a5b13ecac883af07862d04b138b4489f756441d786b511b221d41e186c905d2196cc6b84fb06ba53c449b952d0c1e2cdc911840b018651ac0ed848108a60b72a96c2e90d920f0cac883af09f60d74a7886b511ae1ddc46c887532da51b4a96596d8cb6635ca7785b1280216bc49b8b3d03c2076c59b8403094e1734a028b3f25a260b60da817089f71ad446c88750dde1bb426985d929de500459b865109f654b6b1a8b3ca41f0f9c2064497892e235c1e182e917ee128c29e8a9b02ae29ea54dd21f259254b224bcc05092e23643fa83c30e6a1b24174838906462fdc6088a9b07be29ec090832f06ba0d845a496352c724de47dc856f1f69125e60284970e2a0ba446c86b70d9216349b984a10b3a21d4907982d32f21144cb6520f8d922fdc9078b48892f125ca2a8c1a892f0f0c39a8389094e1b942ae876706460f7cb1a9735097210f424b91aab2f31adc9d659778c8e1a22cbac6690d0565ce073931a95bf191c56f597184d259e2c37c67530dd65be38d85970cfa4942c16c6c905d21c542539635097210f420683e9301e60b42928615275a48d2cb6c61530594eb62c688db11b24e7443a9373094212d425c84d307e64eb2cb5c40b301951aea00840b0bb251ac25953aba7564bca9d6c5a50dde072c9d6538b826e4e2ac65c6833196119a968c4b9096a10249685969896a12e4273840caa5b54b42835967837a3e82c62c65131895066a0c95e8b2cb103425c581782a24c7a307c65109f7146ca7c94030c1e13ec46292052472605acb1c3b12b2122ae43a88aab2c318cc240593f8d6e0ba41b081cd2c9e0eb4c9f880c9157163435b88ab0b415e9635c97a4b2bf1c5412186491129483e26a920e8b431684b3f83f309a612cab3fc6b72cfd657621e84b8acdf650c2a0966eb2b70fcc25c59598d6e19342d153ed89aa159a948d3ed24424a42cabd33f11be204442e84a30a7a1cfccaac6190a0d564636486b52b21654e2f092008f8306ec3e081d2a5ef4bdc37759518d361412ca7c54717d5650e33a85410e7d624e33a85470e7d564617483c32b221c94c499942b29b091c15c427384e609ec31f5817b02e0e6aaa2c2c32a89100632c844f080200cab41c24b2d05652e066854d1d1d1006200847ab2930fccb3a5947819a5402aa3c3612a8d651612582d6b2875644a335893918a186c91c9292ada30ba41cd563b85d21c4c0ab992d31265b42abec10b025d185e11a97c88c1f55f430786172c761c8ac85c633057162562f39894a52b642c94a53538cd24d4ac3bc67b0dba61daca0c2491f4164fe3f6830eb277189cc9d593d8c8a1c8ac9dd5e5090264e621d849cb26f191c1618688a9bb1634a6e9488b25f010c01f8480b22f645c2e5582d87860ba428685130a4a0544c97873aacf7090cb3d546f889206be341946f090d06b60d6805f035d2116c168844ac9b093cb265517a43e1ddca8b8392a6db22649b693b6b26b110c24b59338cd2522ac98c24532295b46b68839aaceb179cb3a85a0b0df1124c37592fa4420e6a6d4c231042116fe0fa85be912f188c30e88971b5155f638788a926e6235c465957cb25b0f041748157311909b62f085bc84c7098c1368894b2571b0c983592989362022c93c66910111f663ec93d8b24b0f4495659238792593a180c5a306021bb2b34c35d2cd1648606382beb23f0e64c8ed23910e10a7e161829eb237055c38a951b311a2034c488506b233062473f591791ae487cb2759158cf2112496a58c3889a630ac89c5530ea94d069a088d8b22318d4143557daafa1c8ac09d80f3026143228ac16508ae1452c87c203265d643633a854d0e6d642e31a92f2b213346cb5d820cafc70ebcbf1590785ce5374b1659058c862252c1cc17102ee02640b4583783ce60dcc1c56fd845a5bf2c81c3c52a49538612183c505865382c80c1672851629e17a98a6b1ff465c8d086e9229163f60b3922d30aa1d2c39758fb80820c7ac7cc6a70eb163de4679402b1eb1dac39755938e22564ac79d2050b9558eeb1d88c4acdf126c9b45593ab261a849b9933f11b259baac9c61f2b255f8ebf188c0b1e33a240c4906c8163023407080b0b1df08b416b53018e3219fc98055d78102575ac76c7190cfe4942c75c16723fd63a636f8752b1cf467c744819b1f59639606685491d55638e1769420a0e33a347d9818120e1638612392f2a4bb0bb4125925d114207649a65569820604c4ab458df829a06dac6ec24b2fc950861eb9420acc71b24b3158db85d60dcc18d58d98cf6173a41ac8352f7d635e02180410b6d63562c78671089a2252a8fc58f2a3d634e0a39322b1a35f1435958cf8bb2) (ReplayFast.packedGroup 6 0x67be2a48be8b3db033471559eb8bb267a620798d8b3cf0f1c1e68b76b3cb0f3c5c156738bba59cacf1c5411749649633b9924b3c309c4074826eb3bf677c2bc857b213d677e8f3857d211967763279328b3b704fc0d8931706d155d6361992b2aea59fa39ec7e30e7967661e28396b3af09041c046998e7a1cec30d8698b3ab0914c61588db11a141ace9c081010a06dace8c8db2a4556163e987c92b09549e38886750892225440788db2a4e0e4ace7c7c71005211642284d0b39b176c55b59cb8cd21cf2a69c71505d2048436a94d291071b4444159c9aaae4d1ace3d5d72f814f9e29f93e68fc3176c3f059c591ae548a246c66d019a1234aa259c3887208dc30559c194e60f245d659bfa7ee532acdec6750a821cdacd5c44d335555fe361957f32552c66335866d163166ee60185e717f966e62748708b1170924c4559b78cd2152c3668736b36b0ffcc0658738d7a4fd2ac4d7cb30e5511607d82e0a57f5564bd1486d89aa47b2306c86d257e562439e885d0d1a1834a2259b3813e05a2cd8c54d25d566be93e84baad73102c23e96b909215dae221976ab35b3ad40c08fe0b35719d4a2059a98a62669e3669306b34b14ec9fd59a38a325222cd0c1c306ad667e3488722b33755d440455ef907a123a3d6c7ad0f9e57baccac08d019d66460c08e8eb31f10f4021804f01e24d82cc3c3f30975044e09e8105022563de07b82e0b1d71c4ca0684a3286d45be8b78c310d422edc36497b9183a1adccc7949b15b630acb2181cb039a48bc5a5559db1d63b628b7d16f180e1a845db89c313824b1a8b7d8f7330e0c8c372837f2b3a2f5c28d871f0dca45bac7bd59d17ae146c5f484490d6a1a845db832331ee664412898cd14fa05442a196690a056646176851b0892194435a870f160e0f8c56d93290d3659a49b4853b17f163deace8bd70a361ad44669402ab3b5674c7b8c06ab3b5674cc88adb0d6a1a845db86e5064613dccc79995169652ac9178235296e0e140bb84eb0976156c23a8582b32b0b941d9921d11961fb418781cb039a488c60e58f78d4258a45db559d8d422edcc7b86a1176e567460986e50e3e1d9c5f484f70a52664e2ab91f2a2df1d948b759918d422edc12588a103961ad44e189c10d92663c9a68c1d2c8630aa9a6c66104962284061840b03b64d34240598f86ba52accc3559d8e3e304cace851931ef58a460343e387c65252c20c53f27f559a642e98f6a68b128c29d9368a5ef2234b4046a1892e1a84b3486b5160e610497b8adb0ca60ec49a28724b0830efc24b86b505d21b24cce8b4b274e5494406864b0c22194443a8c1d094251ac5eb52f7892e27044e195990d422c1c1df96690e3e0c8c1c483dd0dca1d94ac892f7236e0d74190831b03be56ec358860b088a12daaccd4a5332a541c2019598a5ef125c615966925ee3072c02c1030f0959a624b8c3129362b6c3508b07077e0c8c1c483dd18560b641619111092e30c4a4d8adb075a5ee45a5966918391fc622588948d43125c37283230d421c7c3b287f106fe661ccce91488fe31a8435a8497185619143f88adb04860ec4c028a7c8fe31a8424b8c2b138627041239995183a4bdc1ae87f106354bde35a86c92c86072c18f87f18d62666a350c49705d21c5436499a1330e667ccc78adb169630c460e83ad04861ae432b92f709421a94350858f184a19f43f885d933251fc695596bf0ba11a8635c86a111521fc445b9840a5ef090c1d6849733221ae436492f6b31f125ccc386c90d6e663cb218adb039a2d2acd0c4972cd230c4ca4d7b9183959a624b82e90e2a1b242c6859d0d6e30acac8994909421ac445496690635667e24b949b1861610618798410dd966761d78b4ab337125c36486b5329230aa948c3c925211f0610b87c0a4a31c6c92858a98cb262a2b2ec0e52cb95a9629596a4b1271b34c494c3f8c8a30fac08c2f5302154ce3279532b333043426e55ff809e57faaeec4452bb9662e3ae998aae570704b954ed982ce173476c54398d6e50e2ccbc4430c1601fc24f59958cb652940f282892a0e100c05c97c4b3271bb4cc8c8b7243e234c53e598f892e30aa345c64710662234a1582690d15663603f860aa857112c28b846889f7177427d942a8fdf193ca9981cd0fdd652625a84b909a66522b20c64f0bba54ccb20942a8de31fb443a830f30821bc2cc5d3490a9e189c316966733131a94286598786c22d2acc2c65f2691636636e98d8b307179c69d461f90b2217c9b9933f0c3e0e6292bc75124ae1d52cc0c24f07b562660429898b2ff0334758597d8386084acbdc75d185165e632b98d6b2db01e40208077070a0c8294ad87b0e364a5241ac4491069658e29b93f2b2b32234c4f566d8bce59fcb36989eb13301f424c586f90d2159a9a2d33b274d1f863338682891b12349a287e08ef71dec150582d968a2b9c1618abeac770d84573559b878258ea9d3c2e9274d564660e85e7185554b6081959aa8db09141c953ad8c8e6182455c66b3131183e95a85cd8c5a1cca27dd64132b1125e1e186c9092e4ab433a85cb17c5125e2e686b70d1e13ec24b88db0e2a5f5cbdc8ad1179a090cc378bde8b9b125c2e684fb07861b24174860f2f721ccc397864111ae487c38a93ad15a2090c1cd815102e215f4b1a8a7302ae2ff2307c4970e6a1b94c7a45cd89f6))) (q (ReplayFast.packedGroup 6 0x15f41fa8d949a3f1ab407e8d29096933060989804958305140db40d3887e034c07080e515824df468e8cb881a716542cc843f081a116c069878f2f362b0407e8cc10d5a34660db82d7829a12d2069c7a10b2a1ab431c86290b363464069800b011a2b049be84b5195a0a1cc5e8119343233aa069c2d70b2a166421f840d08b6034c3cb878d015e2b049be87a10b2a10fc2cb8605285a08dc65d8cb51e7a32b2660c6a30b2a165c2bf857b0c0250b43844ac18b2a166421f840d198218dc31c86af0b2a166ca39816b1aba68645604d19887e3472560c3a9063e35ec6788ac11a710b5e2ca8599087e10341469a5f1a32352c14b8d57047618dc314847f01ea51cc16b4d19851a697c21f937d1a3a346401b8cb7052e32e268ec5950b2e4e0a68ccd1901fa0a34d2f843f008e350468f8d43044a34746a68d298af6637a68fc5950b2e50b268cc7a1052e346268ec4291d8134662ca843f0b2e1814a169383046e354c6978f3d19c92cd62ca85970b32349c21d937d081a32cc22d8037011a0384057878f0f161e54069828d166a697c68c82972706347259ac7a1008e34a42158cdf2f4633f459a8d1f027608a43c14b35966a348e1a196c2966b346414d95771a452b061868b3516b60ec45605a518d5a16542cc9a510819699e2cb927ca6fb16542cc843b34cd3126624937cb5770514aa45a0780a20424d035ab98dfa1802d5bc4851b1d567eacf80ac98cb16ec5d74ab7888213d254cda9518c92a3655b8a9908262a32d03c59b0b3200fcd0352d9845a0a9c96c5ab5811e03a405648b7916e1baad59c7bb0f3e3cf2d58c79f2f456abe1139740b55b02340565aab855650cad54c45b2e5d6a9e146941eb17b08f438198bcb54b0aac99b5aa3809608743bf5aa1829a4d1a598d38716616a7e2bc849cb53b1abc18d8d34b53709acab95a9984360ca40fb5a9797fa07345665a958bba176c6135a93809e014c15f5a9184ce59e2d47c68525724e9ad46c5970b3608b410754a78236013421594a6a98f055c2968519298d6a2e0469678b51302140438384b50f0214043837cb50b1aeccd25a83b4b230aad40cd8f34ff36742dd8d4ab4fb053c3808384ad87165c2cd96c2a2df45bc61752bd8c721abc95e5a7b976e0efc5c85a798d5a12d2c8ed533323a593ad2bc5950b36695ad3bcc3134eb66745db46078b2a165c11e843f0c0d69ce14381e8b4e308c41065a6faa66218c465921cb4db0514d35c1b70af612d2cecc44d33b169a62bd963eb4cf11d42065a658d5a12e295ed2bd0751698e2228482b3b703acced5a6181da02226b7cc2508262fa2187c2e7075e0c3a6aec6290e6534f669e8d5d04ce331267dcd3d1ade0c2c67d5a5f84624b62d2ec5950b2e696e040807f0c09696658382c315b5695e11981e8b4ab13a43b45a538d5a694621e84b4b49f002cbf756f782125bdad26c709088a181285cc309061642e2d25c441093962f622198bcb493039cd23c13903513c5e78b8f030532383ad22c44b089a2f12c36c0fb30d94d8e2209362a45319149145a4395f20b0c5665a418aca4772d1fc52d0a0568f646a887f240168ee36b875f2ccd68e67548485239d68de8e591e721f61d6c2dd860923c968d628c986f34674b243bb940b0d2268a2d18c35105f968be2248620a5d31b1497459d78cf61b74c5f57498ca6675a4f3c0412e91045e08b801103a527964f389e5006568b66159a2d0a96151c5455a2d952e15346275417a82e0342d15ca7717c615245f9592f8db62322c90c7032e855e6602a9798b14318f4317992eb053059c90842a1a65660a415057978a3a478a9c4c1f1324122b622688ad27124a7a949c1472a91490e46b921f11b21fb446d87db273a193c12182e7075a1afc0e69533252609bc18799e1062616942178227250520b6c509242882f01ac3c1882d0f325e5c20b429d8ce60a72d14c51b2805655e2a481211f8d535e1e094d68e7f11349a293f7091d186e35e93fa873714f4251995715360e6c46b861b0e7d689e366854b0e7d4a7e368929eb1a31c6c31b845731a16896365873eb4474cb438d850f0a26115422b8559314e1b7c3595a218cf6081cbf059d98a86140ac82c58d32094b4e2c6864b25a64ed23bec77d073111ae12299d888cb11ac3098464b17b165c2ca8606ab1f194428d98bca62f4c5c0d847398e726884349958eb4434ab43468738b43f0f0cb555a1da69608329d3c6450e490fb62eb85d107da5dc29d2c5950dbe1c64317824704a60b74b2a86b3305e100cc53429d877e4e9c0fa93a50539686eb24820b045e0c62d0cc23703d1685e17c82550755685618f831b046a52dad09cfad03023a22739ce7303023e3ad08d2df05b1683e20184b8b2ab481497784a30a7a6554404529f8ce24a7ad06c6cd2d4d484e251853d0d9a484ad05c23106a16826201982ea1bf0f2c86f554f90ba553ad03c09900654e066399380a2df45bc5c8583180f2010403b9830b40b499cd01c5d733861742d00c5e70bba307acffce7d1f3a0604831551b8e2a546acfec5dd240167ee0ab95110d3e1402cfcc4a302ae141a951c6612545546e2a18157089a6754407885b2a361a7c28356738d8e104c3389672b3ef426c3a59098a6bb1b1c9ae58978cd6625acfac3b115b567762c699dcb2631c54c9859f38c7a11eacf8c5590a19) (q (ReplayFast.packedGroup 6 0x330cba786078f1a1e7cd2780ae85a3181c6ce893d008a0b445928229044e354a168da650b2e0b42592c2d7034a001c0694639808a69e4d3286310c72165c2cd82151a9e319c107989d041924f6d3c814f0c5201143039a6534a218dc23f843d0086165c6ab8d9d044e030492c8d4b009624f4168c42b05a124f60699a6505ae18a4d28863708fe069409c8d1f19821e2e6899a071a05181ed3c9a650f161c0c303478bb4ca69e421e85950b2e181411b81a51ad234e4d5982d701a61e0e0d2813903610b5e02280d301d6355a155c0eb03610696d32859724fa33b467880d3008a6994d3c8ce501d6694422d85950b364df465681a519ee62f4673813f055606c43dd878d016a096c1339a1919c10aaed329a7934ba10f42ae849c834b6994d3c937d195a00dc069804d008a33940759a5108b610f402186310c72165c113842b05ae339c0a78cdf0556338c07984930b760ae4663979b052e1e3c3c58b250f061e540d2999485af0114d328ce5044e4df4656803701a603acd28845b027e5d043c7979b2ede331cb7c8cdc855710ac0229a6534f23394113937d195a034c02680eb34a2116c0d18043029e0aac663804f26c608d46708267253a05bc09996f719b50aaed329a79087a053c021925919c616ec656804519ca694422d86310c72165c063979b052e0ae43c789290f9e0224b08823503763382022da6534f2694421e80430c6e18a4155847f01fe347416b8cf716d633b40228229043a339cba98ce2808b034c16b9a6534f20114673813f055632b40738037087a347467b893d009a10ac9bd404581a60aacd329a7905ae32b40738037087a18a4d28863708fe347467b80ff08b6010ccc79361198e014402280552f36336c676878f0266576a16bc93d34ca69e421e82ab1a3a034c35785971992039c0718cc3195649f496c998f197e32dcd4e831d197616ec65a830b16ce13a416b4cc999921e3c3d080d30272046c17f8d350c526994d3c9a510c6e0aac23f80ff087a12742bc84eb09d24c8c67d4cc9b4ca0aac2cb8cd5199233ac694d27d197d33ae66a8cc901a669943149a510c6e0aac23f845b129a5e6c667da7934ca165c667927d2df23442667d6e1199d3356d329a79087a18a4d288637055611fc68e845b01a6330c4a6979b19973454b7c8cd4999301340698139007218a4d329a7934a218dc155847f01fe116c21e804308563324660877f0f0a1e7c005811b015e0bfc6578d3500a232d49b08f3d197533263149a6534f2694431b82ab08fe03fc21e80430452088c10e8cc919765d4c65b4cc9b4ca69e421e9a511a3a116c069979b2a26096cd2b8d2d25b2332a5b5da6734c9253607397292ab25dba49ec55d0c526994d3c9a510c6e0aac23f80ff087a1272155c0f70b361654ab89a6526fa69e421e80431a520aaccc7936100aa014406981390d5e0c7c2cb8d8f1a7235ec6698d03061a0604a96894d082624f2155c0d31a5204e42cd85952ae26994d3c8ceb02361e9440282ab0f462dac9be843d1ad234e4110836906465b8468e9a8d1992363c6ce8d2f88564c62155da6526fa034c03096f51ad24b641b48d4b064a0aac6c44d2b82361e7cba74d29b4ca4df46784d278c721654314859b34e634ba692c0f13555347e082878499fb08f49904cdf8c6218e42cb859b045e08341079259067a03fca304cd781d6039c65c4201898a0802664c04d0096351a5b7c17b26de56b25b5c039007633825aac74b07bd105e685842b1a01025e04b809f02e90b5e2cb8b6b16aa6a542f38b6e81a7034c20b9a650d5a0b5c5b8c57d09690b5e5b886ad05ad2dc60db85950b3202045b84cb3829a15f40db4c6b8dfe181a069da65082e034c6648d27087603cc3569a9f09690aae1558d5a98cf013c02186370b2a18a42cc843d029e1034d30847e882f034c20b8d2a96e3103431b862901fa5aca20bc41734c92d562cb8b7116d5105e35684b534d218dc3149a5108fe565466b40d3b4ca034c5aa841696eb190cc4a4b55b4ca347c3568b5509692d6610c8269052e59e25aac59724fa6adc5aa8d9a96af15c4c6f4b558c5216542cc843d081a18dc23f8571166b03d4c6f4b1186524e82459c1312a59105e69385950b3210ec206845b26fa32ccbcd878f0f421ab466f84b502de5e8cb8f8cfc81a769942cb80d3082e49f46924417b4ca16542cc841708764df4206845b34ce32fc07e86ad116669b468048b3af361e3c3d097a319d9105e20b9a648d471e4405644178b2e0b4693e8d8e81a7699459a80d31a3e3674215840f0c62031c31c859719e222cc6c482d1082e1a8cd408d4b057e0a6c58946a3b51a0c8c1a18d0303324e8220bcd891b3a031c31886390b2a165c6ab82bb05322c4458985db16290b466c48cf1007236742158631018e011c31c85951ad208a409d86a31aae0aec5ba8299082e0b442ed8b108d4735a46788d9d00861a8c35785950b2e6a7469c831d06162d5c5aa893d34fe17741168b590e1610f49b548b399e21abc2cb859b18ce22ccd408c6b1ad26a7469c831d06162d5a635c59713c6010cd2988b098cf367402380c71aae2dd41138c67198255dc6814c679b3a089c01c86370b2a18a42cc8d69027601ac4298da11a52319c21e814d081a5d8c23f4c679ad2367435185950b2e365438586e918d66a546334d298aba) (ReplayFast.packedGroup 6 0x6400b801b003a112c28b94410cd219d44f24969b2f22714592807700ea01e403d8cb112ca27e450589cd08964ec450c8517288219a45104965afd632ea48ac041008628842db865b1229258e0248cc092b7256c4afd3b11389256e59280431332257c4b2853109721284253896312d2285446b92c9281632ec4ad499993322c9402189d5144e235c9648cbb196212e44c884a12816260a513cb2513aa2c9436787370cea2622511c6bb2809285633488091962258a4ffd21d126527a633486452d4d27668909122938b32c44c889e9164a27644e2898d0a7a4ff44dd49e9808612ec26984b90d621284cbc8cb113b226444cf89ad0d6e163459286c30e2201dc03a807900f655d4b3f87af0a7a22d4c18893f2cc6257a4ecc9c5164a010c4ff89d9144665e451b84b9184e129c33489d3142927662ce89ff144e2714592801d00f201ec30589e9083611243109465145d274e225851b2881271665a8b25007e0104021807900f627144e892231986288a4e2ccb5164a010402189c513b22734cbc85b513a617644e786b50cd233163618043097612e426989c7094e1bacccd89c893b31cd403b8075007e00d400e8041008601e403d9223097611f42bc856d0c1628844fc841b13b237eccef91f71e6647148e9813901ce17c4a1f49c5996a2c9401f8041008601e403d859d138a330e25d847d0af215b430595e90f6a244e9a191f68f6b1cd43da8912938b2c943618cc309a6271445a967f139d27164e38b25240a4aec4e24cc3808612ea65fc697260d32d603b804300f632d265dc075007e010c03d849d08f932e62c69374908f128c42394cc964b2c944e04cb789aa1b1c3774cb589ea12ea42ac855281932c6021939e995f19143944b25944e010c25d803f0032005c657899927622c9465a8cb102dd32d69d7857d30f2495a658d39f02d132be01f855d00ee01d40db8176995b4cd431199fa99571944a0d4c6b832a06347b04c679c9e06447094901920265b25b5d025061a41425b3c6b109712c9603b804300f612ec51392df2a1215bc27a4a278086281635284b8896f1ac425b49ef9fd2558c7aa49df844610bcb0149dd82ae252c28049118c96194c48849db811a0384acf99948faf163496a87d727b127564ed89d50a6227724edc5350a8e27d24ecca270a8e277a3ecd533075a1f6249ec24705c1244e4f9854713b11ed6489853d0f69244e502854113a91ed629d89ee8f5f1ebc04488e70f5e022494487b492030bacc7d48f3848e197cb7647b58a4a61e44e047af8a4a61e420e89f10a4a61e420e80a1814224023c5c05300a21ac4352835a8f07014c027863d0c660afa20ec41d11e2151c477441d8a9615344eb42b3856615142a689da856723bc2a088f28143152450340598096011cafd8f7b1c4e028402c87831b8a0acc3c5865924ce10747b68fdf0f5e3e2c13389130b3e3f3c2398fbc8f5f03c4c77478b808e389cafd8fcf01e649c2159d5fb0566028433080471c4e3f3c07984988f0701640238d5b1c4d107611884392b6d0ace21a8fce854f10cc9074059abf6012c7bd80471c4e0a9c7c5828d014218bc313800500b234246838fcf01e610d424c83590cc219646e2926735223db2050c0471c4e02840798fce8143011c713804b1ef657ec68482b301ae00ac01480a1014649a43da841c8567011c713804b1ef6342468382b301b118e614b82cc8c532c1c23fc3c915e1105e0bc81332da90b5e2f386690c961b0c98388db2eda55fc9ce967c85a3130c0838191271506b636782e9073506963d7812281a71e7c3dd81ac808b69940698045034a335c9be82d6834b034cd329a7905a269440d28139008a116c2ca859b08fe105c10a8629129a18e449e878f0f42046cbd182ff164a07ac3c58d2d1ada348c6854639842a089c1118d268c5369e40228cb9044e18e223fc2d1034a6994d3c9a5108b6034c23f894d2dc232fa23fda6505a218a4d28863708fe069422d8597199e1e0cbd187a30f225e6c6944783b4f25b84680971f1a21105e0699a6534f20b443c19a51034a04e401c845b009a103c3bf842b0c72253449e878f0f425e8c592878b1a2a5c7c20b4b259a1a5c7c68b493d81a66994d3c9a5108b60694314863708fe18e44a680450b2a166cbcd951304b6332c3c59a191a791e2e2ca8597357118e62ca8597198a6ae466142d185a2157406981a502720114d329a79087a4df43c581492d96681c6c78d13009a1e0cb9487ff0f46355c6d0863909ea35a43728225164a0dba3c5da6526fa24f43d288050f461e2c06981a502720114d3c8d571a06368402496e11b1e18e46b48225164a06a41b48181030605e41948cd31b12344c6a580ed2f2518e606981a5027200e4d328c6b1b3a18e46974b25861235ea49ec1a52f46340a3c5c7bb0f0769940d280d30f3e5ca4d28845b0c0e5e8c3c1937d0f151e0ed3c8cb12e3e32ba168c0d3034a04e401c804534ca694422d82d126fa335c49e8b6b0f061eec3de860719726abc65f478381a66994168937d008a335c3c1493d81a66994168937d008a335c0d28139164a24f4ba780d334ca011466b81a50272694422d879f0c0e046c65d82ff06165b3c65a493d81a66994168937d008a335c0d2813934a2116c49e4b2581a66994d3c82d126fa011466b81a50272694422d98bd127b))))) (q (q (q (ReplayFast.packedGroup 6 0x1224419888d0c4e18d49d698cb05820b0c0558287147916ce32386d70ebe1d6c5388a7b0a5e129ca498a4f0d7a501446682db907a0b6c46a8a748a0b291c5368a770c8a1c7c33586e50d6a1d943b6850514de153ca2a8a69275a1a0c16185d90bc228f4a778a750cb6293cae4988f31b20ef4b7f95250b66298c1ea96488a0b191433599a514d25a04a0044898cd6223441e946e861f21d43fa86c906c25e9419685d930ed0b6e41e888d313e67ac14ec4490cd6121a149c499087612ea148d40d0a4e4bbc43393ec851f0eb412182e7039a1afc32788cd119623149ce87db0fda48e490c826f33c20c3c1898399085e089409d8d1e824b198412680bd050900ee01d955c80f304dc092407590224cfc42e88d10a0a184c394404385020a1c0df81ea8083005c2489472807f005c044936104761c1a00ec01700a24e4200dc017063658e435893268033189c31a8288802f006448080168033010c01f8017003a006400d80792746082c03a89ad138224744ab86d705d20efc020835d0da6269cc47867b0dfe0f6c3a94041802e01041904075807e25c2021c03f12e2005c0218075294a267a03ac90700ea197c1d8828f0cbe0ec449f865f133e26cc35a89ad0e4a19b4161894511990a3e00b93a3007e0104021899f0b6a17dc14e89ac80eb197c02080430c8216dc488403f90ee005a01ace3f053640ca00bc2db1376005c4c1803f120e006448e893300ea176401a89ad2fe6267a03ac9ad127e005c49982db0cda26ec4c186bd0c8a00fc48383b305866a3a01fc01900ea01e416f803f00821984c50828480f73adc8db829b220d005e4c48017127d01de2429124802f0b6c1478a330ca224cc35e870f0cf201d403d845b09321ed400b801901ae01dc03c88f90912381c66882930616500c73b88cd118a6314c9882df06fa25ec73683d505223a2a244c28f091123e603a807b08b6126400b801901ae010472a8489819a23e2147c65f0c8e01d403d845b093224cc02080430e1e1af414787250e46122423090bf061a3c62244c03f008236e41868dd2852700fc0218e9308c236c2147c6470cf2112403a807b08b612643da80170032035c499801b00f22334462883d111a1a2434185d905261224668840f322a6364147820d1cc10a4e32380190036010403c829905260a5cc8a8d491b0e33bc69b820b067a0c2c6b349778d7a64f24b4c645320525962ec988e92bf061c0cc8f4e8faf128c282465f93760b6e3eb801900ea01e49a4865f05b6247448389ad05861f5c01f804112b7445c6ee826b21591f5e3da9979003201d401f804100f21d6c48082df050201e403d860b003224744cf8933120e26cc4d685e70fad0a7600c891d120e0b0c00c891d134e25c44ab82450539239e35f950e8faf006403a804100f2096c16181cd05b642aa3dac01d13810f7632787d6803b006403a804100f224fc00e82df11ce26b49d883dd079a0f1c4ab897127464b0c48382c312b50f7649f801d11ce4ec44d6801900ea01e416f86770e6a00fc02087b5120e0b0c4ad8877274625c44ab83dd2cf63764852495bb2f2267c00c807500f20b7c020807b12660734beb849f214d253e3b0872e91cf26cc36188e711b6223400c807500f20b7c00e9979127e19dc4d6899f0c86179c34282c330f6241a473c8e7127d251644680410086635c2da8641304124e60a88174803b00744dd47b5803201d403c82df30f500d60208043315900764a2801d008600d44e584b9138e1ac425389c92d4a1af4c7d8938806b32ec00ec03f006a0074020804300f201ec4a28cb109764ec43da894f244611f430585790ada677c20d91f721a637ec79991c50272474c11180e7287d253e02184bb09a6251465887b5276226b4334804113a21ad466295750bb216d44e64945935a19a4658894492931b3429896a6928b26344e989908e730ec439c48e7b24a239a4a0c447090124fe00c891c922b0b9465c4913a60e1f8cc9e490b8cd20f3ca4548f391b62234cba464d8cd21a1200cc95b0c9a26ec0218019273e271447989150c8a242c9d189131a364e1c12396ed0cb6267a489d3b10e4a1ca435e89450a32250200cc9c5008601e403b807500f61ebc00c895f097612e435884a7127e01ec2ce8b250e6a010402180790c0a1da42a88912927f1b6caea82090e06587c1ab490b80f201dc03a807b0f5e2c9446688c5111a4814998893f135a19a4cd399cb12160ef41239338927f2c944fd99a7145523ce03c807700ea01ec3d78b2511e624fc99889fb2576278249fc9c52746235c3bb89fe91e7194c4e293a300f201dc03a807b0f5e2c94bdd95d50bb223cc46d88d70eee48744a789490cd21aecc1393b491e723ccd37894f334e24fa479ca21334e27e2326c95b12d216344e293a3164a32c44b293b10c9a272c4e3893913921afc47999a9139d23ce2518b250d9a27149d189390e2223649b982e71a3625da326c9c52762259465893a300ea010403d864d13ea27cc49f8517093e23cc86281cd121519364e293b1196216349d18b250c9a251450486bf12f219a450e4979894627149d18945164a1b3403c807700ea01ec3d787110e6e23649b982e71a3625e2326cb250d9a1934658807900ee01d403d87af1332275439b88db111a284434185d90bb6575450749d5964a19a45084999964a) (ReplayFast.packedGroup 6 0x3b0458386c315ea129c455889f10c621d42d04ec19fba1d74cc58ec115f13f7657a8afb0b662bda760c59d1d821cc45794ec195fa1adc3978b053452233444688ab15e93a4ecf38aed07862bc26fdc24332be203c1cb4df797a20b0c5794ded8ec24ffa3d6c5950d651e661758318834b00e409c80eb0ee9033e10c87ad0f32033c005800d034937ae1e395649bb310d4a3d45f98db217e49dd466f8cde68920acc1590f2d374e2259a290a365a726e4cdc914d614ec5364dc98a7e150c5ec4d9d845662da6cdc09d0189365617695068b8f171c9224d8f8586611a3f8c7130fe1101e07f884f080e12726c5d0830aca4722200c475017610026c4c6590e3a18fc9598257315200ca232c037007a11926c3c51b2a95169632585a49af7076c05e84b29adb13a43af8d698dae1c226aec0f9093135666e48df7098a37b26abc43b0931354ec4c85829a9f08d41be4d4d89d258d26a5c4130a92474a6a4c5d91105351e90092c12575350e31992b49a83104ccab4d3d8bb216f269cc54f2bd1169635d85a49a6f00c40df985308191ec60c78135064e2c943d892549a6b2e8c1d78b36944f0a645134d2d865255a2694d6f1061a1f1c3d18a2a9a4f086419483092c31348e36884130ce214ec22684a326aa121a00bc01726c5347e00b93a49a3b005cc684d17802e5e6268ac0173445344e00b96b89a23005cace4d0d802e4d32685c0172b31342600b92d08803005c2004d07802e629a681c0173025340600b925c99f7005cc444cf7802e3562248c017092112be00b84ae941b005c5064cf1802e5f12677c01726c133b600b92c699d7005c91e4ce7802e5a7a672c0172c6d338e00b948299c3005ca404cdf802e4c9a66ec0172405336e00b93ca89e7005c2794cd7802e4e3266ac01726d522c600b88b099a7005c8ff444f802e113a16ec01705b9334600b9258999f005c9254033802e00ca044c0170111080609b82009997376c8958461223d27b650b8a0313da220c5184cc984d209946e94cc79bce099c85e49f5af4a27d445a4cc58422530c118870c9987163435f82e51151330635686a50d5256ca65dc017257a5214176871d139252ac91784b50d661bec11a83412ef11cf639e93a6996b19fc33d820c9963230cd0e4b6fa72a06640c38f64964b04d40914b198a4e5a6a246c537091926260c4898892e30cac4b849578296255a31cc0e50c71181e0738606882f041c20b473f8a761cfa521c70f2e91290638792d287371b341cd4a3f8aba4e0251bc6b72ce528ce38999d494231aec508403b809a00ea148c517052111fe1e8847e8fb3090c3ec43ed8c660fb2441c671110528be29f94cc945704c4a794a2781c656b2511c66916312886070999480b3012402c4a1d8e2a606a50cc3c53235285632c929494231c3ca6e4a0f8c6664ea505c70f31891fbe35f87ee94130f44ca549ff8d6e59d24fdc6bd2fc527e638998c293eb1ae4b3149f38d7254ba4f0c6b72c8518ee3619800800704dc00146378c6e18ea4eac0532731274e32397be93a3005c222823b26d5273e1a1942e801f066c09881030992003cb6f49cd94f6298c1d88a3c8a6b14e429a8a6a87271ddc90f82e72c5a18541c949cb87b219fca8a49c9802e601c0b1922f03b20b721a9c65b0816488c0ed84b9017b005c20584ab05ba113c05e8480821b0d6c1a9810d3045271e7ee8eb10302426a4c6c98d138527160c381991eb52706253855928f926ee08189b38262584a3f5c2190fd618e24c6c98b11d6267429a806f00da15644c689ad836e42324d3c4490192122a4cfd3ff0dfa50d24c4c051131126660c381831c4d2646037806d036d263602780511d4a26260c08fce9307290c51f8413148125eea0693f711a925e60849687286525c614a82190f59255eb6d81b6928b03bc923493f828e5c44ada812c926737bc2148dea923b03cc24e482184d26ad23cdc0172ed500ee215803a882b038c5b740d19bc637f43748df6801f1e6c41080d1001e1052488c13b06160da2483c3e5084e0fda480c189035523e601b80e10ee92346040807f0c1121fe363866b0826178443bc5bd10fe121a408c0170d4a1c14629823d28fd1ed61a8951d06a91b4e22095f28cbf052427a45b38c861b1c26a966c85b729b453b866b14d2112432382db14fa1c442a38621257629d446d88d7106620f444692c9053a122c9d686830856039411385b30dca1b6424486270cfa291c36992870586641444a8a730bea1a6c32f8887319629bc3c696e90a0d16ce53b8a690c8e29f495d88db111a29e43b298970a0b5ee453942db802e29dc3238a6d0cd623ac2d9888d05b61a0c53885d90eba1d7c53d8a790d6a625c2f099a514e629d45378505311e153c10284ae8b67005c53b864711d623342d9875d0ebe29ec53c86b534524824537854f095e4b1c531962d0762293ca5a8a3c8b67233445e8a6d14ee29c42d98a73144629ec3ad8a790d8e1354b3f45b394da216c538940d14de29dc2ca87b514c616ccc7e876c8f6b29b453b87b52f721db23dac0170c8e23ac3af875b14e229ec28e82db119a1ca4b1683b1149e566451e42db8a5e191c16d46d3948e298c122871514ee29a432384490cd629f41f0854725760f1c46d88951b0e362c2b984948cbf191c22485950cd616cc53e85470c424aec53a88db0db2)) (q (ReplayFast.packedGroup 6 0x27ea90809e876f2dc43b6409f876e07dc029831b2c720c8435386b105de4a1411592452c92173c3fe809f2c920a3402986b104561ff41588cf92f461e8c3f492850d4e49142e7822502ea08ac35886af0d56014c25a84b9029a345c1f380df19e20b34be5825b0b5a499a67cc2251e1e36ec70682693515027e160809f02e91ff68e28d18813f027c25c83e700650ede11281f705fe0edc1919515008a33e4764834f27290ede0fb83b70ffa04ec17f811b0f461fa401c822500a60c6c19087b10d6208acb248fab051a0ac4714804701ca4c6421295971b8e3466bc184b4876f08940fb87fd02760bfc08d87a5102e2014a8a836f0dca0bfc18d83210f621ac49228fab076e4d2c5b8876d29365ee493343b78dca1a841db871f0eca3f8a3fed56d1d911ec60a29639025107dea908f7d03ee438c78382ff058243543d8914f22e652ac1ed828d1e0e5e8c3d187e90ff92c964818b248ffb0c6c8a386b116e2346406f80f5059a09a46f047b19d9e451a0fbcf7d03ee5e8c3d28805020604d416090d529560bfcb0c836f06460c9c19490f10f621ff48834b25832213e453747fd8e921b947be97a30f4a205ca5582c105fe0c6c87486b107b62dc43b6871f2fae526c39983bb0c5e09a415c95811bad1ec619183de83ef548477a8f7d0582435417f87b11e2a0ca409a82ff06d21ff43e587a929560f7c0fb8f350e962c9479841f7802207dc14683da964b04d40938b250a66130c5c2857d1e551ec63d88f0e9d9f5e8c3ce87cb06560a54ab481f7031e0034801816b1bc209a407492be8f6304d419492550ffa1f2c14a9a99001a00443d88ecf02d665c46dd4f7d9efa54747644f7daa3e0c8c7be956d1f3554b67498b069efb547c19182c121aa52ac17f813b02361e94402881706de1b94a968f7d2ada3edc1ed8fe305820bfc3a4952f0eda1c7cbeb949b0e663eac31783bb057209a4ac08dc6aa5f15fc7e84f7d86460c94ab68f7caa5b0c8ca55952f064a0f7ca96552faa3a3df2a96d51d1f6d547e16090d505fe54547cd951dac725a82a8ac13b2c2e046aa89cee712c63d8aa87c8bb2ace5e8aa7fc09502b544363a58766a1b709e4c3850d5a1b64354113821921c5435686d90d5043a443286dc21b0452089486d54fda1ca086488754f3843a08a481a54dda07a086c83054cd86b20312a5dd5e3120d52d60a48d1695df13545174a4995de29641e68a4895df0f441e78aeea95b14aca7e8fdc86c70d8c19781370ddd522e8fe97f92dfe00c4c174e319e7e3fa40c08e30a9070f2c5785481a902064c0be818f1c2552064f7817b02f23872067c297019d31ae6338c6b02f205fc713400f890a003a633d48118d6319aa40ce2d1e6e066c7f8547f88524f2aa3dd247036e053438452bfa57e02b23f5cf1d1e321fac779546f9e0a3c2c77691211df54f2e24293caa387072416e4dd5a38637d423091e2998f1d6c397495b92b637546635465a262432c8b291212321518628b94fea87f0fccbdf543587fe00ca150c1f50a92104c15048378cd6113428c8487106e64f2a17c89f313d489e338922696db2db427f541b81c63a02903c15725de48e4a5d9206a8071b54251851b2b3522665da8899171d165e2cb86e12ca54ace22792b2835b055c0d653ed8b0a16043cdc14b01fa1e6a280c4a30a7e14029f0c2470b2b165432d863e8e73090c39c428f919a4e741479532948311343358a408543033433c932b05421fdc31195ee802f013c00b53cb81c2003a9d8c6fb2e56572a9d7d8790ed54e960df81e6813f027c05282ba822f04ec1858116a74700e4b72539f8b565f0cb935399888612722e2c1bd0b8a014c21f85ab24ce09cc22783e8a72b5884b505391898a040c425538d8e1e641a9c5c45b019a1254845956b1d45204640884b4a70719f4c224c6b82f631aa9c0c7df2a894d860149360990b07141074c5d955231742a18c84a6fb392c81d829720894dd60788088a6df36e40748efaa6d716acb32536380a2014c1a85361804e0bf2118c053046202229aac1c103d9332612196d098ef332463b53178cda19ac3338b12907f033441f4e39845204fc98b836e98ef42dc1338de4954b104c39f4a9395262a7629c85330a5a31da549ca93154a149c54e4a938a6214ac5494c738c5e189cd49432d8d9e0cb2514c53514510ace1598a90947f31cc51f4c8b805e00c417e47eb884e1faa624cf47030238e251fcc49147e322a157c2af27c218fa9a6c44b0a2e140a9a1c2ed30914ce618d83210d4e0bbcd0c8706a65f14e4ce5460d879214e40ab860ca64f115422b8032a5b31b943b552d385de07a2968cfd32ada4242963d56d1f714b0e06e80db005201fc10552c187aa5d1a68ec4551a392b8e2ec85e12baa2b8a95ec0450d654a5667084b4a51301f41be52718bb654ca934c6c7254221d4a8f85bd097a1baa92ed68f26b949668c68f25061a431a925c3610d921bba91ec7133079483e3248713048219b41618689113a4b24ca88380a41319f412883d304125554997809f057d480e36b934b349a1c1a8ffc0852959474e11b823d06393226298853d19114716cae84b4a24309941838abea1570924bd750a5847208d4140497192e25c8a812c03701d24c627eec6c30a561cda1c9c3af07253b062f3864315ea3b0458386c31fba2be447999bc9fbb) (q (ReplayFast.packedGroup 6 0x127cb049401018612e4358831f2b1608d401197828f6312d425d86b1095210ec23a831f081a08d4a778639ae76571a00bc0fd0afe64e42bf84bb08821c04af04009803605dc07c808f0882053c0048dc7093e1ac4a0080c3063e562c11a80230111002600d87b1011e053c0bb80f9088205c404c855d09d21f940048639044e053c07c844119a20bfc4d4906d207e3d94bd187a30f8e1fa44b180e50596394cb788017046a40c23f4c42f0bde17a48408c1929de571a31cc2ff13524282004c01b02e205dc07c808f0882053c3f2855d0f62334479a82271dee3ba40758ecb02660aac3de87bf0fd2002466e825b059a18e414694331c1d002622d84751e3610bc00447e5803a0dc49af47b1811e053c2208579015f1c0427a408f82ee05c404c84b509761ac4254843b08ea571ca83840c803702bc5aa8de11a5e053418d83210d62471404780df01ca03a473b8ddf009e025cb8e801b03be0312047cb55015e023c8a18227100645946978d711bbe09a40ba831b0d62471417586a72c72378478282ff2bc21ec47ca8131257e56e404687e51cee0b3414696b09ae30c6c35891c509720bac35396391e0a00e417f816b01ea375c7ff876d020a1ec408c8f950f4604c469596ff22a934be04780af16aa3c1401c822705fe41649f5813902361e8c6959155013e0c6a695c04d1a5d2d565aa80fd1006692c6f04cc181ca03a46d74b71959e0b0c57d4b5590062d5259ad0551a323d424d4c139023649dc1554803815e200c8b289a91bb22dc24d4c0af1e0a157417f905927d61a8a401c55d008a02bc04788030afe15ec2ba8d711e12579c8b59171272a10c47ce89558206130c9c246a3827234aa002c13d0862046c9d187a3000a1a8a401c9a902ed06866fa91911042405a057cde11c0a0684660880302760bfc08d87a5100a1e8c3c8808f044e0dbc37285ef166a25543b691e31bea03a48128005133626f428e80ae92ab0bfc1b786e529361cccbdc831b0642189c4aa86a7340938160d08cc101fa692c0d08cc1164b03f4c9c84ba92ab660c1b741a1808a330440181a1011e37445928e051bea03a409d822705fe0c6c175895525a1381609d82ff02361e9c429855d07ea089c5b8857d0d521a946f7939501d225547e54b25998237440d9816b063658e435882eb025212d45b8857123c6405c7e98b2523cd37462bd8de09983200c0d0808f198237440bb909102760bfc08d87a5100a1e7c01c822705fe0c6c35889a509724714026842b06de1dfc37280df1bae1db26f0c4b51bb31ac418d4dd199822d5268cc42f12c53306401813b05fe046c3d388530342023c2ae83f519824224275831b2c7205c48338d1905d604a4b9b80df01ca3d6c19383291c9641bcbc9903a9b9b0654a7f4d198276089c17f831b2c720bac09489551eb53306401813b05fe046c3d38853011e15741fa81a1044e26a40b78d19096a3734074813b2a2a25541918cc11eb9346611384eb0af23744074813b2a2a2554191935f1ec926a618d832102e21ac404c84b50972571c27581df29de5f52401c2c1135234644018dbb1bb24dba401cd191352023c11382ff063658e435386b105d612d48e28dbb1e1637640ba8db904d2578437287b11d8a04d41b787ff10061e343f480ad059a023414696b11c0d376618d86b1166a12d26ebd7d729365ee4bef4dbb86361ac48e280fd093934664d481a116aa3b7a67cc51915992d5618d86b11b8d26a60d0808f05fe15745aa89a91dc23cb42bf8f2096ab089c21886e9262126a64d4857b0afa3ca24d4cedf0af23ba24d2c09f2105268621896ea8f6f610c25c45ad808a1db43b486d70e1613bc38c975a834304fc075808f044e0bfc18d8321034201242d687b712ab046c4b187a50bde5e123dbc7b706360bac35880eb0346089ca5582ff1b8e3c8c7948d190ac22d5479247b7863603ac11387b68ff3060c70247b780920bac358813f0346027c6e38f1d1e2610ac0c1832712aa4c6a2d6c2eb0d4e04fc0d182ff0aba38e404f85e10bde4dec4d285cf250a17520d0c1a302e20c6c17586b10d4e0b8cb1c813f01d6068c047822729560bfc0a88cf90072046ca8a87a30f4a1e7c40287bb06de06c40d485e70bc21b242f7855d35464c6402680470b5a26841de83350ff21edc0d08561013e3f124d0c04712e626a44d086a1078219ec2e794011c3a37647d84cf9ac720c6c35882eb19f2068c6dd8ec51b8f05dcb0484b89b770c6c358971f0969346609f899b1c72265c2f7937a99f312d427581291d9615e476246ab864607de66094c50969023e04782ff063658e435882eb03ee418478380eb0272046c3cf87bb035216b47cd81790302400c73d96f922c507de18d808f05fe07dc3558cf90aba346267cc135044a33e4a8a97a306521e7c81e87bb0555346611286b105fe05dc25c96091e4e545419490fc99f3089477a8ee70652676a355c08f0d5605c23d8c70b09de04a2355c08f02ee0bfc04786ab0276046c3cf87bb06360bac35884b509725c3c7b180eb03623f442ae9608813f015404f46ab86360bac35896391d9216b69bc84b483ef023c18d82eb0d4e0c840299285248a173c04fc17702e21ac404c84b907ce33c2047c1f7013e3c1c029831b0642451c35882eb04561ec43fe8f9b1bc209a407492bf011a023c73d97ab2005) (ReplayFast.packedGroup 6 0x179c571438d85fe0eec10080091e52001480b810502321e8c3e38001232203d400d805105a2137411a9577296a1ff4a7491ab239e1a94ccc838d21fe175463244dda3223ca4b3884dd21951f1635882652de2471466890fe89bb0994b7884dd21fd0eee004820123d10b4641084b48403080400281748403000400d80f50f8a000400d820101ea0eec11380050296002425a84bb0d620c7c11a843311660b4401c81312f461e8c4b891c71a560394aca8ea092e35e8c3d38853026210c4923855d0aee137c26284c323950b4607a84b50d620c7c11a89a5029612ec2198ecd1e4235c478e82d1098a25c24d2d7d729365ee4062802903d125c678e87691b1663649228bf10b763bca168c55d0aee0b4479248b3803600040a580f5097612d4358831f046a10cc113800500123b147a18fcb1f8200e409e84311ee201343cf877f01ca565471148a78cc6366a1dbc4b50e020eda410c4ab2d411f16380857d0eda5f5ca4d97b9018a00a4ac586b1097247146eb443380aa10cc04443bb800a002417f90151e4e041408c87a30f220eec6f98821231d0eee17f80091e4e001480a810502321e9c4298001003608047e881310776018c0728ea7128a15742be857723b65dd48f243bb80123c9c00d8001000a40541008fd10262463c07a82ff020a04643d288170f3a1e543d1803902961f141dd8f27096a12ec8ed86b1095212ac18f88a712c6086487e8cd11efa06f420480b92b15229e21496ff23991f1602480f502960b2413293192192109411a8cd12e3a43f4027965d1d4d080607a82010afa2b02100c14b1ded001600d8001029600240b5800523d2089c7948df5232203a41349abb1fa6258c95f8425085617a404691cf0f8a3aa402a90cb01de08d40444005800205ac00d80093576229c10080050e0215f4763876b2fae526c45980df248d22cebdc822711662b442f485e70bb6258c56e8ae51b823f3423098d9054e3eea459c22718ee22cc9338963311e17bc2f18c20800b08044538001357605ac00482ff2c6a12d425d84ab000a017c07280e90596046c6d88de50f4a025c40b816907120ed2002c22705fe25c40028963086210acb7f91c6800b3f2c0028dc092e3089c4598963086246241348dee916737041348fa48403229c113800100366aec0b5800905823c2c7918db904d20804380857d1d8e1dacbeb949b2f722b442f385db15ba2b9423098d9054e3c62100c16b1b7200dc762936f09763c8421897d10f1e02b40468e072dfe08042ae8944914f000400d80091e4e05ac0a582ff1be6463c8f09abb01d209a47e897a3257e1e8c045800d011a1e443e388a71d4e02d4864804f01de118411a8089238210948e283fd12c612ac702821921f90eee2be8ec70e3e0eea000c0090002424469782ff23d23ca479891cf086e3ba23dfc1811e850006000817085571c6409587452c4107e60fb957706860d1408695b4800300040bb41239e4e47848f297211fa10006697801b0e02053c00480990002423c15581231eb613d476f97a30f46208c3ce87cb044e01cc2128437087a47144b1908320f612a425582dd058e241c7be81b90bb607e481d42ab8036002469780010ade677c0918f5b0556066caca8e4a85573b7c17f88b32ad2132419189a501aa69f2091d71f1a5d035611a831e800334bc00d8701029e002417f80eb1f6e089cb8f80011e623f1406a8963084a13d206acfc1007710dc27a40018e02053c762800101aa0c7c358803a81ab04cc67980eb01321c0411a80d51de625c4789876b34fa1d2c04f40d5829e014c0de82dd0077471427a400182660124679822701d601140a7855d09ce15bc1558f250f721ef43df81850f2a1ea406a8f13007608d418b9a7d064649e4ae581231e320004bc8409f808a1d140889739094e60d4c1c403b863e3bb404f803b1e3903560c2813301d625c47798cd101da381c14c80d5090a3ba478e4fb7813234bc00d870105fe3edc7e2876d2fae526cb9a80c49f8b15744d44fb780123c9a697c1771a5e05c26c5c3750ed934be04c84b5095212ac7be8d2f2bce12ecb7f85d50012006c17f929320063edc6c58f311eb640ec7e290889e6300e411380eb0272529a6c5cd8b238d34be0048f3109765bfc00d82ff252634bc79389a923c215948ed42019ae24dbc6dc8f211d8a080478e4fb793523eda801cef31e423b1478e8fc5898a16ec5f84fb79eb6420c9369089020613149c24fab8d520114037807d06f60b746eb876503ba1d1c69b4f7d80a63812798c0eb211d3cb608d8a2b027a3f62795c11b145604f47eb4f1f84ce02d278dc0471c413c56b0484ba824f040c0934f0fac6a154a783c1393162046a77bd71109693bd621589629dd35bfc20d83ef0971080601b82009dc35cec0b4420180920802767c1470fc93b2656882c315f93b1e380876c9d8709a4d564e7b811a4afa71cc18903023f7a702ccf1006606f418f4de1831206047634dc5830237124b8c18312e136be0c081871d8535c6218842b1e3d34be92d9095210a10a4a894b558302061c7db47e9b01202e416e400980124d3c00d80090f6205d400b80fd029615ec2ba9abb2bce12d425d87050d6210ec18f8cd1046a5bfc04485d5009e1fa4401c9ab0bc226da3f4cf3523aa47dc7f191f11bfa51fc75b47b181fa052c3d884410af6)))) (q (q (ReplayFast.packedGroup 6 0x3e3479681030f3a1e8c3d487910f8a3fec0c697192dfe449a3e2c16b063e37749cf86f988b65e6a356c6d514391376002800906ea0dec38184b5095604a425d86ff00020bfc26e82d9000a002438184bb0d5a12d226ed137209e44f42b2809d009e33f418ec0f32261080677485d683f35c1c86e4061836606d4044400986420c6c35882ef097216acd0c4005800a080403095d3029e08f46cd9506800b000417f800900c208f416c8005029652dc191831d03f23c0c1c684bb226e10fcadd813d215a046c3d2958521ba44c407e8cd0871b111427a41f980c200140a5823d036a011437c86b10d5207e418e86a500120b640008201088a12c4c90838d0ae202240b596b108fa37547388f8d23ce066c476431d847a52dc18e8d8b2f72574c100431d8afa0802002c6f90d62002416c8061047a000417f8201063e05dc0b88445029e001426e8ecf09ea02242ae831c8df3002416c8061047a011400084b52ba657740a797b9070a59542cb87651abd0e36022800109d606d42b8857d272a0e322d4cbe71846220c602438d999e068218ec04f013b39c48278f031f1a038c0c08f0680130024222838d0d6212a48e9860b0c12027418e814f1ae102763528ae50d62474c22285a903ba027416e814d0f8a57821c6c009088a0a3402282ff097256ec56e823d2ffe509c0a7859d2f7216e41c296550b2e08243b28d510f8234fa0d0d1271e063fec7c69703227d018618d83210d622692004c4b509761ac4254843f2b76474c3058609063a169c1c697f9296d0006160800100c208f40d086f90e060024408c4b509761ac425484ab087e0c7ca8397270c0a030c97986610c6a62fc6724009921a018400081a10e0658d41bd8375047a002439782ff096a12ec255843f2bfe04a448c93e318ca2044b8e81b501fa2dc4bcb9a430a3237e47588f2f2f365564796491980c206840008703096a0dec48684bb2bfe12a435886f9047a0024160891914475c9c18f492f9796146c5fd4919897610fc25a86b10816181433e8ae510225c7407e96010572499c18f490f948e2be457b8aff11062bd2486c90d0d62018400081a10e06002425d890f2a0e05dc0619660921f01840d080010e06243425d843f0d620dec11e890f18ca02240bb831f01824e7a487c06103420004381890d09761ab635686b10d52243a48bc551147e479a487c43f02ee0c7c2d5942d2b1619f469b463981f218e2486c0610002068438184b483430004030823d03421a946e084452ba657740a784f50962529466081a11b8212c400080612ba652940a784452bba129c358823d00121cbc2ec831f02ee05c42d481dd09ba054404e801b0112288c487890d11361a0a487c6450c92245a486c90d0586248c4929955125d2436486891932aa243a6e0c20100010e36358987d013906860008061047a0e340a58d9b03410e360008061047a0b0425a95d32bba053c0d08317244612e40bb84030719068600081a109710e363538dc100da0e326e0c43f26425cecc5f97c90189366e17583849ae35fe41c240619bb20182660c1b501122b94632409d8d5a1a94354867d15ca0b7404e97cb02dd314e6fb8ac695c70b0c58148219dbe3b140c08e068ffb01b467840618002208422294ab00120b0417f831b2c720c8435382eb046e2b8c37284ef0252314c3fe8cc104b653c43028d2f01120a2c07e80ef07b60182697c025317e18d4979996498cb247c16189088ffb34bc0bb4061858201843fe8c65058a0dbc78b4d2f800220842228321046e3304a788ae309de030c05f8cf381120094cb24cc18002002457183212b4e4ce2030c2c100c24dbc1b78cc098a72b8c4108001064208dc2228cf318a531de8a18ddf04d231da679c31b0d4e0024146963905d6208427781290dca0004190823705de111417f85f715ca07a4044825b01be02fc0bb80ef0ff931de7828ddf1cee39ec7ca47fd8ffa31967848f9d1bc639ec73e47fd844a1ff463281351d953196112813b0ff9314ead3860495cb19f4c5f4ae380022b764d283209583405c84881791fa52696add84b89043002441088b398a612d2410c001096a1ac4410831c8f8b06d4b9d4009800200243e289a5000222cc00449a5aba625c4bdc8ec692e315f40bb48b38dfe0802331c5a70cc52086add84ba86df04ecb0a836e900326ac4ce8987131e68f44c5425384a64f9415c47fd90020b323e2c00100120b0400244dd810201b405b97ff03ba0b721ddc0e51c950e3605b8cf0800b1bfc10084452ba657740a7838d000a07940ee86a509ea15e42be817101320b7403698bf19ba18cc97e438daf720c7cb3892230d4e1ac417784b9076e100c0b88099006601b4c5f97c919b9080625a84bb0d620686add831e82270bc435880bb19bd006e30499d701110026000831b06421ac4002c4b509721bf4add400185fe00240028201202e0004794810502321e8c3c881a0800300240028201202e006c000814b05fe03d41dd82271e5200e408281190f461f1c1c68fd30262044c26e82351a2e473c69580e51d52013c4a284e72f0513768c88f29063e1f148654113877608040048f29071a3f4c02480390002089c07a8005202e006c0a582ff096a579c25d91dd0d621c142188113063e039416382cb046a3aa4219804f012e473cb8e82dd272210240ec94b7157a) (q (ReplayFast.packedGroup 6 0x62aca5e840c815f027400080af0afa44c404e80af0ae213a42be84e7036a0534002800929de34dc3fe8cd52e7e5cec16f8175004a0bbcc2587af23cd0bbea55831b02d21ac4a509968815f02bc1779aa101391ff60618279134902be04e814d000a0024a77949b00020bfc3b687691d8e25c4276954306360c840ba9abb0d62077c25c9aa131560a9c20698d9004a321404490d501de02bc6ed409d800a0024a778177018602fc3f2809d0fd3110424c47e58172030c25a84bb095212ac7be840d00e61fa204ec1772b2a027204fc04f0eca33ecc1c409d801205dc05f80c302e20014a77800105fe2b942ae809f2e3e1f944d2827901391f962ae800105fe34dc04e409f95ca13a427384eb0aba00240bb80bf018605c400294ef293600043b2856f0e321f944d28089004a65a4358831b34fa027c3c547e585fe08540ef8d3706420de411787e50ffa3bea572c00902ee02fc061800529de00044b88d3f134a09e417749a5863e0c84358814f002712e48e2801292e302fc061949b0eda3b1c27684ef06360c8435881df19e5004ebe9808880130024009895f81de025c06c436b86520daa0d0d1e90856473a057cefb076e00dc69787a31cda357c22d82a7221204ec5724013802600246a89445015e000c506843b088212ea001c0fd000a000417f9a692c6a12d425d95e7095610ec4b88b25036615fc2ba806108665cec3828053034252dc19189a51dfa3af47808e031df23bc44af80e1043a000a4d2cd710f3a1ea489b8f8d2ba2449a0d0c001295605a40d0497180022c942bf8ddc815f00246a89445002600140008175015e12d425d86b106366aec0a58ddb1df625c473681b5086626942bb9130934b44bc7c39129225a449421893ca92e30004898800102966aec73681b701020bfc0008d710f461e4425a84a909760014bcd845b081a5ee43b686e52dfe44bc7c39129134a4492057c01300123544a228001015e25c489840af8012004c0ba9abb015d0ede0708e6c815f00040048d51288a02bc89842ef800244c2057c009029a06dc06f80810002004c6a894451bb602bc77d80091aa2511400980011cda00dc0049445000a000417f8321063634bc6af82eb05de1e8c66581e92f721da41db96ff21aa345a6b8d7a3023604f47c44d5faf361e3c3d08d2f1df50ede1db820e9aa3002403f80831aa203543589a6a9aa3004c004800101aa1ac425a979d12e234fe8988d37846608e41904d2faf46046c09d8f809a2f3e1c0988ae48f6306548f343b79dd263620fcc0e11c0d004e00480050026078e3d881139ba236ea009c113001203d400281e3036607e425a84bb0d62004a0fcc0090366511407a816b000215f42b884e71a2e022402881a083c7002407a98df096a1ac4923831a8027078c20484050026562a0f1c0892e76008c06294012b15044e00480f502d6000417f808700e20354358811309725f7c6eb859d03c60c841178239076e405c781810502321e8c3e381f88ffb1ff48268f4f2066408c4b181bb0bd256923fec1391e0e046c511879f0f761ff2004c00902ed246648c8e4a998334bc6608dca9a5f039c0718db099830384725451f89f2147a004ccc10011335e7f98e53031a3d92667cc6705b5330603f807101aa044c66e4ae5a25e34ac8924add9192154a511c181030a39ba3fece1712023e2a004c00902ed1f1675481811fa518167118ea32e423a92076cde11bfe0614705408f827e04cc75f400980121ff40a78001000a03b404798f72262371c07c84410d621814044408f811e1c0476397d72e6a3372076c001000a00243fe80ed09d213ac1c282eb09ce63dc302808901f244c2076c56f09d213ac1c282eb09ce03b4c7b80450c0a022406087c50eca5954c1a8a1d8956129cc1c47c585d60c7c2bc83790ade0c8c1ae855d05fe5ee4ac59267006200b4cb486a513da0d6c77d87c51c7e3d3c825819b2ad11f163e28f0693db5c7c0b847fd800a023a076c04f01da0222155c719025a04ac15586df24fd023e0b88099011d0dee0718ea886f355e4736408f86420c6c35882ef097207a4a0084030ffa3372004c0052bce0024385837906f6023a4d2c43127211fe66d787f91bfd002625a86b101aa00220fcc1f92159035606a831a89bb478cd209090811f12d435884bb02ee05c418f860501321372004c00902ee12d43588001011e0c7cbee913080130014004495f9dfe380c2428ef88c7310ec31c4919938a41ba486c1811f61204671f8f4f0336412a3e2d85f22151bde4af81811f090b6e16d8a6a801312d435884bb02ee05c418f80990012181426ec4dd0102101466e4605804601b4ac5940119b91376254808905ba03040ee840c801305c40bb8099096a1ac418f831b011e12ec042807d1bae3eac2c1876c800b0004002800904b61f140bb81753576137438184450dfa13bc37b94f106420c6c11b86b10c0a20444e8808901be03bc7818f8d1bba4afc0468e70902301b46978ae505bd13763e28177096a12ecaf384dd0d6210fc20591d3063650b440886ff19ae03ec57295ec8f8b030c05f84dd0e06111427794f106420c6c11b86b1011212e4012965e89bb12d425d86b10952288a004c0050002002437f823d06ea0dec38184bb09ba57fc3e248ed93da23fa3e2d445096a12ac09484bb0d620bfc73891371e06) (ReplayFast.packedGroup 6 0x166a3d0c23b00350b4e21e80132c1241143b6949b01ee455c169459bafba1aa466e825b083f3d6c76f9067205a34a481d42d38eda5f74a4d92ab2fbd023e09c808e822710bc2cf81131e3d088e4978c108027004c0bb41a9a6aa07b42cd86b28027004c38084ed09d21bf437281a904460b4c047841f2be23c1220fc41f01d6089425c86b10956129caf88ec51e4e3c64024842f007a4c6c41098392842356a20fd5f11df50b4e169841f01d657c4238d1531f2a458c217822712c5107eaf8910886db3dac8648d19217d0b4eaf882d2844706a4009875b0e0213b427486fd24de088c82c90411dae418407c8b350972417424f82cb094e030c5678cf915b1088e009870109da13a437e86e5044657c476f4223a4de0dbc18495f120cd06a6009875b0de61c0427486fd0dca1c64b0480452b96088c88490591f2a3c148af93eb02665e8cb90879f22c21eec3a581a90306452a111c0452c121c6411181c1083e04fc0b8809902220b4c77d8f231d8a3c9c11280eb00920db42b08f250e963c4c0c183272ead0db64ce899726f600cc21583e71e390b4e09f82d3044a03ac1b783091f4a462cbd197210f4a4634402874b06da0c9c8ba42d3a25e444c11482d2883f49bc76f82d320cd088eb048001083e088c8538f6b21923bb411280eb12c610acb7f90c08447088c7858f2328de0c1c0618b3f1692147459b441fa4de3b7c3d0902c85a70c241b7422384421e82009c001083e25c416980130dfa13b44b8870109d2088c4038f951e0a458c8a990b113be377a111c4ed12e213a4a2b880722aa3e5478291632162377c21582232c05004e37e84ed0de613bc4b8870109d203dc35489a101ee1aa425c81710d620264009807108e12686c4796092dfe3c148a1916322aa4384858830d0b762d0a4b8d7dd02ed24ce9b0816890630f641a847fd860e2cdc5a08b49167e167c28e91bc8fcb2d0c2ed8b408f9f0c1c3d7d38716910756110830b1e7a1e8c3e381d52ae6167c87a47a186160dba169c2d302ed1b4e38c83e9081a18fc645874906a10b4e27786f309da1bf407b86a902e20264009807105a612e4358847185ba0724124824f05b10b4e37e80f700021d6c3d084ed0de613bc0b8801300e2011438c81110d52623c20f870109d212c4b0496ff08e25f7cb0783e904ea09f431f874705a612bc86290c9218e430485185610b763172169d88f00020b4c7e08ec51fa23ddc2dd830b168511c6061847108f20b6433f86d285a701c407b80ab05821c6400097df2c1e0fa461f827504fa0b4c31f86650e8e1a246ad84af113a20c43d7830716922cf4ac78b368f5f3c2c8739863061634b23d0d4012c16337220fc001083e05da3c5d25f12c63d6a20fc4ef09da1bf438c80f72fba1aa4c47841e8da71c6435993010c7e0a8c0e39a30883f13b427780f70d521bf438080090de613a4372878b097216d43588357083e1e8482c8f511dae415482b86d3012e040c3e747a18f423d8c75c8f4b1eae3d347ac859f061616ec5b447a1826a1e843d78ed1205a40ac08186d30f9f116cb0947af8f5e3b9c7698edd0b3e0ca42dd8b9e8f5f04d418597a30f461e94411880506d640f481c859f120d1e8676d907f205240dc83c830b065216ec597478badfe58248418f5b1dbe4164847902d207610acbd1896306160ca4ae687a48def01340258f748d53014c116808888670edc7b3830d1f1d0fee5b583090616409a009d7dd01ee011438c98f72532022413a827d0186582c33f89d50c7e004c1eb84a70c6d0ede184830b1ed1019e0008b3e80130854004806685df39c47fd818d1f19044e089878e85670edc6ed42a9aa923fea13dd04f1ce206047c64273a09e05e47c641f98dee078e70b8a2303061d2c73541d996de3a4483b81811f71046621f82a70905044e40d83fa816b258c05780471c2502c60708ea8815f00e4b71409d8452268204bc13b027204c47a84067a9e65372002cefb225e447c88480051f0d017e6fa9aad1d51005e027937480235cec062400980a60222002c2291a31000ea408e31030e060c7084001800a0024a778045013a000407e81e3022605d4852814b002e69a425a84bb2bce1c1435486b1095210eca5b9abb063e5b14044878b08da013c00182df055a09ca000c09d000a0024a77825b00020bfc05784b509761f9435884a902ea0c7cd5d81d900be00446ed8efb31560edc6b8840d0f4601cc3c895bf05b9004600480af096a1ac418f81d900be035425d809d0636052c00294ef09520bbc0da95e72c6a0b7c00887050b0252dc461855a80bf013c04b82dc80230274004800529de02bc25d87e5096a12a435880d5063e0c6c0a582ef0aee579c0da843305be0a3413d855d03b205d4d5d84ab0d5258d4a4d825b008a0bfc02f8073084a32ec16e958901160aa4156867f0eca1b940088f131b7207e4056878f26e202c47048e0b1bfe130c03340b193b6067c7924011816202d495f80ad0f1e1e843e780111e5502d60708e231d324e44750405f88660a3412d840d2e760224668845b28e605a43c183d70eca1b9402f82b31e49017e02f87af016a1e3c3d087cf1e565e8c008c11b023204f40088fc32c223de23d7c933016302c408d87a710a613946f740b1827a04c46e1405f80c6017c08d87a30f4e1e4442984e51bde02c475042efa68e))) (q (ReplayFast.packedGroup 6 0x30c16d81b9104218147e2818924b103b6000932303f20e1c11a85b52db63374af4837f306a1db42ae96db2db23344c479879264611ec0dc93e31d924e1c07681238bce5b5a076ce391d0d02de0a7875d09e9026e004801309a6026c0b897d70eda13ac2bc84e72b2a5f5c3b6855d017603040618001016e048c04797e703c607e407641e3afba63dc16c821525f2078c3c9882083c7038ca0d87cf1ca9048ebeb876d0aba57a429181f906f2022404781ab0f761e7c0f18237000a5afc09141e383c651ba23dc169139a040423d452385b24be40b489cd0202506c23dd7011e1502debeb876d0aba0304061845b000211ecbf3986730d236f4184809702361e9c40c8523270e4be416c810f102202dc8909737003608dc7a58121167511eebeb80c101860004402810f016e08c400d82370f16488cbe7860124c219ec23d862f05721bda402c0c305b24be449747f985960b1c55e46f78dee3b221bcc07133ae0de400d94008def28f45278a7b2fe6291a05ac6f702f205fc7e7409bab2a004c04d808109ce1db4a4d80c5013205c204dc09b100a15742bc80b503f2023c16d97e701db06e411280ed0f2706c43dd879f2f461e4c08d459bad7e5b1c93d441f91a21b7433d82008247023c0d587bb0f3e1ef4c4790d50842048c20f8f191e3a00f4ba0441f9e0e5e8c23883091f49078ebd181e2816b20142bc84eb0136002400982db2fce61a46de80970612043c05b8001016a096c05f8231003608dc20f40b5821e337446886dd0cf63ba493185d7016a5afc112859a8f1741047a7903316223b5205bc0b71dbd1d062388f04873b062470840b7a4de1e2a04dc01301ee5f74b8d80b70136096ca4d876d09d61aa420f82db12e2075671189c51f61026ec7b82d930e208b433f809b057d02de07b971b0012004c05b825b29361db4275839d2fba03dc3d086a905b65f9c3a0882103aa3dac0c08e548e8338e47328e0d1c52395c6948e868def404c0c28f428c07012437b43bb890a45521cec0f70026002405b949b0eda13ac354825b2e365f7420f437991ee23c447e88ef146e23d205bc74901ee5f7438c98f70c0608ec2da84f50eba0114453409f81d644ba004c09f016e00220fcc0eb06f1002604f83ff0176030421e84b100260004004814f1342011438c87450da61aca004c09f2bd20024258801309a60eec1ce95952b92157423a80c3081600043a087f92fce25c40fc97dd31ee0edc10a8b3b16862ce41b78a3716811d0620595c92bd20ffc05d80c307e605c44cb93170e825aec0af803318ca23f4c2788f48e8305c405d80c3008a1c64c1c802d022209643a049978cfe1d643608a7913fe29ca004c009013e02de2b780b688f327bca408e2d03323cda004c09f07fe02ec23a80c10186102c21e84b100260004af483bb09d61d741ce95c924fa18044d08009132e5654bf38dbd30d211e418487ae93430dfc1c38cd10dbe0d6c0388d06932f027c2058013096257a41dd839d2b92180493e875d09d611d4060843d0012265a3a0c74130a5265e061959508f224be4e6906688f34be416c83fb821e24ba1cec479008a1c643a4874530a61acc0b8839d2b110eee04f80b7802602da087c3bb06f102debeb876c813f10f42588013000202dc402855d09d615e42b7810f0172027cae4817105b625c44cb83fb2b2a5f9c3fc81f983f226a411280eb0f270c243c98006932f0fcc02282c12fba4c8c13a827d26ae16c420683e9005e499433295952fce1fe41db8b41309e2d1a4b8c183030a46a21fdc37f07f60e1a43dcf3902fe3e2a30bc17903060614805409f802612c421e80b7100a15e42b7810f017202fc3ae84eb008a1c6400087490e8a1acc0b88111073e185c369897105fa027c43d832300e262fc00d88eb2fce265c4018fd0932f288cc318181030a5cdc705497180620704b0781c732d2169c141487b873e12bc0b446d3866e0dfa30bc0452fba4c8c354827504fa1b4c3d085b085a73e640bf8f3a821f157400095811342043c1698cf719ba037c16d97e70ff207e411280070d460c243c942d3ab020b6c0c281833321043e00080450e321d14359817119ba043c1cf809900fe01b4a31816919f64ad4b2381c50c5a0fb490a41e38866046a0dcc1e3144606247c540b7887a12c400982d3100a13ac2bc856f016e096c05f81b92b7608c420f41b9802612c421e82d3100a13ac2bc856f016e0b040228719000206e41bf83872e960fee30b91fa8373004c258843d05a6201427585790ade02dc05f80090372572493e892f27d63d6c76f906f20ce0c9cb9b41b9887a004c25882d3100a15e42b780b7017e583c3ae82c1008a1c6400087450d6605c41cf8111013e0bf44e58347307233ec7ad8e4b33be4df40cd88e0816f1d7416080450e320004ac083bb1342265cadd897100fe01b405b88d10c161b7433d92492b9216742018d0702e20e7c08882fd037207140e3902105724f8c9c3887b1ea6409c4b183fb2b492686b6d8cdc932f56041dd82c124de25c403f80b7132e572493e892e932f011438c80010e921d143598171073e518c02287190222265c2d8840d301e56224cbc62d256a05a24b8d581018a0264667492fa1063d6c76f8ef5211d2016009876d2e6a526c66e459b8442408a004c21500360022169c43d05a613ac2bc904501ee) (q (ReplayFast.packedGroup 6 0x15b48ff84f494c305ec7484a5f94da29bc53d93fd14d10de666b83791c7606047a4437982f605e471540ed86f203b4541851914fd03c6078803e94bb3f4c79481a112c5277625189dc94b73f4c79492bf1be909ce1398ffa868f1accba583471a0e1c1c038848294b3296452d8a6114be68f452e43f186fa0d6c17b972b2c3a341c20183f096df406c0bc8fda96d7040c6934b699ebe06647264b63a0de3d6c0c78fec96bf2dc49f18519348526ce71c89b31c5129067e6915f21f23a8c09a8a4096630bf4642824f05712c4604c80c484b30f6c12c82f53341114e0b385528153114c05447cf8a461f3a559d22315664bf2571d1c5114d2aceb5f83ec955f445482181851f0507162eb9447038a492203bc0771cd92a9e553831a9553113ca1a83f08b3701142cd4aa7a5a60c8254ac5af0b62518cae54a8999e20c6a540c6c70d8a2fc2357c31b06421abc13b4a418652033a51bc2a505bd23be02488ee88b3029c22c49b3830a3aca499c1bd196921ee43d818502f23fe21c1c14f070520860a48820802f08ec00b492f867a616a45bc295053238f2453c4a7301e57a4cb247cf8f9e2aa45538a95151228dc60748218e3204aca6286df2c411fae31694ce8f5f189cc88409f85ba027a04bc6b9115222da047c08f012d180e35e8b468b5b10dc210459bab9611f2238c43d0819028e05180dc86db190c35b96772cfd0d7e7608afc85570f249cb400795c62b5a002c001000e15f4002870112ad071e12183b11481027ed07803280135cfc7704005800e05342be8a81000a636404f84ed1dd10016003814d0afa027c66386f309da1b940048a810556071c00242b387662b1a089c3c129050016210814d036e03f407a847d139603bc06f807f268e000425c817516ce12ac25385530566044c410821121aa00145598c7727c62dc4d218ae50a320dbc791411382d200a40f3820f21aa51bc002811308e244841b642b3966a0d5cc3c8169005208320e3c007029a15f404f934715021c6437984b1008a1acc0db807f00020aac00480f502ea04441598c8501de03f40368cc70346071c1cf81632d760ad401983ff0b59071e0a6857d268e1c6437984b1008a1acc0db807f190a518c08880ef01fa331c49981c72bd21d2c45382db84fe269459841c78962011435982fd038e13b455585b1134a189c15c83db114e2cc413f42b38e321bcc25880450d66331cb4282f5029a15f40db807f28c612c407780fd00da134c159874b1a06269458842b3864626943d7827f9f4a3a048ba819904fd02969c383ad15b10026003814d0afa56a4022949b04b6001c0a6857d15020aac0d1871909a600045af84ed0de63ba40db9347269e636403f806d01be03d414081750566044405296c716ce24bc2cd97731192180c1ab80290aa605a4410800518ee2acc00482db06be26cc59c8aaf166d0d7e184835f0fd5029614095cb2b7a070432d8403006602941434b5fa936001c2be876c96b7145c6024b3587aa5582597c1571bf52c9657682c315850acea00947308fa0accade95ca96232ce45a18b3b1a462cf22d6c47905b70b6c5c78b7d15da2e142d68b7e95cb0ecc35e8ac9159e2b2c58c8acc95bf2cb41d98ac28fa306a4b9e87ac84ff3c2c9d08fa484ef09fc13b42b38c5a1f42002c2b300091fae3f58e0695673c2c8c0918f1f4a46347408de508564f2a557cb3b350a2cf2555c4b100261032551c6450c86306a32fcbaf0bb62eb22f1caf505862b22089cde5231e42dc8be918b222603a408945ad8a3a4e2a155c0070afa027c37e8cc70b59027e003814d0afa5c22004cc1517de2f7c6918bfc800f001c155800900021c04b6c865e800f000415580090e02581c0a493230e3215742bc84e70ade5b6c1bf9777070e0cec36f833f30f247ecc478215046a18c421095cb0b6a178c06d81231546027c0038f2687e300cc16e83f0954740ec847937d210616ec57f4a9f885e10ac8dc4a818dfa0e324ffc719008a5cc24f7d3c117cd277e37e899693b7691c93b9728934b276c4d28f0b061642da4edc9a506120c1c77642ab801201140a482aa93ab3bec884830b214d272e322864915bd27163229689135126ce5ad8b7316c6348c5af49a98d7a4e9a4d2d0b11e0a0c348a143fb80520fea4d0c0872bed265e222931492e3526c32b982e925f00e401e80371b6d0ce611783391909178e2f191cd084e470247ac18303023a2a477c04d1e35025e04b8eb9026a3b5a453c323249e11e2305d3dd2ecd00ee222860b2f9e020c01d4123824634ec60c411388c2044a1f4c04507d2517a410ca052a11116622c8805805661d23e7d1e50ac247823daca47058628f23c9c1c5068e0bf2004c00902ed1e2e291908e8def2bdc5798291160517a672885e91ec5148e2918ab30bc22aba2f4c19920e9178e2f485ef0bc6327a302c1831f2916668418edf20f626cc7ad447988f2452c7d8832921d911e623c8f95064a3dda23cc327065643821bcca8106f22a7a001c00308f1148e2f399cc88f761c486d94a287f700b40b443798a362aaa0f1c07f03dd06e622095f081db145c28e8aa2816f18bccf9409b8dbe1ed2009c5992751002600980090ade12e4253855280270024009800101365b640a796db19a24c8cbbb8387311e085411a80b70eda15e4aca842102e202641fd81f901da) (ReplayFast.packedGroup 6 0x43fc1949164807f684c836403b85fa5654002803f011e111417e80450352340c36e80c30182000401d856d09d62accb3295d30f42519201dcd030cf61c644d0803b19ee196491193a50c7d06a60228005104200fc047844505fa026438c81a930e24d5c13a97d9269619ec36e85950a1618dc23d839f2b9506a601f8a7f000a2084047844505fa02640d480c5000223449a5841f125e5afca3241a9807e023c2228a8310420bf4002809903525c7c2a7998514fe0d1a0d4c0450e322e7c01d95f90cb61b74088988b013d043e678831e811f0e0ca008005041e139c27584790ada15c42a7855d10420bf401f971f021e03dc3548001311e16b413e874f05b2043c07b82e10472023c10a9401271e016c022845b0e320a8c8fc985330723bac08081a90b3111e61c180c305f9043e08790911e522aacba68fd287070014410820f0a9e1cbc2b68571007e5c7c1a3c5251556297a13ec1d90a463adc8508fe31e6a038cba6420f85fa06e4107803f280200144d0973505fa2084b8f80c302d60b8400081ef1e522aac7e9834728c9083e01f8045173e5cd441082fd01325c7c38c8a7f162205ac1c1874d0e9e083c23c850b02c209dc13e810f000a0004397866323d25144c6c84f52dfe432c8989191029e1ff43a0427d813209d413e4663a3d22aac291447985fa208401f816b000a1cbc53f971f08f1083e0228111041d0e0e17e803f2e6a2084588816b000a29fc5cf971f26960e0c2d6866303b20dec3c5438382d61cbc04c820f02c2478c0ec80ec841f582c0ed809e841b083c461820c85fb0bf41c1466383b2473c8f48a5d0be22a321c1c38302ed11e68f18aab01d90e0e01f970a868f4e84191838285fb15c40bb403f89d200fa0d4c1a106f64dea01fc03f088257c40d442db81c6039c6da42598a3a145c5914201964e2c7c28d8b0a814b4e1c0528b48835300fc9a7817681373a5c0c08fbe807f1c6441086d70352026c100874f007e05ac04c8703088a5c7c00280450e5e044416d81690002287428588c90f2612e477485d708f2614c97e83ff04b2093c1a382fc88f301142ec80c50cc62004d2d863f013e093c12c42db8dae20840228201073e2b72100c03f1042026c0b586d72e3e00143a986272b2a4d242298982807f1b5c0d488210e3201140888005013600fc3a78703088a17642a9850b11923ba43578277073e1e4c2eb80c3134a2d0c59d8b3704022ce201fc4ef0e06111436b99130ea6142433f803f09725f2411b8cf2840368f459f409b82ee026c36b871905b633dc2cd92fd10420e7c36b81a90e320114088874f088a637cd2d80010f26080216dc1a905b617ec2fb86d710421c6404d804502221d3c00085530a1223240b384b90f2604621f8cb5b17a90b6e36b88210e32026c022811109de4d1c3a7800505b64ecc461976531be01fc00085531662232216dc1a91042026c2a986d70e32011408888c9073e637c1ed806d34b6059417a809e813713bc0d487030dae0014c8987530c4e18d433f9349000a208428484b92696026c0bb42a1a696682c60a409ba83e5c7cc6f934700fe696c0008167013608442d5828708f20b6a132c3cb054106a600286d70e0e09944108a95013206a438c804502221acc3a783f102d2287400088c909725d2c17e998130a51ace36b88210e32011408880050e0e13bc132940127761cc454a809903525c7cc898753199e232431386350cfe5654a2b93b1007e0a0c3598aa905f2260e0ec8cd68d673194898427d84fa4992132c0050dae1c1c9dd8821152a02640d48719008a044413283f102d2000450e88c9130612e4ba5807f14b50fc636b87190e0e0e7c1ea83a10d6600049e28071046a08bc8e142658dae208438c80450222001454a8707277602640d4971f3226142428588c92b2a12e4229800107e2099403f837714b7583c17e42658002001436b84ef27761d4c33f803f09725bfcaca804526961c1c38c8a5b011232d413243f183b223aa132c06d017e0fc40ec826495571f148484a95835205da52dc7070d66053cb0e427f92b63aa46fa808d14b506a636b8821000a05ac0d4827f190906a60d4827f9042001436b8da10e320004c6f807f130614242a941a9800a4d2c41086d7322616b4bd587530cfe18d43138509198e5c7c38c93bb09721c1cac38453000205ac1438a9503522aac19182651d5209fc9c393e3223206647c34a958c62189cb828a949a2f03dc06182e09a07111430482372f3d2086410857102e133e60e1820a99ef11442a94cf38b56480a66bc9cd23212086410931f0aa5333ec268a050ea5327e330828699171984124828483f3189ccb0410f83f2043a642d5e50ea5033e89890ff22ca3f4c0678ea8948344ac52080e51d45033e0728135019d31de195832922a10c967dc8f7f064a3e723dfcc7702f61efa63bce3502f2388a5b9cacf07662cfa4c1c7072e964f12410c17116e631dc9968821000a13a43978c85191605ca132d1912262473c86582651305322eaca849506f229c4534979714f5321627498df01ea05d263bc4e90aa500fe07b929900e200fa62ecea9202e06347e94a198946286252fca5f14f12906520912a987f2f7c7f98f65031e41da60ac8c301352f7e5ef900d03063d225efc17d28952e7e039806f09e92dce2b8970a950715c4af04a7f8882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d6e2af8561212d25066358c0517ee128c61886cd19120fc49eb8b5b014b4c1c00088d911ae02945a492c90cc2030c17381731972054460d8507081625023b3cc5b190a1d9c3b48bb7192e2ea23b3cc850ece464c834856310db15448cc4767990a0ec46568c0717f2667456d876709461da4a8c8b9105d21b546858a1118391d9e3b3886d185d32b66428cad0ed22fac2989992995b32143b48c978a56664a642cb350a320fc46428c6b8ed231aa642c3b1295e2b32635d1970aca41b262dcc5b0ed231aa62dcc5b18922fb45fd8bab1826304490983b10d762b3c6858c0898d74dfc633c555233d316e1118bab18220ec4a578ace989330445d583af167d24364868e8a986f393c0cc8f60982b309c5c5836116892e7ecad921896df1db4d084b0d81f25332584cfc91fc616ec7bf43f187e2146428e8bc884b30964584851916192d6e600851918512cd65da851917512cc679d8e2f03023f9a593c65304861df2591cb23030606047464b239f66061c7124b1f9f9e060c8d44275887a09d24fdc3c513f52c2e5d886a117152b965bf836116712b7699f97b295533abc0bd901a952b29dc2968c00951b48843374a8387922ed253fcbb1078e2c0252fd2211bd5295633a86550486593ca93933f0d2a4fba526ca551a622932078c04f01e12976322930a85470a8c156863e8f43619c3d08fdb03023aba52dc64518b632ba52cd3d1052a0a647334a51833a067c7154a37946e29440c781931c55294671d81991e9128de7488fb9031a4032511ce9334f654b250ec3e5084e10622ccc5991c923d640c68fea8b33166471981811e8116660bd81791c410e764ec8c67189206141ce409b8b32026ccd6490181c6240239ec6690e790436358810c849f093c68f49ffb0ca61a2116c22d146d27660a88c6a835b0f0c0d649cd8e266352306c5190c19272e2a19946936719246c748f98c8a627a023c04711f126962a0994e9223088448845c18da217024c1c2172b41049e0988126926712a4d07492f8dbe2cd243dc237273d074610b81d090ef05149a345ff8bfe09fa115c22b126520862dc9a369023191cc6548018cda5392378c6570de1186630c99368ffb1ac466f47e98ce221da3e7c52d19590b5e35c82d68f63198468046058c0a452a3d0c185031238923c9c17f031238da314c62908fe0f145db47418d6a4e9a357cfc71fbe16ec7bd466398b2325a326d6450b45148e02a803305ba0f9c25c446f88de477a23dd2af256e193223bc13f02663e62237cdf108c246fa1c1c0e31d490d1e0b3855486434c9cbb342bd979a176c5e7427f83c2582a108c0392505083eb1586888353190c3248ad0834306845b7817f030a3d120d0cfef1ebe064484c40cf819e3fcc7b28191213d03de0799432819f083c0bc817f1fc100ee13f91c8801f003c0d480cf007611d450289fe819f06a401d84411ab9023e57c851b160900ee00780cf03525654b8f8005202e00ec108400f8352003c0478005007603dc15e81a10b0d0af619080f70352003c4d08d16834311bc23b80c305b2502415182bc81ef001401d800f08f60c840d480f7011e51d429185872bf2068404c8b1121b6582c33141a1811e05c204dc189030a38aa007c1a10882001401d81a90642023c357800f28ea16b4aca8499349623bc20f8d0308ea1574318859901360d1c113803d0b3203ac1c1400f800a00ec0d48321011e1abca3a84d30b5a1e4c68187a1349611d4061845b2b2a1cc400789cd261a1ed43a08f028f43001401d94751a06134c2c3909128021f3a3c9c005007606a4190808f0d5e1fa40d0c1a92b2a001401d94750b5a0c8404785872bf206823c5c53f17b10c8619081a901f21104274849c8e83276489389bb1f190c8600281a92b2a023c55580cf800a00ec0d4959528ea16b43598a6a811f06a407a803b000a023c067823905be230ca0894b6819f00140d480f5007651d404795dd31be15ec79485ad2b2a033a047c005007606a404794750b5a11ec07a98df02d65f74190857b0d6631744d28a508d6768e48f3408f835203d40a6816b31be15ecaca80050d661114118808e8d6706a4aca8005007651d42d681a0811f317404741a1819e3ca2007d1a11d1241b47888fad233e461c1a380e3001d033e0d08ea9239e3f4c8f3913101ca003a047c08f019d1abeb9a80f90b0d18de0918631936642722cccf65213e066c729452388825f0223ddaa528124cda157c2af247506a60bb81a92e16148c002803b28ea139c0ba971f2e8616b40ba97ab28ea4d5c23d4523800a00eca3a85ad03525d0c00081752e3e5eac23d89972bba0a04a32450b9d4e3f440c6901488f706847e98df51e52473c8f393cb1d5111e6a7a941107b5107e4088a2330ba3e2a1c1d37b027204cc7654347885e10ac8dd42fd827204fc784427f890a3a8a108c7b11d51083e7a48185203d06a601d8005281e13a40d481772bca03f450741a9800205dc01d8005281e18cc0ba971f256a189c9a49411283e13a424a84ef0c6a637c9a3807f01be0a1c0d483fb03ce09fa0d4c03b000a503c31a8627050e18cc95a9411283e53d4b8f84e909de18c436b94750e324b041cf93c504220df4ae585d9139612546ea81a9041e639c5728b3684fb21ec7f24275888211f2107cc35186e30e44418c408353125452c808f9fa6) (ReplayFast.packedGroup 6 0xbc61e086ac84b30bc43fe420184b2080239cc6530e710dae10d836a822f088408b4ee788524e42770c1452c793b7e9d782d89dbb03fc2208cee87e355c40bb422387e2088a76dcc65135d3b5e4ba8937075e26fa76ac70527da1c22769c4a7292e58d2763d7ed2bc657f273dc6b51cf50c9619283271d8d3b4638d92529b7736eca7e41938326061c0be8e3a8f6b1ed453b4ecf8f5e0a043f581eba54a07aa051c0a30c7d39065278a7906c2295a70cce19031e060c7f34e199ea205f479d4b31a90e000a1adcb3106b639040c68f5086b705ec0bc8e1886ab0d6c1aa4e7381fa493263bd0f318ee3ee268cce7320a132b639893ff2891050e0a18d19195a416a766c225043e42ba765c28132820a1a55dcc2717162aec24b8a668b3f167c64c4d2b843a34aa764ceb922dd3b1e19590e49d833a4c59b4ebd985a2d241b08b8e94b3296488e90dd053639c2757cc0f1d5e2cfa75cc6c30d9e2e32759cea11665001e0038c269b6f2bb4b1d8b0291a336dc2e488d0828705040a14e379c6e2b6a757c361170920de29488369d432ecc1b08b769d272f4c1b08b7c95cb2b945f24e8da32a13147d44e0b80fe4a22021c661008509c60e6864f04e119c63388e0b10b53a1e038806f070e4d8a42ac52710a93a069508613285d122636e84889cf71784c9e92b911f139b61e38add28d939aecac880e9ccb16b4cd74e579ad655ea72acc1f03ea2c02728c6b92495392e388867704824b5a724c6c30d6a244a71fda43180138f626084c91f4d1936321864c8bfb17f420496c69283128c4a04e3997a264ac5e94e3795860f3455e4c4f9c6e150429e8c4e9c6f315c2a38c7490af128c42b4e359c5a38ce2a08e318a7a2f62716d94f17b538965fb997b16922e3c6028c23185a128c2f087130b1e27d2710cb3d17060d846014e178daa2452708c653265138363388e0b882620f4440848f27124a7a6bdc4e92446102c6bd4e098cfa6322703c2dd2d090d7e1af8b009c0b0b0c57b435f86be2c0a1b6c5e706d9380eb1298929bff50f4c5745fb845a08ecc4741ff83fe17ecbd64dfb8a7a55d26fcc1472c450cd617494c926ce0cd26f9c6cd0da230926f8c29b2a0102f6911946b03b602f2187c30f101937be32286b50bc25a249d34deba30a460c2618fa2812f0b9c04b4dc78bee371ca2e42058cfa08142eb4de58d7a19143348de4817b198405e430190ea1ae432185e7060232e26f2c5472d4d0c3e172830e9bb319646ec44a58b2212949b94de3b0761a0a6f0c6a70e11377e2269297268932ae35e8caa9bb712a4a584dd9881660ba1add83f06b5375e2f395329ba3465c7d684c3233d373e36c867d0913191c24447e988261fa21cdc2e70735187e17386b90e2a187a2cbc71b094e165a6e5c6bd2719371eb7f96c69b8b0944ca24a5f96e23032460c3c714be2302679cdeb244233ca0e4c25505f207226e1c299053643626e0c2f32d5136f635387069a5b28fc8f94d179a2e34b48394d03832e3fa40ce8f368d53340c2af86a896b302345ac4dbb8436089486e4db985b603847294db1ad0a0bcc6d84db788725c5c1184db385ba12d26d8cce3075536be67385129b4347fcb1e4d9b8246305cd008c269b1f08d40f34d2f810a01f424e461b94f629b45378a690c36293a5b1cd2f16c5362e5fb8ba7075e2cea6b8ca3d14f60ecc5274d5fa7c2091ca184d379a6e39026a8d09302fa46b2049d6bf0125345e6968d168d531aa489c4d3f8db6594a21fc43f04610a8e15183e09a775e1c015977a9a5b34b430b8f4703163cfa61dc6451875065e0c881971ea9064e7f98e53032641da69bcfe70326414a697cd2f02fa05e47d84d2fa012060c7a14d2d82fa05e47da4d27949e29ec1d78a6298fb0b74a58803298c7373c6e28db2955b3a3c7da818120e528a65148c7d155a152463145a191b221d446d939d0bce50e435885a096d3179ca1c4b2396462da4838490b8d7a242a3bec6bd05ce1df20a1c1370285347e11497408287050c7a84d19827e04cc7cb4d179fe2063c7b046a9a26a159482543518d520d42681d1392266158c8244d018d4a12ca679c3c726b1333e33087eb25e612041268249286917362e697669787333c5e14407880e125266fc08133192f0e5c58bc31575333e5c583c3199d1eb617a86db0f59335e0c18fca857346948d3856520dd024e9d282b88123024c0488894999f0f3c5334cb585ea0d5a04ec143013932b609a8f5c992f07c4a6b42cf84d202341674c898d8658bc37640a5814a5ee4beb949b1911250633499290a0d21b64368940991312d425484bb297e3372642c0011695320e59e940d166d18b639984a70c5a67c2633c6a50e09250684591df0ac6475a436c94110d9316e124803296b7129c2ac850e814b58d4052486d90da42324a0c55f0ac24222436c56523b10296052876910da1da44a04b35aaae50924a0d37f332521b684d91ed0ac6664a0acc10702b11d9e96596a4814b02943b48a3f18cd0296052876710da52bc111486d959e30341d980668ecf02946084663889a215cca140a5814a1da45ad8663068e05c2331d09f0aca47ba052c767176a316c3b3866312820294436466398b2198c64140a5980a4f5c5fb84a318621b3461486692882112c0528bd49283316c59a8c5b0ece2502331c5270cc531ae2c68643251d)) (q (ReplayFast.packedGroup 6 0x3842329c65306be5fa413744bd898e12f47ec44bfa3a212fc7e449b19e3204ba4c2d429241a48424c0c48b107a6742308c6d10c21253e323989e916b5ee4a4d8ad09003038c24545a1a9362b1c15e85a117a62f444008d1b2f7237dc5348bcd1ea258ca400cbd100022cdc15e85a117a6526c5638ba3322e0f1c5798801179a195ca4588b50bc22f3a45acbc7178a522c6a38bce90031ae433487ef8bce073432645a1857a2f1c366873517a6261c5be86a1174634445e4853d17a6526c39997b9158e19045e68bd11c721684bfa8b36857b2f1c15e8b7d0fde5ee45e647ef97a2000459b949b158e26044c286e50d9a1c444a78bcb0a624c1c46c92431c2e2e8c25188a917910af65e382bd17a22e8c36d949b00022b1c59b83ad05ce20045e58761012e37b4cdc8705179a0d743f7480180022cdc173949b158e0eb412186691302261437286cd0a624c1c46088db11ae490c579921f179a0e64bdd8151179e163ccaf84472ece69145e442bd8db62f1c36687351152346c4a78af3147e29a41e8952b11b622345e88af329361cccbdc8ac70352189c4d98df70482200415e48a99db218bc967488f96d2172a422c12f02163d92375c5190f9d028ea4380a28c23104c2c787150946113445495b10f1220e46f886108c3316342f3888e8a2b23149d3436d894614fc903435f8ca61c9214fc975137e0ec44844097af7231bc274829f184e1b0c5f9949b15aa1cbc3ae857d0ade139c26988a7182e300435b8097168a5f5c0b88cdd02a201fccaa8aa7116a526204bc4a3184e305c35b864f0b1a1b0c388835f17622c2c17383ad2b26025c53f85d92baa366a1afc53d0e225f5c5e8844b1c962c0468d8b8b14ee0b94422429f98de1cbc2b7949b09ce13a426997b9114e0a7c5668acb15ae37ec568429f89ce1cbc2b797b9114e526c0d4800118de1c44274829f168e2fd44da8c191362300c366858d324e128c29e88db11b2490c4468e1717662e3468d97d716062f4c30c8e4a853f139c397856f2f72229c0008c6f0e221d742be949b09d2134c3618515053e0dfc523835f16822fbc5fe86b906c2394417284a30a7a395a1afc6c32aea0db40e68b3b0a7a2cf214fc29f134a55d214fc71117de2ff45d699271a36236cbeb8a7306be0b645e683d108960a7a28acc6f0d865ee4000872f0eba13a426986a1148e145446c88752cfe2d04c8b86b90dd6176409195d5078e0d7a523cb871ef22cb228acc6f0d860004397856f09d24abcc9583bd078e0f247438e35094e4ad428a84af0c7a18ccc878a4698df1cbc3ae949b09d230ac617916f00023e146158c6f2b213e16397875d185600045a5949b15b613a461786b917f21b1c32484d30dd622f4446989f17d131be32b85d90bc24aac2d798a51849313e6278c6e9f031b34404853d09464d027bec66b25a93dee78d837e9ef307341b64f778c4e195cd02831e98b7000457348b7a63e0584cda8473849a316a01ac8b7006911b6239846d0c7d3dd609b81032b553dae26284c322b13d165d48ba727fa2e8a77cd9f5176d3b468b89063030a3e72736c7f51ea538c62a2854b17d5345e29f854918ad065e68b8e6d032d2a467a28ed0934b26945484e2d94ae3be45bf49a59c5a2a444d28e309ecf0ebc59e4f65ad160c6a7afcf5f157d3d8e1d78b769ebf2ce457399dd16813d761ef91b49eb3191c5828c2317ce2ed412285e12f7a226cc4f4a55875a29527abc3d115f139262a28e489ea71b24aa34f5187a22bca7a7c8590dae595a3f7c5d90fdd3a365808d1b171538f60908b089bd737ac71e8e8c9e9b04845c74f4bb1e6226a7a4c6d10fd1341668293729e8f0f4441f4f458a9615345ec4f4381ee026a768d9ef17f101160228ed0814701140514df9808a37e2703c0451c0d36c60228db0854701141514d3f808a34fa7a0c0452ca53cfe02296b4961b01145864f3b808a5d6a157c045055d09de02282769e7301149594253808a094a79bc0452729171602285c49b1301146c4493f808a24fa798c0452b693cbe022992e9e5b0114ac44f2b808a5f2a794c04526013c9e02292509e470114c764f21808a524a088c04502213c7e022978c9e3b0114b9c4f1b808a5d2a78cc0452c413c5e02295369e270114b2a4f0b808a5a12784c0452b950d660228358919301144644f07808a49fa782c04524c918fe022863e9e0319a4c95923f17413bfe32299749397104c4e5441987ca106277ec0452d293bee097812d004e01f406c4b3196620eaa1e6caf9079a2e0a3fec3cf2d551a7e34f87fc8b5316a45fb4e5f9cea397c1948e1c9df32e045c1888317113bde97381d89de70b941324ef18d7a1aec5a04dffb512509a6e9c44b0c8a1c3cc9e8dd329b22332362c545108d09b66ff86c504d929762a28a5c9ddb5a4ccec4b3585b2601c59a426d8cce09b2775c2272b9d381602282ed2d6a52aa681c3cf171d185e7028aca832f345c0cb8d030c2e3cfa736c18b1a05064e1de819290ab145c42a45fb80fe17ea4a0c53d12811df61d7877c9af719846bd4db98cee39b2354c4d30d5136be6d788c68ecf14643b34d13a88663220cbc17f032d0dae0558db8826b04d41b5410d8d4a04320ffc67d03fd211e28d92b1260e1a3422586972cd213fa422c6d5108d1bc635c86f086c71b241b147fd8da22112356c6591a25) (q (ReplayFast.packedGroup 6 0x3a7c0388cd9084e10a474b8ead0b565704784413585fe01447158e0f14561e8c3e380390266015474f80531cce01bc038805b042e06ecd4d81d3263236d42ce8ea9084e5f5474b40af931e383c05783091d1102be754805300a238ac02a8e9f09923ad42628ead1cce01bc2b68ab70dca04d43ff879f1456383a056c443042a10a405682191cfa02c407f801d1c56131422180ff003a38ac08193850aba213a056c4290436016c1b58e53027200dc3bf881f0f1a4c643d18f3d0f0a02bc3038e5900160bfc22d8237015a096c43d81ef1d2e056e2ce8906816306e4827823102b6073c17780ef016206dc042891d2261073e0e781b9209e08c47c680b102d63c0c6ee8131022a1e8c3c885a31ce25e6c898845b1b41073e0dc831d209d056e0ad913704e6073c89842739e0606e4827815b226e08c47ba8f8c839f06e482780fd04623e3405884c5249a449a0adc1b9209e05340ad41b987ea44dc0dc8ddd01ce0d2c7fd81cf04e65c7c7c697591e0506e61fa9137016206e4898434b869609cc4ed8f0287eb09cc058887714e10d960a39760863b08c47c681031e050aa614087af0fd6357a118c14502b702c4b1e913081a7147469a40b18162034c82740b1839e02c2069c0b11e0604f411840b181a63e3405891370a0644f40589137226215b489f84f90552413c13980d31f1a157418e8e71012a24043dc87b32c3e04040ad431d81e60364013961e855302c4118d1370af644c2058c0b11e05046e22182308163034c7c6855d0162051c08d904f04e60d2cb8081050551046e05884d301a63e34028811b227e16049f691410862034c7c6855d35763fecb8984c1224e10d4ae296a0823715d489840b1a21e02c408d8309222d09ee3de8365109902c62ae879f0f7602c4827834b063902c6887827b1bba034c7c6855d0f4e214c1fa914110321e8c3e3879d0f666aec7fd8105226203d40698f8d028a44f42ae84430aea2834118913f046e437427c851f215a116c0588dcd1ce109ee2ae87a710a60fd43cf87bb0f461f1c898827b00c6039c07084df209e39c42ba8d3b227e1304893427ba28202ac0698f8d0aba0c7413d904e863b09cc0d5427b8886051407e8a0d046208dc86e90ad0616256cab940d381a644c42ae85750af644fc89b831d224610b413d431dafe215d489f857b226e1574893842904f7255478140d3a09e1574781813304e6034cae1427383460c74139827b0b475be4898434b81ce038c6ee95951ce10c760d191311bf6168c89b913110e60c7409581471e0604bc02d8e7101c6061c88e834b1b761efc43bc565227921ce216842922465fc489347bf8072073c9bd431d82120c722d1d71f2c3e0c767fd802702f639c418e80d88a075c7c7fd41cf82723c0a058d58104b606ec0e78f0280bf02c402f43bba2c20eec73b44599ed6324a13ac5030496228497a823301861c7413a859525ea030c22c958702ed116643985a30b2a1164014824b2c36123c33085031e0a4bd445081bd038233b467b80c302ee21dcd5095e706ae1efc3848eaf22c121cea4d859508b24bd4b5d824b114208cc0618b6d05be03ec0bb45a3a936165422c96bb10e6168c5b6c3d70ed1168e67684592d761654439978f25ea092c45080c3038208cc2d1847d16da21b407d82de96db526c38e8f090e8a1da2439c0c319da4bd428185950f7e1164b0d86610052140c2ca824b0b46123c7828cf723cd1efe29281773542579c3a889a48b47140c12588a125ea08cc061871d04eb11b425d827519aa05da2cac24b11424bd411980c3295e06cc0308491080a11f2281c63308b25aeca3992f5055a092c450823301fe0b7a247c2fb02be50a222cc24b01863434ac642618a3214b422693f511f21a445b6409d966e146c5a28261013a293c2a1845902ae2ccc59d8a4f0a8619ac9668b4b334a4ff49f3868f168e216c505875f276620f4446928715cd116680d90110ae6407204ecb37168a19ac9668b4b0e32146c328844b126224d459f84950a5268ccd1a883910d2227414e848b0ad2627ccbb842b018e038c0a08227013a4c6c0bd87bf127e3ffa130cb37168a19ac28d8651089605441308b3f0a5252e42819a331682216c42e889d1066233cc4f997728565efcaa585d904d20fccb638abe84c32cdc0a88b450cd64b345a587190a36194422584f7149e09842a18eed33b22ccc22c94b90d221a3c42d995f14662d0491e8abf15ce08fc33f859484c305445a28a4f04c2123c59b851b14ba2d2c3af93b316722b9ca0f997e891f191459d8b390576293c29f87130cd611344a096af1696216ca86875f276622342ec94db1ebd0aee527940128ee3522130c16302a22d143898a4f168e1ad459c8eed089a150c28d8b371c222d2c130840b001e12ea130cb45167219ac5a386b50c8a2d042f38261107221f444e868505824bd455f82c315ce19fc1eb825105762cec06380d933fa123c66f99e9168509862c688730eee0e042d18261276938464a08b3a8b7f19b42f08de30b7d098611f81cb04c2228455f4d499686352459c4dfbab2a5be40b7432182ce0c826fbc67f0ea537c6886874b31e91b9e0fa9104899b0cbc37384cc9a2341b4c0e900725ce00fa50cc53f14313376697812c98df003c2c24aa783ea14cc8824a7fa06a39740c08f6e948f4f1c79d4a3f8e1e) (ReplayFast.packedGroup 6 0x21fc1308bae81a73b5cac18c4904d6034a166cf2305990b5e33593d4859b030ca50849325e6540cb5b42bb8ebe504457880dd2625032e05e83af2b06096c5d28675057634d422486511a4e15345d882d515e20d2c14e848b134e103c065831d11b620cc446989f0d121764113842b059a59e43f3846710360fcc1f283f72d8e0b5c32f8e0917650c7605e83af174a2ec4693854d06390d2e05e83af174a2ec4693854d107a236c18ed9a71b150b562a68675019a260215dc0bd075e2ec4ac180bd075e52845d286750e6a3b5c322826b1a4e0a8c6c599b711b6223416a8af127f211fc06682bb06390b5697098e0857f560c5da834b1a4e30c45418d8b05aa30a45f3854d0cea091cc4988db11b2235c41e87f5243e0dac5ea829d081e27bc33e91fd057e325c5c7436b97ce2d24228996f2ece27bc0a884870c46501a1a5c0bd1a4e2ed49bb958334ee0b9c5828be70a9a362c3668cf302a226fc582831d0a9a0d2c0b8857529410c76257802906390a8e1f0871b08a2198415198e085ab1c6caca82a905aa5054305434b97aa2c14224883e863b037450442bb8ae63a4205ec0bd1671081678d8708817b027459e8b4516662d2405e999d0cd2191449b95831a4e34c42a692eb11b64e741028b3732d6603433080c3116e2d041f982890d764fc2102c88d107a20cc12d8449053a269cc4f93ad091610ac2ec8227019a032c57382cd2cf21f9c233881b07e60f941fb96c711561f946e78b46817b2d145a48645013a2cf43878b33126e560c05e8c49040a12bc59c826b092a003c3358d352f2e14743a58d9728d2469c1f9838b1069081659d9583005200c405e8c49013a2cf45998b49126e2ce4135852f1a6a125428e827323be1d0c3a588c9234e349c68383c1165902f659c809d167a2d142a78d27017a1d7cc07893719f62d245a3854f0e1e2ccc59d800f0a920aec1778d91256a57a42238d35112221fc1228b4315ce1b7410242ef88365b6421a843922c2479437491d881931b7406442bb881e104c5a182618dba5724064c20534420f6a05ed80f28ea2ce459d84231a962d0a04ecb3916922cec6938b45166614ec0ab844d2d5e54a45a5885b111a20f427b8931126a560c12d86450cd6003c04e80bd1892154c28c826123d6532c24586890862135c0648eea817b560c06184a3166624dc322870f1a4e2ce40ab853f089a19acb57885b10b221744468875119e2374cd38b4b05de1c8415d8b470d8e02f45a0858d071e641215dc6d70ebe66e4a8682bb047a1764b25804285df24dcb4c94890d6a2d046bd8b4685b716b4af5870484f309143084273892a5e5a135d4a1301a10ec06195df100e285402142698a56216c46d8cbf09fd094e83e8e9503023ef20eac91911ea0752118c3752955085e299930483cb418c802817f22e1073ebeb97b9081906ee60c8b4106c22e1a0dcd06f0e9642420aed07714c240320adc0070161028e051825301b104ce53b83c1176102be68b8c7880bf112c4a04011821252a2006ce8900a6399c0288e2b004a01cc0088e5300be383c006813302b60ec46948e5912120794061840d015e3a5a0adc0111ca6017c70780511c56003417f8a2b0f4a205c0b5806d00e20ed412d8975319a37141288edb016104ce39789be815f3aa40dc84ba801b383c0298e6700a238ac0118071015e34a472c81e7330a26fc02f8e0f00a6399c0288e2b015e34a472c80710046079c06189870022394c02f816b1d62383c0298e6700a238ac0578d291cb24efc038802303ce6614061815b075e09e405882190b3a04c40818e3b00aa3a7c28d8115015a1e743d18e970f661f2c4158fa10266057475b8063001a16ecb0882c70be5056e4a9893b0a3a146c4a38943120615c4b1a40af9c1e02bc73e802304b6363c72c830d126d017e6da80af1cfa015474f80531cce0144715806f0046383c0ad8e5900be04d47d08eb70b76353cc5189aa826b00044d7405f80a238ac0298e671b6a056c0088e5300da01c409a82ff00be096c13482e1016104d60288e2b00a6399c0ad8e59026a4efa02fc0551d3e3a5c21380511c5604c46da80af14561e743d187a710521e44411885300be06e475684c51d8e138c20c84fb120d06e602a8e9f00a238ac09881033552584a0adc26b1a5104d674b80511c5604c408180551d3e1674056d4bb022900460d18177015a004472c93bf00e2008c0f380531cce09e4058821901d6383c0288e2b00aa3a7c0998e97084e258a099c0551d3e014471585ab1dea3ada008c0511c56014c733806f00e2004474b81331c1e34a412d86391d5104ce0298e6700a238ac6da826b1a52383a008c0531cce085c0288e2b0266015474f805b084e00446da82db04d64a742308eb08023383c0298e6700a238ac02a8e9f00de01b403880731a52096c008845b137502b602a8e9f00a6399c0288e2b00de01b403880731c1e02b416d80eb06f602c40ad8e591a52096c31c81350021056e02a8e9f00a238ac037801f00e209e486d8639026b116c4dd8e96815b0bfc0288e2b1c1e28ac3d188230f221e7c01c8133034602bc73e80551d3e014c733802300b634ac75b81351cb20c5c0dc877f043202c40dd8e9702b6014c7338219016202bc73e80551d3e008c03881e92ae2096c6da805f015a5f6c3818eac837716ac1f841b980aa)))) (q (q (ReplayFast.packedGroup 6 0x4c242628b088143262c475804f014213fc1fa44f980aa013c35943f580f60fd427c892287eb01ec1fa84f9801250421fac6d71256003ca388883124a153c2c0407b87ea01ec8d54485819a3a2a1fac3d7123e1214ceb83f5135512164ac83b58dbe0f541da407b935e13e41de848533ae13ec03880730c12014c027880300f513ee1de804f0dae0ed427d83cb12ba13fe066800c89f70ef436b83b533ae23dc47183f583ea0fd227cc3bd090a124c47083bd090a124c49183bd090a124c27c892d0dae24ac49099d71252013c028800f28e2220c4928167146d13e61de8485092624acceb892900e201cc37285e10c1247a2249c78318e63ca2242c485123e25d41e288ea890b0ef438c806d00a6013c03882b50f0631cc33f893d0c7d10e60288fd28013013c037806d00a201c40398383036e153c0048c5c87eb014c87f4383809e0144555401b8706006c4c643b585e64ef200dc01b05de26ba00dc01b076a0e0c3a583f511d5106606683cb1cbd0fd64ca899d00de01b40db804f00a2146459143b5876a26fc372801b00da014c00f8025009e01c403989af2fae1064ceb874b29360fd417080c5081a0ad46328ccb130d10661c192d887e3112ca5643b5876a006c1c183f1070626321f8c74b0eb6106447e43b58706006c1da874b07e11066037806d009e01440db81d487e301bc036804f00a206dc0ea88fe876b1da41c1c9af00360e0c1da83f1136e17844c78d4713150fc63b089af137e149499888db107a0fc42ec85db134610644ca898b131e104c14e9419130d10664239401130d0fc6292933111b622044c59201131d0ed61da875f13850ed600d8383076a270c2dc875d0a9e28e451a85e111d90ed61c1801b0aee15bc1da874b136e01c42dc80730c1226bc2f0898f11d601540278051235e17a45aa8e29098a3a721dac71f0ec90e0e00d80a10ade58d42ad40a1b3ae26aa00dc0a133ae26ac02a80a1070601bc036807100e61d7c00d83b523ca10648e543b580de01b403880a1070601cc3af801b13160fc421c848503360ed42498055098613e48e3443980de01b403880a1070601cc3af801b0872262a27cc00f11f5124e4fe85e1140110e602a8053009e0ed473085bb1d310fc602a8053009e014435783f1090a388a1f8c05500a23f021c1c98b01420e0cceb805507e223dc478852f0826472a1f8c04f0a6e3a940288fcf00de01b40c089ac8707675c02a804f00a2286c4fb841314e215247e78e9b024203344b39879124d0286050898b070610e41f884f909261d9c4ce4493809e01542498a1e89f30fc405083830872262c02a804f13ee124e28c803a87e3263c1c1898b00a214ec7e789c307e223aa21cc051131628ec2a08fcf131a280c47f83f18a82113402a804f00a24aec25188d72592141c4ec818d0afa5ec21c1c0a113160154029804f00a20e0c51d8a17131a240c95a963511fe059c319857d09d215344bf908d1472280c7e78497030225b474d97e1082628c21c1c98d07e22654481816712ea262c475838311ae10e423fc3c933610e0e4c583830873281c2a484388707240c0b3963512ea15f4027841d079242341c983830d463c9221cc04f00aa01447e78ea52396262426299df23b10fc62ae898c814302841f8441980a616ec87d43f58cae008c038949b072a60da1dac055009e0ed21f8c04f00aa01bc036805300e201cc4c589c333ae1d6c00d89ab136e26bc2f08821076b47342428ea68143028439a898c872b526c011802500e65ee40e78b672b1502863ae809700de01b40388073072a107405089f0872b263c02a805123b23f3c26291ca871f015402780510b310e2e294936886f71cb42538005096900ee01d91de86d7391c0c481851c3d0b4e70082d3030a05e4800434b85b26a0c05841c58dba071218ec00506390c3e895830f22590c763549133226a1584823430f8abe44a215fc1cb0ca50a8e2fd82de84db33c495e426b96762e041b08bf481a72684bbc40cb8a9e0324c0780cb28ea108c1308bf701a6003c61440d381a61612130c54f0a22143c31986a52ccd034ed5d8dea8197153cc0792b5088e115c2a7890302a257a4253875f01922d245da997b185a2f5435c80cb171e3af40698c2313de09b2069c2e72b920ef4187839481972ed438a89bf30f2341c9248f588193032c05e8b4905ce09845ea8c2901a6312476b826b19f6153cc078d270e2a362c0078be70a920324616875f0dae3b52064c449001e00b435c86c710fe308cae480c9081e106c14e8085086a20ec0958d9923b251e47e7426b817a30a405e9a770cd2034c62482bf07be0f841de82611a4e2f9c2a68bd51b16689c46d883d053a103c8fe89ee84c302f476b80d31892560c13082a3057d034e05e95830aba26fc13580bd0aba30a424a80d305df003cb1a42cd8cee689a15dd4d5078a20e490f935881a7349cd3b85390aba1da42ac91e681972ed405ec0bd075e2ec40659a751dae560c06982611a69034e05e83af01a62e92130c26b059a092467d40d38c8a032cd3a80bd0d7a0ebcac182611892034ca0288cd1066223491989d3313e4eb405583f30bb20b0414087af05760bbc36e96c72d790bbe2ec96c70cbd0aee2ec81bd03b6623c32f42618892032cd3a80bd075e3b5c67d854f1a4e00c40148d8b001e152415d8bb305de) (q (ReplayFast.packedGroup 6 0x230c41085b9281e1b5c38c89b105b62e942098fc90fd268ec538812116f51fa6292855308921b44a8685d90fd1208622d88170aba1b5c4618719092a16e44d882db1fa6473c2098820902f205c3978bb4905717742f08bbe8fcf1ad426a87e6904714ec29f8a64904329940908b7890372ed440bc80b1766116c40b48198d7a1ad45a38001184d205e5d28f45174e14ec5d4480b894e12d40078bb090075fe49a891fc8fcf14bc9f945d39342034c789928c8907020c04284830ba507f60ed90ab302207f490a47e594f20f245d947e1871218a23e3c24930d509660158027017209623dfc601024647923ded16922020ca47eb46378c0218da3d9c11102d91ec61e4932e88ff2f6c23f8a6e8f33179c32188f2854b0a9414146298c524e4c53e434585d63cec1a2831a83bf0dc40ef87988f4b16845eb479b82423e723c8d50907ae0a7a157c0f3055d1e0e754956b1146507c560477d839649ec4b298148e5b055c17383af12965aba357c2d901611ab620180328cdf09143be426d82825532004c00904d91656004859484eb002413a432180120c8232fc009116d11ce00484728ca7002476e462380121e6a308c0091c0d182e0048db08c1300246d94607801236ba2fdc00918f9029600480a48bd3002466745ab801260ca2d1c0091511043e004810e813f002404f4061801201822ccc0091e71157e00493ec8a3f002494a440180121002288c00919f9143e0048d888a0700244e444ff801232ea020c00900810d4e004835289f70024bc144f380122742127c009049d12fe0048cfa895f002468e449380123452248c0090d59113e0048d0a88730024684441d8012341a1fac0090f610ed60048490872b0024c41438f801212ba1c1c00919e10df60048cee868f0024b8e428b80120a2a170c00919d90b760048cea853f0024673425980123392107c00919c502260048ce080f7002412c40738012336a038c00909e501be00488b080db002466940558012113a029c00905b900ce004803280a3002404440258cd637ba011c1851c890086334820e80373dfc87b84c52205003632187e0801300941c78009071226fc4d786450cd200840008ed70046263a004c00d003613a40128009071e01bc03889bf12ea26bc4c786450cd2008400086cd126e008c1da942924221a9c17983bd06fa4abc385804fa5ee236a011c6cd2d4e152c475400d804a0e3c39a806f00da014c02780710eca26fc4db89af0d6a1914361866900020e1c49b800d05c20ed4058946718ca0ef415a400d871e19a44ba80092852484417983bd12b2172c1b088db30a2013c006805300a240147ce90e5012a063401140258036002404b802512ea0e5400d949b00f6002404b802500aa3a1c1de838f136e24dc4849917135d015602a838e804b00940399849039e12da03dc0970ec201ea0acd2370e6d04d625e84be80ab25644ba8497136d008e0ac965c801304d420e8151071e267400485251322008c4df85190a3a2654475898702ce25d41e4880b295e0a7a011c0090a4a0e3c09a81510e6a0e54a4d89371212008c1a389748047015417383ad048648c41cc891f267e237c9989235135647f44ac4009883a04d44ce8383137e00244ca85172fae261a004c023072a01c4a4d81e7001201b403988a727324aaa1c1c5190a3a2654af48986826b05441c7898f026a265421c89ae826b04d4004806d00e657a424c4135870626fc2928135135e19141c786690e6a24dc35e898f0d9a5a9c76b81670ab50e0e00483830ae61cba1c1c151071e00241c1857f0ec2263c4d78395126e0fd44ca8439928211344c543f5871e1b344db815100aa059c47583f512ea152c24b82e719e625648fe891e883b23ac20e800900de01b4bca841d0a4a0e3c39a8055009e014421c816716460f7c1de83e123fa124c4ce89ab0cde23743bc856709f3134cb1a4493809e014420e8493001110e620e84390012013c02884938ae6271a21cc38f0e6a155a20ec04f00a223ac3d0838f001201bc03681b70afe10748f9438f93860e3c004801b0afe15cc3af99d707eb01c40398609009e01444d788eb100618c21dac3b312110e3e00d89c3071e01b403883f505be0ed4ceb800900a6013c4d589af12b223ac48f81f508724bd44c58c65019a396a21cc06d00e612621fac3d709250e3e09a8383071e3b5c46199d7137e26ac47589af12ea247c4c5858f07ea1914a8d899487eb013c028854f31cd0e3e1c180091dae01c4037837d009e01441c7896b12c2238c0078dd10aea34421c7c05300a23eb4875832922910e0e004806d00e61cc424c407b80aa014c012807100e64d249ff8cad0c4e120c633401b801201b4039849c8013006c03d800881430004205948f1bb101ee02a804f13161acc21c91cf11d6263c1c184c50ae24772004c0091319008635e8001126d007e9c088da8013006c00488eb13220e0a004d9d700e201cc0508609071e007c00488fd11e223dc2f083f4801313ec27c807b0011007e27d807b00aa013c35988fb12fa675c51680550042007c2a789fd142605a42098157201d0e3e27d807b33ae008400f800f145a13fc2a7857113fa23ec0b48413071d13fe27c84fb8042007c011802513ca003cceb89e3004a008c00f802113ca02844f585e100e201cc30489d707eb0154029805123aa) (ReplayFast.packedGroup 6 0x7cc6a2820b2c9200a46998065044235543298d60820335e40058cff027a33a408180eb197a01242c88593011a1dcc3c780b31a421be4b97405d801633fc6748103027a01240758cbd011a03846bc805d01660402083c01d1aea0f9cba84101b4d23482075c01d1aea35e4b0480eb003a35d46bc800b19fe15b46bf84c9020103ae6748d79001633fc075857b1a4202cca8740eb9af20074b048d7480c7343c0058cff0092015c2c98107007216444508095199a022cbae405d8b261644a0b404b803a35d40058cff098a017200ec04b1afa16342c8801d037d012e00e85910b1a0fdc6bc844100c634840a680fd00a20854674842f084e012c6c08d770f9a188c4f387c31ac2074c69940639af2002c67f8ce9020600742c8858d016603ac2ae970100c60fda059c00b016633fa075cd79088203ac6b0814f09ea1c046c140eb99d200740058cff0b2216341fb8907274210bc6bb8323065236049358d44816705e40c08d0f2df23332032cca9044a0864113821f1ac235146c08d332efe06f42e3831700a64af2025c00b19fe163c216842f084e35f46bc8d811aee053407e811b0c46279c6a28d61130634ca00ec8270f4e002c67f97a319d1002e005956d1a42002c00e8d7d2e1e05c200ec00b19d200746ba842d00ca209c3d39729016500766bc801d1afa002ca62401d887600746aa800b00ae045c690804b027a33a40a281471ac203ac080d7f11aed03ae11280eb009a10a498c87a3025e0404bf74145801601449af80f902d904f601c8ce881bf0f9c2e196052efa17240e193df0c7d012e10a808300fe045c690843b003a355400585930b224d7c0948d0f004e040467480df007235842888cd11b023514218804b01b2069466680950edd045e21d801d1aaa002c02b85930b220514506801101fa085468794a9004e0404674803901be35842888cd11b023514218804b01b23334072809525b9037e67480270b1e163406f8d81046e046c6998d4506161f04146829701ae333206fcce91a1e04f444380998f3e3dc200ecd79087600746b080991a42051450682dd042a08cc6c08d3301be35f409e88870f86074c67440df828a002c65481292e863c7c6c140999af2002c674809908b611d465e894d01674b9c68740999af203fc6ab401d8472007202ed6ff1aed002e04c8d450016051c02e821d043236046aa82dd1af1007621d80ff00390176005805d046a0c8c2c9858f013235140fd87cb0f7233a408b8d75067e35cc6bc843b141a007469080f901e632f466681873491017619185930b1e02646a281fb0f9a1f0c08b8d750016051c02e8d7d0b1a34cc0e8825b016610c46bc8d8105ba08f46aa863904ce32f2059c3230b26163c04c8d4503f61f343e1858d1a660744005833b063e1f5444587d319d200e408b8d75028e012c02b878101be14446c085f50be61b9416598d31aa9002e04c8d4500ba35f419185930b1e358410d81fb0f9a207c00583451ae9002e6b080991a8a086c19185930b1e07ec3e687c319d2074c699952100ba35f43ea888b027a36043cf878d00ae4dac7d0825b00625c9c22d80c3022a32f400580b283a7164c2c6830b03a50d162c8858d037f10b41fb4099868635841a7834900ba35f41918ce92a4202643ff8887022e35d409e8d8132ce2444699413d8b1e16343748229086217d208bc05d330d02666748d61195216343cf87c3022e34cc0de92bd00a633a46be8f711a1e6aec04c817680cb16442c683f680bb33a41918ca90b26163c02e8d210f6e12c47988d612a420194a8a830b1a6604f40fd83f91a8a659c6c0413d8f9a1e7cb94971f1a1d0196654821b037d01760a48ca9068a33a419180571952164c2c6813d1b0213cc6aa8425104e01746ba84b100ca3cc46998ecd1ac20c2c0e999cf24a910962128ce8827b04f467483f91aea017441384258f4e1094d5d8d0e884b015cad743f9864632a42c9858f09623cc46b0822903f606fe6a28349069e4af209ecce900ae1f343cf9abb2b5e343a032c43d09e63e849b58237006206fc27d8c9f2e4d01762c8858d07ee0fe4212845b1af215ecb96405780ae348409c8ce880af33a40988cff027a35f4a62805719fe04c467440578646017402b80650b2616442c788f7199a5a8408081091a1e33a404a813b0ee235843e6834303f6351247bc0ef2f125a8247aca7114de146453d48f3a2f23e7c0cd8e7e91e334dc0be81871c5d23b60008b3691d719a43358be891c71cc42058097133e1daa34fc2452cf1099613281210a92104c34f443382424b9c2198ebf060e3aea470c3c914a91a3e1e2844d0a86055ca8d869b0d1e1a5434e988c916f0f2439c48b19bae218c44f89b291571c4c2268f7c914f1da41a548a1802a5bba448c53f33f121ee0c48e8290ef025cb1a487393622136a6295e6907f12ac17d92bc907744443a59114906b6a1c41a481b84ae058c1d3480bb2460f2456e47e990161fa441d875b1765202e405881b17520a445d3483b90762ed240dc81b175520ee5d38bb114c6202c0008ba916661af4c20481b8fd21d743af881a906b382c51284990296162a410d839022205c240bc4b52cc212ea3f4c80b102e1fa45d781ff0cfe1b5ca0788c30e32116c2a984e92a1a17e44d885f700c2298c2c5849901e60de4402840d09751fa65d3867f102e))) (q (ReplayFast.packedGroup 6 0x1ef41dd915b1f3613145ec40eda9564be412582812d061ebca4d8c9f31ba06c40de83a90ea202bc3b681772d6215fc0b396491d9e00c408a842301da07065e38a69178a366c7168b37121e3bcc5e740ed8c021db46cd8e2522c600ee7108ae50a3600ea008c01102ed02be3d798dd05021d44057871d2d06092c64f81b1037a3cfc3af80ed02ed06fe7928fcf23b23b9c8e540eda48e140c70540af8f5e1d443af824b05025a0ca4d8c9f31ba06c40de83a925f2592438e817700225ac46d0979d02ce03b43a8875f02321c2c784800f015e11bc5e840af952a02ba076c0ed1481046637e8119097506f6358839f03820bec17695bd2e565af40418237037a5e740b941bd82521d4497c875f02e615f42bf84b3054e55ac0de8e41077629aa0dec1732ad615fc3af8d9b0a1506c6c7c9494835705049b241a58862212a0bfc2e1019105e614f8f2082db1d8c00e414585da52ac06a9779296e160a09ed4010816196497e8481088657c209cd6bf022904de44d868682634cd44099510824f490446292ef0dd5047616282c72631046e36b8704822f560c00e41158bae5dc42e8410b94de2e0c0908bea820f43bc88d82971d1d041617482450ce607d49db936d0ff622140c6877a820716743be41018c2e2fca075c67b0389039e08e845881c30c8c60a40df8e3a381205ec0c30bd1011e043804681671adc97440ad8e3e02f204cc6a50f21025638e883e811b0fd413a407985ee00b4084835480d3218c18040638e26377a02dc0550a1d015e27684ef00a1012e1928c76807f004401f404788125dcc2da403f874a0beca544039833a067c70d401d803a02cc02e919700723eb401f84c5230e37448c885751ce500fe00e80391f5a00fc4af8e8901c2063403c8de6807f01748cb80391f5a3dd4788401da322007401c8fad1e22040c098803f012a41b201fc0470aba00fc7399186807f0074023855d00ba465c01c8fad1e22040c0988049085213143c2803f01fa012c8bf805d232e00e47d684c508523c4408181311096584c056845b0bda64d48d0403f9e2200e47d6803f2a1d012e21d804a803b011c02b9187003a4642025c2150096052c028401d80ba465c01c8fad0aba565448e8de70876110c00e4057808e15748c884351239011e02b805d232e00e47d68f11020604c46c29385022a543c21684310852011c3ce919122fe46848c396050f52170c093832301be43ac195832922f645241578623007d015e02e919700723eb47888103026201242629187022a1e8c02d96fb00ad016e01c8fad1e22040c09881150f4e214c02e9197098a461c6e8806909ca1b94046906d00b64524c7f821b11a243aa02dc05b2342089c031408d80723eb478881032e02068c01c8fad007e05e40c1900722f60234a0f405d80ba464204ac03f2ea9017602e9a6902e1017604a805d01fa2d5a02ecf1120da0174b7c8039007e3eb408181312ea902568cf80391f5a02648c384c9012902662208ee8812b3c4401c8fad2a1e5be4c73408db54a0ac404680b080f305ac8034057adfe45fa01cc03900f2015c04c80e70b120252073c09900f200e42c2809900f212ecb04817681670174836409980f241b402e80e700ae02640d58f110f761e7c03c906d2e5202ca04cc079013241b2073c07920da00e48cf817f01675c7c803409982723c4204ac07920da00e48cf8a71145263c40bf88a3200e230c973405780f241b401c8057233d01e603c82d0811b08648754079b4d2464201cc03900f23b848c840798aea4642032c3430259018e88b91910aea561a02dc623232100e6836803913da01948cb4039811a461c04c906d00724a4c80380792aee45ec02e9197028206ac3dc879530fe3a2404a8415144e5c94146911721d608e41a19691139d00e60469187007234ec8c84039811a461c059919700c641b402e805b007102ce0469187013310dcae2961e811b41b46c2808d02925c7c803809902fa587ca62971122f6042c1a692bc81330234b8f90071e220414836805d2e0102368cb842920da0504026805d1e2200e4949900700f206ac04c87ba80f305f4abb917a80733c4401c919680974524110804a807341b401c814126f645248368141036209ec351404b809642f202ec0e701c601746f340658aca466a031c0472ef6464200ec137098a45fc8d0842b006e01240319117003a241cb64881d104e20a450e85b90b761794875806500d5007602491a122fe131409b8063222e134c1f2842b006e01e4414884909c663fc2f6877501ce0074836407980c6445c2158037143a16e42dd85dd0bbe43acaa68065adfa03847444063885600dc07482270efe1dd4aa6881f1052241c2ee8a1c803b04dc8bf95870aba0074bc0405dab2a3a2202bc5612335012e8a48d850436089411490eb222e4684cb396390b89011e214842d230e0f9c8bf401d88c2466a005cd7919d200740598d21001632f40b58062801733a46bc801d0166348407e800b19fe040c09e804900ae164c2c888a10116023406c8ccc803b002c67f8ce9020600746be804b00f21eac0058cff356233a200ec01d01d605da00ec047199a00746ba8d79087615ec48e40478b22164c0058cff19d2040c09e804901d632f404687710f561e5c3b781071aee35e402b805d020222ecb798a2108220c8c1468047042a) (q (ReplayFast.packedGroup 6 0x1b642ea43019caa2e2a138c14f0e060e320c0c6ff2e8902d605a8fcf163e06046928ea48157090c1d68dd7060221e40a887dd02ea02ac138430b94ce03345dc430185ce375c12183ad323d0bde3ed939d0b1a090c1d692192a664f64138868108be657a16ec9cd11b64cc2168c3ad0016657a165d21d15a1082636e871907b20824aea982b1062626c783812a858f039476142b19e9a2fda157c39d04410aa61769a1483d307a4b7342a79b86398c14a8e6e852715e404d822083270dc41b9805082bb064c0ae4065828e0192143c403017200ca136d4bf1621088653b821994d629b41108a71048e29bc294866b089a086426987130946003c53e88090ece1b3491299ab1282236c46c8a7b0a2e20f44218a6910024c3c00088e3082e293c70b8a72844308641238a6f012e13a4536800f14f21b1c53e82930fc666f210cc24714de0a1c53d8645043209b4462822114fa26944238a690002293c90e962d147a1654531422184da226c10c822114f20a1c53d86452a1a1764c4f8a6a84db29b4143822114f20864136824714de29ec28d8a690002293c35e8ddb10de481438984a3324e29f4a8686d71ada1d7c2ec8a6b240229d433d947726960454539833d0b1a5a5c52b426da5de091c5378a6d268a29aa10cc221050e29ec1238a6f11d2239453888f50432233446288cf107a2234977877914d61914226866b0a5223e4c3093450916121c2b38569044e0394215826c8433091c47a821914f508861438a7b048e0a4c46688c5111a0a9c1548a7111ea29ac35a824714de20dc47c8e7b081e176411042a980020aa453182870526231453d86b5048e29bc3898a4f1a4e0b9c53684a30d8e002c3c342a9850e0004154824714de372430d42a98002293c1438293119a4e742ca8a3d1bae5234539429394f61ad4322824714de68a49d3872314d223d40008d270b2a35c2143c293050e29e40008a4f293628f44388dd70a090a7e2f0997485270a1c53c829314e20a7c153ca7d0d86091c5379205337a29aa14fc75d0e5d0a4e1438a79048e29bcbeb8a69052229b2143d7d7050e29c46f68761102d0a2e36c950a850f29b41238a6f14d2503442e88dd3352331c53e4277801e12d2123c17f05de29da110d8d914e905fe1108a7b02fe29c43b482472c5209cc534424782fe29dc0008a7714e2088453d864514fa19a452780c90d7a2524536417f894e091c53b82210eca0074000817e8443129c110862d048f13a425a4221894e088453487310ed6025c25a422194ee29f453c88a914c629ac33487110c8e1124a4d8a3d0486186453993ff10ee1daa10cc9770002293a10ac49523ad07ee17284e083e75aec76741d3ab2a0ad20ded1111f060cac86b41b1848e0a1c31582a8829742e4859830d2289046612581c307520294c0381bd01ea0464369924709d24bea08cc1192f92070cb0d824b07520bec05280b905e6601c3539855029608543a892fb34d2148caca89a50d662b948b8414b8386092c1d480a501ea052c65992fa82971a9c6f084e928f5046612581c307520bccc0380a5029608540fd80a50386092c1d482fb042a0bcc0f99807029652a43539855044204640d886330ea2173c92281d2836308840f980a50386586c12583a905f602e410a8119300e6154179871d0d4e052c10c803329521ac413b93c9250a0d1c2ea81e10362074e4d2801d03a602c213dce2107762f6a110c1c3043f092c97d83a8842b070c12583a9042a08660a692fa842b092c0e183a9014a03d40db857d25f5052e0a58d4e83f7378408c8dbc83e7029412581c30752586c17d80b90a45070e0b580a4837f390457285431c4106f607480a4823308dc14540e982d64842052d8b30496526c64f80af014a03a44d29a5509d2088c8f940e984965a0c14081192e560ea40b383a32f4203a405286e5015e327c25d82a7134a06fa08cd4ab049606f40528281193e1ebcb41927b038608dc08c41c3ac6212d20dec1bd01d216020dec0a5015e526c3b488b281d3092c64f817701fa0a4a052c1bd29560a04b41927b049602bc143949b0f5e1d940748cdf046e670cc4d9a632f1602942c081b681d302bc125949b0eca02c400e81bd05025a0c93d8dbb03861a9c1d4825b01d2059c97389a503a73ccc7f0917116d64412074c3230dc203a20e1c1bd015e526c3d796830502096ca55927b3406180486a81d306461d94074cd9b016245cc6fe8f35038603a409d95b90ffe0da20e9d68305021ebc0de94ab24f6680c30080af0396526c0e981f3168e1d948b9916f1d7a06ec60a86690d6a19320f9c765038645ca0e9c2812d061ebc0de94ab24f6680c6cd41c3803a0c2479a40a58b0a02920dec24b2d060a04b9583a3214a02bc64f949b0f5e1c743b281bd03861a941a08f7b2ef252dc1c2858523fe13740e2c0011819070e125972b0746680c19e81c4837b02bc125968305025cac1d190a50e3a06f40bb814b03860e1a0e2c71d06fe070e2818f1c837b0d0437140af84965a0c05786a70d4a1b5c36e83a902ce12d40d8c00f01db366c5f98be314ee30044418c1e815f1ebc3a8949b015e1db4c6e8177036603b4852838481db4be412582812d061ebca4d8c9f31ba06c40de83a90ea202bc3b681772d6215fc2be801102ce5924a5580ed010e08dcc4784211b36389471681c10076) (ReplayFast.packedGroup 6 0x16342f389f5040f00045994025ab922ec40128bae8143057c36482210e1e051c008875f0a4a15cc2bb874b0e861d1c2a7820717622ea45d28ba70c8a19ac09093fd09462e8c02c8001175e0dfc599836105ca095408980a1066207c408a880502e102860008b330fee1fcc4468cc32c9a02845d6425585ca0d8436486b50e1e3d4c6b294fa840f153c110815f028e0f041038c0102160704127c3930fe63d4a103c2e90782057c36486b50e1e055c0f481bf8946225c0df41e982be1ad4008875d17e619140f48892837f2244251992c82bf1d7c0088bb30eba30b40a38b8d184e08840af82ef1805057e1748c270c8a0f040ab8001103251645a34147844200443af8147184e65ec5d88bf30d6a1b1c0af8c0102ae14fc0df8b010cfe0f64c3c856f17c6200c22680ed183e5abc1278670837f057c600984117a2055c1e28a1905ce2d1478984ab02862b541d888af26760d7a0afc6df0e32153c2538d3930f23d045e88b01168a1944c8141478dbe1c640a3854f301e240c25392b5014e107495e414782be1d7c3ae80110c8a08841038147037e2ea4c8181c180022cf20dfc66d0c8a1c3c00782210e3206fc5d38ba50d8e208c25193fd089a07045d1867b00022ccca468bad0bce5fcc0348255158a227c11f866101861a1431f82c10fd509562c680690c4906fe32299030d1e06fa0a3cc03028e2eca103c6450e1e003c110820718062fd45818bb317ca14fc33f83d9100619ac2268c211122163c42d8895047e3832103c00f0442081c40181c0840f2bd45788af715f21134448800110ba081c57341c1844207045d78bf117c22ffc2268891000221745a18207919e5e9a0e0c6450cce17840128beb17b6378cca940258bc22a040e08bd9004a07a60008d8a8383163c32282211106128c5d28dcb037f000459c415f801e08843ae875f185a057c58298790a9e200c61185e10b51057e3ae8bf700221d7c616822100021b1c5da8b4901960b9c35c8a191809050e0ef98850285051e3478be48287198406183b50f8e16aa032ca45089e2ac202cc8830bb25004415403b8c6a08acb7e8284802300ec17980111dfa083c1d1403b80b20044032803b044261fc001403b82861d7c3ae8011007614942b7854f028e05447208c151d7a2b94710844d04d65abc42e88cf02be2d1c35e89a90766610456b85951d81057e710826b1d7a4ff4760816302be12ecb5d83ff0065050e0328059007600443af81bf2606305400781432bce54220a1ce41182a003c2c196f92b92579c97d8759292a189c16c81430c6e36746d485b0837f00ec0a3c35d2955050e0df8db7020f0a9c08340658022537a02cc0110aee15f4af392fb29821d6201dc059007601943af82a880cb01642bb9834807701642bb983500b255b402c875f06fe00442bb857d0afe019497f88c70286484401d4143a5fe55aa032c06525f25ac2032d5c92d764be41098065335e039c1dd8c4d172e437c5424065b35e039c1dd8b0e80b3050c0a3806500b20884bf381090382092ca5797e502524de46a941c18286058c0a3822100ca0164bf38109306a05dc9bc85832b8e12ea0a3c57300ca0164008814704410606aab9548828f41648a581871ced050e03280590022088469b88f11ffa05ec73a406580b200440a188a3283e01920a1c14325f1039e0738c931f3213047c9414380b2050ca09807d2a9215cc00882210c0a41620a1c0590022554caaa957d00cb088470c8ffd1f22414a02cc0590ebe0dfcb6d82f300ca036ca09955280cb01643af81c1264a050c3a3837f05e6004495381e9342e081c0328b31044101960a380650302623a103c75f06fe1b7c38c893f06a907a602c875f0022050c3a3856f06fe0bcc36f96d9243608bc25d9909040e1b7c38c96ff289e63642d38f2b1dfa04441f5803283831d7c02c837f05e60044a4a41438ebe0164c1a837e80b348bc176801100b24924107927480b3004402c81430ebe36740f487431e42043493a94850c5e09540e041e9a90a49d4317863504aa5ab40e0c15f05da52ac0bb985b1bfe08d458897c7080207a20a1c0112abd0166a748011802205c42be80110a3d00ee16c91091c7e1ed4080853f200239e40c68f9880230f5c1ea874b0ebe05440b3839f002215fc2be816b03665ac4d0a82210076016460a8e21028611f40df8491080a5bfca2787be82871d7c3ae8ebd103236dc3368ec10a3661046e98241159501663af837f0eba016423e96ff077645845ec853f17b5016602c96ff097501661bf827b07762ce45ec8bc517ce2f9435c984080770f543af839f002268541bf83d72d6206d40b5857f02ce1d243a5875d03860234aeb82a305be08ec1199881254a108413d81c11b36389401d851b22d9004611087190e960f541eb83250e92058c1d0831700220b640b3875d0f42107c71f805927c6146c629405987ae0c5c0b387190e961d241ea81630742004416c875f064a107c71f81010a7e157402c814506b205da02cc05905b2107c003837f2fce30546db822515ca00143fc82c331ca03340a1890509b24dec72743259ab605da008c0112e1e2c342c1431782ce0f5c1ea8749011a13fc18b40a59ab636fc05243178e961d743af83252e1e05dc6ad831704410c963ae875f0b0603dc11081f7062f0dfc3d097e71c423af428d8ec0861b))))) (q (q (q (ReplayFast.packedGroup 6 0xd6435c949b15aa0aec600871317e61b1c251837317620b9c0ab8243075a0e6430f831710190dcebdc97d70e66305c5e8862f0b1a5f94c7582e517150aee00a949b15aa22a45d883ad04860b9c1ac8be3094e088435c82ff0e2e2fcc26a86c7070e1b7c2498373257a05440b28b01083a0aec5e883ff09710e1e1d6824305ce1b9417f8b8b182a0f04c9f88d3182e1bc44064373894e1b9400a87170dbe124c95e815102ca107417a8399101a21d49ae85d92baa366c201897086d300543b593fe86b31b941a7c01531e90d3600a931c81570d345fe81cd180602ac7108b830d92278460040ab97fa300c0558c01069e22c457c434fb3763002055c64f01563004a998863113e627c5ed40ab8bb21774055434da9362b32089c71302250d2608a83ef0bad0d1e3da80b0826f19ac4558136868b0f24110434382ae088200ac0150e5d0bde6038bfd167a2ea45668c011792648c17b880e8683531436d8f3a867719a47a5868285571534470429f810e01fc24c41a985b238fc05841558d2e4bbc28341538d9a151c01040ababaa2ffa00ac87706760aac0d480090ec20054a4d80ab185e2b6cca48bf90d8e301c25187131696179c034889f1366346c58340ab86760aac3b080ab17ea526c5658b3b0cd2054cbdc8bee82a71ae43f740ab855619a443b949b06761d840558b3d18061ae4bdc99bb17fa6a5c32640ab8352005404b815105560cec3b0805f128211340a980ab17c9054ebeb8b3681570aac0d48015012e054402f86691012236425186cd0e2201a4bdc97d71799025e1799848802b02acbeb8ba329362b1443b8ba908960aac323876117660cec5998009176e1b0c0d482210a8a64ac46d939d111a375c5d68657002a1a747258af1053e522c5d7401590ee02ac5d4822100122edc15597d717460cec59987110ec22ecc35c8545325623645d3805f02aa054c25180970d8625bc4b984a526e6164c00a87a30ab6368c7b88cf481571d8400482ab067621dca4d87330cae0d0c0558b4718062b5c1d6833e81570aac3b080090676526c3998657068619a432087152fae21dc0558b3716822afc59e8d310b1a090c225920b0b9502ae3b0800905560ceca4d87330cae0d0c05588b50f320d0411040abb22e02acce04343985e2d2c56d80ab18390316062846e86831b0c957990d07922e9219dc001055706a40048761184e30ac36182ab1762526c19d82eb0e665ee43208c1704420f245f9854b2aa250e46cd86e11eed0cfe948822086772d14110949b15aa0aac5d8800918560f24c91933f11be66c45f142ab801230ac3b08c270d8606a41918221293622a4bdc8ad51d1a300460b99250482163432788db13f22f8a0d4c0090ec245bc155833b0352309c5f9833f26865edcbeb83bd17a205445f988a91802313c22588572aa10cfe5a2822134560f3ca9881211cda23620d4d7b90ec206a41bf833b055600248b7834311b20d0460c81bb16822fbc19f87110a7a128c4f98d6b0ae6359a1a1c0090ec245bc19d8ec9255e0f3c110434183520cec15580090ec245bc76488a911b6223446b86430e220d042f3997486832d1c5fa8c030946330a0d4c2ab0ec20024764916f29364d0cbdb82ed2f725f5c0d48151077a4abc1a08b6917a62fd402f88a918050d060a88bef179a017c19fc8a917f90cee155876100123b248b78b8b171a0cec004876122de2e2c3348b81171a0aac3888ec9165a5ee45c388a917062024251806911b10ceea4d97b705da5ee40d483bd111e2e1a198cfb50ae63ec2155d7b900121d848b782ab17662e3460c8c270786687c2c6866911b6235c90f83310676526c56b433b8942657c664844709fa0544b60433180121d848b782ab1766309c5c69a1f11b2306417487111d9232e40008b46855700243b0916f16160cc411082ab2c4d0cc65d686a1170d01de03b912c840b1b6c102432b8eca00243b642cd8792055c1cd401f87a2007c1664325ad1a162a18bc6c70946624444842a7825a04bc041802f005a082c08a42858a9e31ba13dc8632a65093e24d9a2683fb07c42e041e98cfe540c00c41bf80a610e20afc24905ea07f20a3c00917ad01d639387290d221a4c30a80750731032e30086dd3405028608080b0804b11b425d40118fd22bc2004c15f028e00443ae800932f600045da8b8f04421c543648b4901961ae4602811317ed00260af8147002208840048b7717162e04012854f16fe2e0c226889110ba000446797a7165900965c08221004a000459640258d8e19145bb86b50e1e3d8cbd382e7119a231444080251706240c0a88b7f1126654c1de95c91711009697784a3112218743c340098442057c0a380110eba028401283c105d200240df8beb02ae07a20dfc15f04421d7400881470142009400482e90782240c0a881e880131d74008814702be0284012822107821b2435a870f0242093c0048d3904aa044e17483c1037d00260af875d0022051c050802504420f04090824f03ee0024053c8ed17a100260af83c10242093c17486b500221d7438c86512806044c3a28255301e240c25392b502a2029c00480c91125044e7da8549022509560e08c0082272f6c1778be2804b08840128ba9120634e49738ba3174a2e9c3f4854902420f6c0898fb4804b2ec401283db0fd22e8c0078ba7094612ec387840b175a) (ReplayFast.packedGroup 6 0x39c6638b3b168a16cc5a340e781ce29320fbc133171507be6b78bf881cf039c0f1c007169505261e78007165903be0a4834081cf0f2459940c5974a2bd41df8b7e81471b6c38d809f948e49ca04bc1d9283e30fa006cbfd11522eb2003c007198e028cbdc800d094e2b8a006d7d72f720034388801504420314073854501de2f2c604809f17562fb436684a300be649c0a888d9012e24545c2409f83c65ee40068221013e648a077c221001a039c2a280c50cd2078c40580ef1746112c28b9441174d03be00680c50442039c2a2866903c61924bdc80a305fe03bc46d88d71066223496481ef0896145ca05997708d21a6c12f87f083df003415e800681df1514a4d930725ca4cbc34b8695077a5aec0f680ef02172df468d8f5081df19a432487110896145c417826904c622343f890bb04ba65da073c0c52f72003400a822129360bfc5fd8bc905ee14e407388db25ca4cbc5c18d1b1ead039e0038015044200345fd853903c65ee45fe80e717fe1b64a4d9a970cd2028c17f8717111a65dcd218d1b03fe26c408581ef1ed9031660081e32f72003400a82210146001ca4d82ff0a8a303460b8bd1039a145c07790d103da07bc018802900fe103424f80c483c70034a4d8161159a2b54a4d8015159e19a4beb8ac70896145ca208aca82c3028c307414b980222a45d8400daf72005400382211826003454e8c0729362b6c05182ff183a073407797d717ae145c8ef90d103c6127a077c08709da03bc0f790cd205e1594868400d8146001c17f88a9094e003457140e78d9649c49dc93068157107479740a3802a156204fc669293602ac00a880d267e237c91f87b113362b3c604821104f5003632b93492936005438b8b5b094e05940b0809f2c6a1eb437986fd0fa24aaa003d49b01562b5c00383ad0486309c324800d0396028c13787dd114a61845f240a385fe526c00696bf015609b40738c1903ee4ffc3a3874b0cae1c5c051400da93602ac56b80e71832309c324800704860eb400692ab0bb208845f28e6b11a5039e05580e718061afc2c6949b15ae001c1d6800d04420bc45fa40e7a93602ac56b800704860eb4006822111a6203425380e6800f0bfc006832306fe09b4a4d80ab15ae2ecc45497b9180630640e68209044a001c0a58eee800f02ac17f93552842001a112c0ab176622a460182092f7209b4a4d82ff044a5afcb32938f311e366c89d422581562ecc4548c030412526c56b97b91832073485480152fae4ccc8624209802a0822006c26d01562e340068bb32f6a5f92006d7b90019028e1608007056a0adc9d2807f01450036055949b15ae3064327800d0bb254cc431889f184e627c5f2400da93602ac56b8c19171a0894a9987d910c6227c61380072baa00346104225a93602ac56b8c19171a26d4108964f1b36575458183c5044108460e6864f0d7e090c1d682e7101e20349ce87db0fda48649ec99e111ce0c4c2178225042109b6055826d05a60da460c80ab171a08846108c2f03ee1494a4d8ad705760b9c1d683c91b726474c608b028577005405581f705762eca169c221015630bc0fb852529362b5c1e7888911ae487cc91834d176509b60558015185e07dc292949b15ae09b415dc8a90aad09b61108bb30fca2a34c9141f7802a02ac13682bb185e309c1bd8c0317ea068c607885503ed0aee00a873531e909b630782210156300c13682bb17660054607949b31ea1cbc97c82d9000e0c7461342bb802a02ac607852d29362b5c1d6919884db00540558209981e145c0fbd7d717a5073e91194010816277c25d4139a44662a409c40e790c62e7a055c359002a02ac606800f01ce005478740ef802a674a073c6e5002a02ac17f97d704125e74a4d944501ce61e45b88da10e2e07dc10a8957001e4bec1ab96bf13a9039e17f86e501565f5c1048015001e3abc25a84bb0952039c0db8085039d039e00a84bb0e2e07dc6d0895701de5bfc07383bb1895085600795e683ef07dc36f8f3684131b941bd8717042a0824aad86df1041082600a8a710e2e082210ac7330cae003ca4d84b502ee12ec254826c84130dfc757887305a502aebeb821501560aec1ac86e50d720c5ca4d8acb2f722fbc2f381cd2c8219345f8866d04122bda18bc0ab05760d6400786e504421ae417f80150e2e135436385330dde22fc3bc856b062e068cb6c96db093e4774436874b127e335c15c4317892a457210ac0ab05760d6400786e504421ae417f871706fe5f5c10a84d50d8e14cc8b386ef22d622fc3a1874b0ef226c48a68f97030615aa10ac00f2c6a00541b9849522bd02ae15d83590e2e02ac43997d729360d8400a8ac30c920bfc372826b0d8e135400786b91d260a447108ae5115251a4335844916ee1254b7f871505ce090c6c98fcb238e131c3c440abafae0c5ca4d835d0dca0aec1108359002a02ac10a84d50dd22f1c5f58acb071a0e1c9ff91e3332e47d21c6c52d0dbe1c5c0d18f370ad224bc4358869174e1a2c964921f0f9d0e1e00a8bc717d6112ca4d8acb070e61e476f86170d510e1e36f80150e2e1d2c78384952116469c0be8187241e404475186f71a3666ca10ac2bb06b2003c00a821481570c5ca4d82bb06e6135436380ab158e5ee47bc8bcc81570c5c37282ff0a2e5ee40554373978e145c5f5431785760bbc1ac42bb8442)) (q (ReplayFast.packedGroup 6 0x2496f82a907aa0bcc25242a984ee002496f82a90936162c9fc8399091e04bc1d5449b801209dc96f956b2ada0eae190800733da0f1a154c00f05a909de36f80270012034c3a683d704ee1614a62858704423d0c067427787561b7cab680270012126c36b86a5055209dc1ddc37f171630543cd43ab81a61b7cab6874d004e002424d86d705520dfc7208f9d22e2130c8b2857b22d50dae5c58b01183e07d45f141979dee0572069c19701a50c6660f8be30b823002069c0d3004e002436f92e7283e08840ec83190ae2579a18cc027001253da0cbc6a72841034e01380090dbe1a9caa9836b0442012e0ae956d146d009e0138a71004e126c36f86dd170a302c02583d715f607d45ee404b8dba009c60586df170a126c35394210746537c1d58afa804f009c36f804b09361b5c069849b0dbe1a9c0cb853328420c648f7874d23620e94a6f8fd90306066484b96b11d590c6635394210dbe1d0c3a291ad074a537c7ea81830332424cb588eaa832f1b7c52b40d389aa2e32036c16700d9012e013800f0dbe2e2a013c49b0dbe1b5c013804b2bce134c06994c52e1652ac18c874526060eec1108121032e3e640a88e210a3228bca118500877714cc2978527150d0c6624d82170441035e195800c80971d0c3a686df0dba1b5c35286a728425aec1d292e70426012c2e984b4804f0eec3a1874d0dbe1a9c18c956d025a04bc973807d004e554c06b815d04410c6624f83bb0e861d3424d86df0dba1b5c353804b248a0c6422b8f9d0242088224fc3bb0e861d3436f86d70d4e0dfca42942107310eee24d86df0dae127c3a283bb095a135410443bb893614cc29783ba895b47bc06994ab08ae45c224fc6d70412126c26a822109361b7c36b8533024212b4ab692e7298a127a256cfd501a652ac22b8f98894b52541cc449f9aa240621d5d97d25c50dae1b5941f0755126e353849b28422bda24dc49b0dae0a34031449b82921b5c5fa86dd17e21b7c5c0849f15ee126c5f9449f8d4e0f5ca4a449b8c8a16fa031c32b00c509962958519122507d60fa867304c9126607d95ec89271c2c1148704855b023415692f4831b407c7f0818d1d69124656f83e488eb1af4b52446f85c203221ccc4170d5d008e0cd802286d70944a4342bd8e12188c382429187320af414882f705ea25ec15d410f83ba043a129c36b04a511b61c7961d2965117e3da854b02010ac638794ea800f001c158416d800e05b222dc007114d11660039a768193001c064409d800e027222bc0071d7911560038d028883001c541443d800e3c0221cc0071a4d10de00395828863001c5b74223800e088a216c00713dd023e003808e8403001c1004427800e2d7a212c00715450fa600383e8883b001c44c4417800e4f8a20ac00718b1104600393cc881b001c9eb432b800e0caa204c0070ec51006003876887ff001c64d43f9800e306a1fac00713710fbe0038ad887d7001c5ea43e7800e26f21f2c007171d0f460038b9a878f001c58243c3800e2c721dfc00718a10eee0038a8e875b001c65143a1800e311a1cdc00718e10e660038c9c871b001c64a4387800e2e721bdc00718450dce0038c7a86d3001c5d04359800e329a1a7c00717690d360038c3c8683001c6304321800e2f9a18ec00715710c5e0038b1685ef001c63f42f5800e31b2178c00716550b760038c3085ab001c61442d3800e2f0215ec00719210aee0038ca48573001c5a442b7800e30d2148c007188509ee0038c3884df001c5ca426d800e2d42134c0071881098e0038c8c84c314dc2998bd884bf0bd41c7425d9192025417c832080db01b4d0b86070756115422b825585f600ca009c71b095a004a114c7012c6908962a88d2c843b001c6084211800e3012104c007185907fe17a98b883c71d5c3aa86333311073e114821d14fd07169fc956b0b1506e6004816704c1056e28c993d119a223441e86450a525a64943869b13f1052e0038ef91861045e00381168293001c5fb40b388920b52050c2031969019e0b19428801b0b640ad4007801a2fcc006800700022cea031c2d901410056822912d0ac644a2006c015001a0714033400d800e003412a80072936005403180b303c62d1400781490e62376c3ad8b4702962d04a00813d2446102c0e797710c665afc68085d6829716cc59c4149800e2cdc1488cc7168d02cebeb80010e5e5ee45e88c2b182e50343ad8859184e210c43a84d50166132c35b935d33d6307a031c73500c65f5c00087a517c6145ccd540638e6a001c59c81b9077a018c599922d069a058cb5d82210c220522031c007002a2ce40dc867529362afc39a800d0aa2149c12183c3078e2cb4573814b0f4a145c32a8da500c5052e003949b157e2ce436685270cba66f446b81ff0c92052a0ffc007167219d4226871329360b741c08b430b1a522c5a041b98d9a128cb3785172fae1682024c04d009213420b0c2332b79052e0038b4480cf00540038b3e801b05846638007002a00340338c0c801b0054beb834f092a0884006860f0e5e17346f88ed303720ae4b9a971f28262432073d1df0e96469a006c00d198e0582006c0e7002a63d4bdc800d094e3c4a006c221002a00341e08b8b17022dfc5c68b870b662e12006c8a909ee00545d58ba5029600345d985b3174d039ebdc8015000e2ce45a08b3f1152) (q (ReplayFast.packedGroup 6 0x3d49a5800f2eca5c2c37d99130ea6129c31985ad0a2606c403c8278836355b4a618b8b14b22ca458d8e3d149501760f080f500ba37dc36b970a80bb5c2c0f0805d051a05349a380b104e203d40d8955f06ea5d8cbb28d631bd23a4400082cf236d06c60f0805d029a4d1c07a81c31a365d8c0d88436838705349a380f503865d9415a41c3829a5d7a0dbc557236903f65f9841317c503d607a80fd0e02017207ec0fd31be07acb6d40fd829a616c0db40f583c205340db80f501f603f40e181eb30b61bec381827f05be0bd400082d485eb495c38c8001044214942698b8b17620bc4a778281182e3c742c686bb0942534c5f942f187622b5216fc2ed1e42638c38c84b10a06166c0588dd518a509fe07e83df04fe245a0f5c3752e15070e0f081c331be03ec05841e183d632ca0e1c2c1128a637c07a96db1c161bec19b833d03c23c5cbfe8d1b1e5e02242aa81c301c1078621b80c90f5e65341f08553281d06fe0f080bf817e02e40df42d38c7a642a15dc5f70235026604c949e855b10048f342a987aa00aa152c55f1ad10436aaa83d302c604341018608854715fc15e429f8656018c26a800c84ff059ca8242798db61c6c2538f411e2e045a023c65b1b2a123c2d7827f008e100c030803302c6621a12cc65b04960be4b5d81db21560a941f141a185da521415683e2814b4be43d080a5034108f6ce4811881cf039c8f1423b897e1c6436b8f2d02e908b628c92c90eee667c1c5421f800209d210ac09d167907ae3809734832b07ac7f78e4d032a42620f5c793155107a657b95551701078e00e8f9f0e963ea20ecc121258d0716b44940483031914099c5e1067504161c988d7075e1a6499d92168203092c32d85ff2536600a070c45b073206a416c80b114be040423a982c81a71a6c34b92d6818f112cd1f408b8a360b846014083a33241a46ad887a80f7113433b8a43338901be29c956e80cb0f5c0154059a57a012e98f816500f500ae004802b1bee034c461871910e6012c5c5813327d23ee2025c009005608546fb402b809600ac02c81e315410166015804b00124d2c02c81e3010631d45908c8f1716104c066974700ca55ac2ba80250389019603285ad0649019674f90871146507c5ef40598056012c0f18c568057012c015804b00124d2c0f4805914962ad45458a9714ce19e42c7844d0a760384209824514a6019441c848680cb113433c871314860e04325806480b300249a5804b03d213dc02c8c69162a2ee41e2815703d6403406383fb2366146c6198181236e0414d388b8b14b201bc04581d883031764a00950d153101660258b0100124d2c02581e90cf203340f58baf17760604441851b0bb22e8c02c950d184d07ae1e281571d22507c80641e9863a0bd417b82f105760b4c22689cb27ee22420e2cbbd15422c8462b83c5090906065788baf06162ee45528bba80df03ec38c86df2aae575c79d806f06a103861d786bd05ce09e2068c3c51761022e0c0817081070384550407982d61eba025c2210012003c0e281e902ba078c02586df269601e40ec802502d25524c7486272aae020c12c81228107002494995492aae02c42c5989901061b7c9a5807931d218d40f181c50e320fec0b4811701864a8c658808b04b6291c0fc8fa114b236ecb3c80d1160507a6004804b31d21b7c0f1934b004a06d40f49abb07f605ac1aa801d03ce0bac21b41e98012003c02586df038a1c6479b8a3680970094004800f038a579c3a98197009606d40b5812303cf07a43d741e38012153c0f141238002045a039c07306565ff2065cb73043901cec1a802508a60f54305407196e2185c21384171c7e5964b66402580125ff4015822104ee002496f80710246009403992e702e1009613b800925be00ac007800900025434cdc8025019620d4a46895082470024ab681b300e6032e00480012a1a2894cdc407385b2018c00680b100020dfcc168b2502420d847ce40718056003c110807304ee002496f81b90496123c2ca812f03ce00740f581b52ad608f414f80710ea6087c11682812d0602c4b2480cb3406048c87f8df516b23ada116c22d2b460b7c151823304760a2432d8d9b1fc645cc88383291c59087e0b5821e853f002413b92df0b2a08f4015800f0b0108f62ba99c7023107ae2c2858b0a4a071414f9899138e0e1439099ff000209ac71093fb1d81079e2ca802b001e09dc00481e70b1605dc6ae95f508861c320f3c277001200ac00781eb25be16540f381b302d60a046b680011a9d07aea1498070755079ece3944d2bd901c6313874f242205ac0f493ce8057088413b8009037200ac03883d505e654ec90d81f106322fca070cc751642315c0fa8c8e80e30024015822104ee4b7c1b58bf2805708f401580090cf654f413b92df2c92623c1f68115046e00c40f581e6805708f4004867b2a7a2e2c13b947525be0a9c110802b258601c40708571036a06cc25d96ff087e6362038ce0b06fe08bc038802481c300246b680e133fd00ae5c5800928ea19ec153988f0bae0454b7f802b301624cc25d80dd273615c4ae980e106b634645f98433168908f6004867b2a7a09dc96f8f2130160454b24922e80e70aa41104025801219ec38c99b92a1a17e47058a25047a20d42fb8ee90366120c0398cf900490eae6f08705144a06cc0b842a984ee) (ReplayFast.packedGroup 6 0x1b940259767092a0544a648335101a1fd4197821b06de3b12009cb4504420b5435e811b0dae30040608323002602b436a871b136203bc0fb8121181a2c04299867f17c604e43f9884129ae07c408a8423183e104c2678fc71f5e1344269874b026904e617482d5243e545ca71851d15aa3c9c5e8411b980205fc5f980c106460f7c5e181210256030419183df02362f0cd1683310d560302095c121064607647dc8efb032d046e0608323178630041ef840102fe046c63c81211f724b9c5ad411b88022fcc07cc5330ab246d2060cc0117e62e2c060817f18562f8c17080f881fb015460b40f98a962ec4a9c8675094e1c6c16a81050e722d1456a85971a7e307c6a385d929de366a078c7e717c5030625382d50dbe3c4c0778c0d048e2d1435e80f106563cbc17182f3176202b40608bd117c613e4cb140c185aa1af498f805502a2305c593864b15aa19bc06040f1894e3c4c5a286df01de303416a88c317c62c040788bd100aa305c325807332062ec2078c2d50a3a1f9c4fd8c271e162ec2077c0090a9e350cb3340e185aa192c61d8055193103067918b0081270f240824057981a00945d8405586a601549119401046e102c02b8a05097613a42758997076a2aca02bd40100aa488c11b840b01de04f43198451140a12ec4cb86fd00ae030423e840701e6024c2a9875101c103be02a80ef0c6604f2077c40b140a04e202ad22303ba500411b840b0cb2514c25d84ab088a015497e848101f201442758d2e81a355544c28398818b17dca2e98451b8e5bfcb5f85b4812f031404b8e85030e45e2062d0651c86067c835409783166462043cd2500774fe456040319ee60a5c70e401b80362f64018800f17e500c600d8bf300361b5c6fb8af700361b5c6fb802b17da086401880cd0f0500c60158d2f1bee08649fc963d012e03bc0ae401b8dae53d4292803b01a2021c09580c500360344a8c808700620c8459c8969044100c600d97fd1749006e068801b0dae37dc01880c4810f034436b8df7010e0314018801a810f034407886d70ea637dc9a5802b01fa021c31984f70a320a441cc80c3027a283cd2d870481fb1b5c6fb8753018a00c401d80f10cca021c07e91a317c622b414d873e810f00ec07e86d71bee031401880d12a32468c06286d70ea637dc9a5802b0062021c05895d9239d021e36b8295023643dc08b81a925522322018d34b2e1a108c2108031010e575c1068a58829b36a4a61870681a3053411080c50076003c9a585ad01a203f48d1403ba69600ec0078c1e807703c436b8df700561c1401d816b016100ee0a7801b2a321b5c3828709018a37dc3a9934b0e3224fc0c98295053206c401d84c51c563dfcd388fd300525f3201dc6271d5a440c6ad822b00763564867826715a506c636b8df70ea64d2c08d8073022d006e36b870901e203146fb934b00561c646628df9032606c40588295003506c6382816b909e126426e414f818a1b5c6fb934b2e1a108c21095eb00621c34c1f95d714b103c6015934b01e2302a08dc627052a0a6487b8e9f1ab600ea078c6d726960b6c01586d701e258d4c8940f18236031436b87530c6653d42928df7269600ac269800f18be104c91391a323aa128c1388445190e4f4c07897a921ee0a846d4411b818a1b5c3a9934b0056176408d841302d6468c0a28707001e1c6436b85d902d6189c0a793bb01e243dc19c822b1e1216dc861859f237503c614a829b016203c474f416ba776108208dc5d918be003c08d412ba8e205aa062c0c50dae37dc095800f29ea14949a587050bb22bfc0b5cf491d024802062c6d71bee0534578812b001e1d4c332934b0e322c4c0b58ae92a320b6c38480c51bf2064ea0e91a282d7003c0a286d10b1e0c5c32286d70e325e9c6e588cd110216f452384bc829b1b5c015806d322505162ec811a82571b5c6fb8b00823361cc57a410d84220c84347834e82130844190834f0d1e0f1a07ac4e9021a12d204fc6db013d0136026842925024c6c2b440ef821204ac69784dc80bb46d475a81991fc1003602e81b5001a139c1be400d81ea017408c80ef0afa15ec00686292355003602e800d029a03d427381b500c233440e990a481eb03d402e811901de15f400e85710af6116406484391c62479a07ac00d00ba046407783df0ae205341b8846d01e90466006805d0ae2046407d837d09e26a2468d95d681eb15f42bd8571134a479a077c05d00561c6400685710afa06c411c82352f92503c3a886a70d4a0c7c7bd400d801a08d40d8400d801a03d41bf805d0af615f40778571028a0f7c92b86a7063d03d6274805c801b03d4077833703860cf41de805d0ae215f40c983d3039261b41c780b1081a0c7c031800d06960e640d4816b305a2064363873b09463ccc6d390d3060a50ea0c9c05d036a15f408b84e70325070e02e857d05520c7c08b40ef81de03ec1be84e700b903be02e802b01de15c42be857b03620dc405881172cd609440b591e683630174273806100b903d602e837709e20182077c0f500ba15f42bd91ab00ba00ac6b1955f01dd03d6c36805d005615c42be80f5016246d40b5c45f069503d6c36805d005615f471b80f502d6256a07ac02b144653a4077c4e906fd0176b1f81e100ba03d4b858c5501de46ac7e982210ab206748f3405d80ba09c40f0814d268e)))) (q (q (ReplayFast.packedGroup 6 0xc45648ac31596033401d8121054e389a018c22100120234c80849504461e84a62886c8007000c03994de800708840138009051a018c19580032d7600c46e0820b0426511c03f924d03a900c6146822f00e6082a001c063002a00d4031800302ce00540188023020e009c0048552806b00d40c18187052a3852031c28d27f26a9c5b1401580e60054ab68013004e088403c806d002a0a34004874b047a0014031934f005d018e3a583bd00123e0c031883b0336064403e8e6928663fda017c30f01950056013806d0e9601e41108009051a004c017827d083e03dc6ad80af155e032c0028014805f01cc146802f1ab625e40b7402f80e6009c036874b00260014004812d025e021403e802f0836127400a807717b901b6013800904ee004c036800525f60e8c31a80cf8aa61d6203cc0010025018e88a8f83155e066cbb44027804a009a01dcad303ea2b0a013c02700360f5406b9475044200ec5ee8c0b170a07d45f6403b851a09dc01380d728ea006c1ea814d04420ef438e80130076018c5c08b89082601e42468ac280c708840318bf1148e085a031c5370dcd00ee5ec8b7f154e2f82013c063004e0094146822100f2154c0b3953b019e00ecab5934f18b900ee01d8378819f123c09740798026003c13b8751258201e411e80cf19ba137203cd2e7283e026cce4807880c7018c0128a7101ae4b041bf8eaf01c23b4497381e481af0b842a9402780c60094009800f051a035c01380b10586297cc1697fd053e0dfcb518ac280c7009414682771e4203ac00980d700c6009c1cc80b10c8a1ad452f85e31632129c0d440eb85da009414698b5300e4b9c11098bb0aa6607c11e809a81c329c4146956b1cfa03345ee405582ae015206fc1a104e903562a08662818f15347a340c1a90a07ca056c65b02bd0226064821480f715ec1514023833a008a02cc517018d015e004828480ab49041cb86151059012e29f872c804f009c218401380b22ec4056805700aa0b5417694ab01aa0c7c00e807b34fa072c1958b8b0dca1bd406f86ff2d1602542548089041e058c93a8033021e004c02584bb194223341f9939d0b49004e1de8057003a088400980250e960304296853f18f103060f18f0d232a4674090811f034902b616a8b450d7a01645d880551856009405688c525de015c00e805518560b540098025181a14641108073171668ac8cc874b22ee0f2c580985702a267645f140ad80ae004c16a87270e4a1464070405980b2015c02a8c2b0012007202cc0ad00b22d12056c0570442004c16a82e7015a185430980e10a3204c2056c2d50026088402b962d118a4bbc91c86eb1819016602c805700f502062a9987880f70074aa1832a80b3004c110838900ae0b545c581f705d2531c60640578442004c16a80570712055c1d7807b05e20274d15844f182e52e45e880c302ee068c0408c0d0a3201649764081818605d433087c7089e1c6400984f7072a08ec79686dd01d9015e02a8c2b00260b54040851900ad0206d15807b176209dc0128073181a02045f9805910fa21043f9822117162c041e5801309461b540908aef145e134461384d3081e02b460f8301276e633c19940ad97160b5433d945d0bae344c60b964914220c7c1728b4480b3004c16a87773466522402c408185aa0094606801331c60f5cc2b8b4502a21af41d98ad504ea2f44d14928b269901ee61580558442004c2a282d500aa54e403d92b10e761a5c060407b84420154009807b25222ec203dc22100aa54e404080130a8a13dc16a8bb117a2183408282f1181a0854061814305d60c6c0bb84ab001a12d202ac08106460884009854505aa02b446b92b10eee2f4402a8c170b1a668c6068e8d0b2a2b5403d8be2815b020411080130a8a548c99880ac8183146caa0885d278502b65809209183d0206009873509ee0b54056840101020892056c2211716004c2a282d5015a2fcc5e8954f27cd02b65c580ad0442004c5d881ad17e502b62ca805504422e2c36780130a8a0b54a9888d70eee02b406084a3168a036e3bb870f19860b2a060c2d516ba487457040ad8442004c2a28b8b2a62235c3bb88d910ea236c9ce86cf079e1cd416a82ed2a0a52ac0a8831f06ba539c0e580ad0e42305c2d283f30976134c27486ef184d02b616a93b5182d012e00982d5276a361c02540818a32303202cc0fd17a1012e62280551941004e06d8bf3009603ac06083231802020498f822125ce004caf484a70e36048419581f707763ee43a68058809703ac06083230442004c0258409015a2f0c1ef80f881d70204b148c008103020406dc04b181902060098c2705aa2fcc0788bd08097300417080810096004c0608323157602b40908bc30e3621cc1ef8fb8810302042b796348103004c0608323009668b45e18080815b004c61380c11776125c640408186563d72025c0c1064603bc2a786dd109a39941108bf317c6350460f40139802353460080130096004c600816716b5012e36b825c8027088408d80c10646004c14683db180207dc36b8bf306d62f8c09084a70cf60a9c07580cd1c3a3ba404080da80272ec45f9822102361b5c600871b01820c8c4d880ef05aa048400982f1181a2c04791849517a214747e64013802603040908c01094e046c36b84af05fe1b5438d83231362232407782e903ee) (q (ReplayFast.packedGroup 6 0x17642f0804704d20d3496d84151fba0adc20788db089a596a041c07d04ea2cdc17982751d2609d45e482f90d8609d4132807f0bb2011c5e5407f8cd238cc644407d800609d45eb4073800609d45eb9495077a019c0138275267a01cc001827504462f3400a82592afe17640234073a67a2f340c08bcf015a1b840298f1680c724541fc405182ce0f82022c07308ee417a021c999186d001600284e90801006613a807f0086018c0618045003207e4af28233080a03fc028807d036605da022c6610106129c91595e90cbe0112041c1c104ea2ccc03f8043169609d4044833e80fb100403e40638186327c124824d2c021824d34817680870d4c06186d7001e020c0318281008608d438540838106003c36b871904ea030c33080fb03ce05d4b1a8f2c8107003c6ed86d70e3209d41a980c30cc205cc3d980bd08e60a24ac68161005223240b4407f84ea0cac03ec089003901de3338dee80e704fc09d8ee4807323cc01c8fa903323a12038c0230316067c709406d8a5a049c65740658732230c16e866900ca045caaa81512412059c110837b04221b2c2a2873711ae4b240a496af089a0c82032c221073201941bd9209024501961cc88c305ba0194036955f088101b61cc88c305ba0fbc3248d8d013e04cc104406587320f4c09140638cc2030c76593aa804b13a419540178656034200ac05b002a00ec710401580b6018c01280151d8209ac01583bd08ae009c72080171d660db428a801280c739047578457004e2b9429b80631d821944a0293f30a3a23342698833330e5efa031c05b08ae018c23794552c524c7c0dd8eb302a24ed4462923908d636dc791832b022d018e22b802715ca38849fa801280b7018c02d801280c739048b7854d15c9016e8b78457004e016c23780251c41016e75c89e8806b13dc28c9992804f1ad4301402588ae09ac0128027168e1ad401a8ec1002e115c1358027165a3904090853f004a2d1c35a86c7094613dc387916f2a620f3c46c8ae50ab603540a89491009b0b8cabe8d04806b00d422b4027804a115c35e802704ea3b0401ad8411c81009e22b83b315ae0d84248402588ae02741d78ea0802b09ac22b8e4110326102001c025006a0b84001801715e6023c1108af9078e00541ea80272bae555c16c99c92be62bec2969a33091e21a40948569016a1d2c04387c4807f0be412a4027804e00ee1778012804f009c01ac3d7002900be57c83c715e62bdc5759840804f088401380150006009400b8201005e00743a580af047a020a017c027002a000c0128017040200bc01a8525047a02940b897a129564174771830915cd00d600a83bd004a005ccfb8da101cd00be0018025002e08040138015077a068c0b88af9078e2bec57981510a5a52e4d1a80e715fa134c78a9682804f000c01280170402009c8958017004a1252013c0131c7e1ed452f841700020464c164017802e019497c80990aa5005e1708003078e00bc19580270dca000c01280170026191448d8afb15f22af457a866b089a14a4116883910d22274243848b0ace15a4c30800101c60504c1682c930e60132017c003004a009c16c834705b2004c0d483990162178c52f987318b5009e10f8012802f0b84012801507aa005c1108277012a004c007821f00020b642138027283e4b9c2a9841f269e00bc8894027ac3617ec12b80bb02e655ac05440178aa64be200ac017002a5214110802b0006004c013867f15ea0f1c57d8ae730e62be2013c017005609dc0674017b052005638e96bb002a19fc128942105f6206c0198013001e12dc20185fb07fa0fa200ac0730006004c55e83c7002a0ecc62d4015802600ac0018abd0c922bb416c801502a20884b5d8277004e1d6400b817905da686c42280710379005e1e38aed157a5aec57382e50d7a487446587ed002e07b457e81cd11ce42d4189832725ce0eda013c02b15f600743a3941f15ea025c29b934f2319005e38e827702222b9c1e381510eb2016c2928af31956059c57c401584425aec001985929d248441d3955b074a18bc12b82fb006668249088abd29d22b9c1e383b32d7607b457e81cd1fea42d40be818f204e00fc7b440038442000c14695d7004e002416c8017290a09d4af98073002a36fcaab848f025267240ea4017851a000c16c8015004e1d2c00499c92aae01cc247812902ce1d2404682210446029200ac003051a555c03982d9091e04a401380093392575c19580132852484459a874b055e005c00298c68007000c0138009051a0054bce823d0e9603a406040158006068c00980150586009c004828d14be105c32280350076009c195800300260054161800904525e7403980630e9662ca031cac304420a34d0b820b2ad62b24ab684188077059c0098015051a105c32280270012297c00181a3058600d62138acd159200c6294822d25d9000e00980150006088401387490e960b0c146803105da0be41cf82fb30aa00d401d841715922afcc398acc8077615417d82f90442002405785991ab6088c0ca40358026005411080270e921d2c1618009051a2b3c5ee8bfb015e166406685431ab61254752403180260054001822107aa009c3a582c300120a34c0f8031159e2fb45ee8b8504960484066854907524b9c713403180060a3400a981f00260884013874907aa1d2c161827704c2) (ReplayFast.packedGroup 6 0xe439a8bcd17921aec2a2804716fa01145798f512a461cf446b800125921ddc013803d130a3c2c0a884a1348a141a023c03f179a2f2411087110d9e1ff446c8001166e24542518bc6808b346c01c403f807200fc11083cf021500fe110803905c200fa01ec3eb0c8a00f401c403f807e672c46d88d7111a1ddc022800107d600e459b89a90566011c2ec8efe808b2f1c1f5803f3396235c3bb92c90002088c4bb8c83169d00f600a8027003900e601c803d0a4a0034110803f8a8a2f2201ecba307d6088404980a680732e8c1a2807907d62e8c01c8105166d00e629a8bca805b355c680402984620052013cb3705660faa00dc7470e9e006a012c32107d602cc1e3401d804e1c9200bcbb7160e54945a5400d802600ec0068017071e00a4bae8221005a0cac00e81672d422a440c6401d801a0cac00080c90039003600b800d002606e4004800f08f21b7c15e8580801b005c1c7802d001a52a412f8f2e801b0e3c170801700720324014980f004a00342d1402585c2005c01c80c9071e00a4bae82210afe15eca8c83df004900e61708017071e00a4bae822100720f7c1f086db014208a400e402580ba2944748819b1f71005e0418025071e00a401e97cd0442005c1ce8167007e161400483e0807f00941c78029007a5f340418292807b161c0048025071e00a4041822101ba0e740288016804b00f41c7802901b203cc2c380250b0500f601e808304420e740b380c913fd00f61108083073a059c00b871b007a00fc2538f1a807f0f7c02b8012807b0884041809b01060884bf3980f010a5d4447782ff073a059c3d08017071e00a4004857907be0c8cbfc9819040660940ff81dd03ae1a9436d96d328fa1434318847105a6073c54f825330e200f401f8cc108c2051c5e3854b008a5c52042d80f071e00a41c1822101060e740b380170b0a00241ef820306561b6c114835681070e3c016961f2c690036114800d0b0101fe35e945a80e7030c0928c8b0c1101c629f815709461b1c174811302420f0454d87f310821332037c66b107a22340d7405f8412017c6078c030a320884001806f02ae0164036406f80062eca02fc003176600241048003003a01660008042809f191428c822d0a5261ba025c51b348a2e8c0258b3680870ebc044403f9b5a318c0c281891b55008636e8114802f008400b403382920dec19088d507d5008e0078400804301c40118e1d03123d5200bc0431559005627f80130006005400b80213201005e0018015180e09d400b802700060054019815104422f5c28d8eed17d100ce001801528520086179916e802b005c013864504ea19a400a803300420ef4c149211044205441e78b931732151428d92f080430084019c00305e6346c4c28bd301166404110815114ba300a010cbd3011664cc5c640158106005c01380211a3600cc99e85cb11ae1ddcc9e82e100e6146ca688014806700841108d1b077a60a4cf2921102a260a41108669002e19142a292f1108e01ca010c017004200cc1de97fb3052088436283cc806700843348083002e009c322933d0b96235c3bb9a2929a20b845fd8bfd009e011a00ac01517f62ff431d85d9008d008600b802704ea00842e588d70eee64f4170807280430ef4bfd8a48802f09d41f5864700060b8420680330cd2008468d82110896092c1108545002e0544b3583bd0412172c46b92c90a0e034c02f88db111a20f4190928707850086019802105c2020c01f838d06d201640378541073501be2ec86cf05c20e343348003081a1cdc46c8047075a24542518bf480b300fc1b480330d9e09d41d082e1071a19a411085450e6e236c446894f073500fe01982e101061ae400a8059007e088202cc221002a00cc010808300b2179c2ec82e1008e098a02cc5ef0bce176436186b90aba096c2a2992b11b21fb43fa88750dde016417283cf2a7e0cb41b18f5309be047c42893850f9207441884059808e2e1a01fc07f0c760f3c1e84021804200ce00182dc804309d41f5827505c20214001876b0c8e00fc02c83bd06761b0c24785d90bce0ffcb63960d080600cc20880b900420b04b41405980065fec1108411070e0f3c0db403f84ea0b84042806f292a5fec908881b044210440a8803f087a236c46b888d2592594402c85d90bce098c20196c680df191c13a82e1010a1b0c334848f077a4ab4b13833b11b617644469977058201bc28b82632d8e5a0cb06828680df19a413a808305c2021436183bd255a236c44699771066191c19d85ef00061dac0b6846500de021c00b821102a20fc2043c6690d864ab446c88750fea17bc35c838904b60ee440a800307c60f1c1f383e505c60d8c08e406f877a19a412d828d1a3608841bf806f034e0bf41f38eea810b000c1ac838d0742303c334844b0a2e51045fa408385722d1c001827505c20884041807316a639245a640838006088404183bd2ff62d2c1e78b2c8107009c001808316ca61045b040838b96235c3bb9a291679011eb06804680fb19a432d824b0a8a0f3c91f88d72592141c0a8961b008e176423d82c1050606fcb41407384ea01cc35a86b904d901ce03e827501060bcc1108bc90a8a2cdc03983ea8107005413a8bc900fa01fc2f385d904ea2f3424780832d8e583403386ac810701f433482750d4e0bcc17c808304f609b4137836100fe))) (q (ReplayFast.packedGroup 6 0x146c2ff870f172209641728033005a10040028037817e0184304816302e500ce00a86a70d821b64a148c2517f205442c784a3286e1f5a016c259000e2d2c35e80150bfa17fc32d93db0bb217dc6128667005a02fc0308176805b001c32281c5182500961138449000e191441989d308d210bc012858d0b1e16446cf83f7065620943728864804b112433586450e1e657c50580910d3d008e0118027000211bc01d8221001a14946a688eb000e191400e88cd118a20f4902802505ae0a74066840f005a45bc0f791fd160d00b632299a72eda2fd2012cbe9334e2f62011c00108de009c0038645004a2fb459d851d13522334419802d004651a4a1f8bd8805b09cc0134025804a00042378027000e12540168c1317ba08842a48b3f000e26a4466883d111a253c2ec829d081e104cc6c8c0a805b5e5c0119634804b0004237873508021b340038027092a5e5c59f8de517b9001e01982dd0292001c10e85313352236c446802d004e0094b28402d829200cc16e8007043a66a446d85310079001e01680070422000423782b904420c8401982dd029258a41a7844105ce605c701402d864200cc16e8149004e1124016862106f500b6003821100660b741108321004e000415c802d07de0aac170834e805b001c108803305ba052436682210642009c22480c7078e19f401686d9000211bc15c804b0cd20b8401b834f344e0b9c46d88d91c0620f43fa8151053a4d6c20783e5192e175a003c001000d0106c6d81df0081001e1108149094600cc16e804b0d9a19a438882b9059a0d3c0038595004e112c02382f307ca48fc46c80630b2a009c225864700f9011ea14949502a20ef412796ae800f00cc16e814900960ae41f7803305ba08840a482cd069e128c36686690e2200b4190801f078e011c1f28455000e0b9491f88d90fea210c031932b09a207c49c1842c808f08840a486db2aaa482417983d3243607f41bd403d864222040a4803305ba00b40128049084a656201bc3bd30521102019c00305de084400780010e6a00cc0a4803706a610941fc858d0572128c6ed834f0e2a0c84335844d0a7600947a4837b0cf6008493d8073058204dc3438245113e0f1c70b97f907c900de001834f00020ae417382ef04220fbc21b86490486002c190866b089a0d0cb6e402d805a1cd4001803306560824000812305720d4c1fc84250bce00dc1f297f7117a65641904037841200b439a800300660cac091835307f2179c212800105721ae446183c70cda052401e925d043900b6104800105721ae416e86c30cd21c441958149006e087401688db11b2223443a80470dda016c0328015069e0b9c934837b00960144108846f064223044a783c732de009a028c2cd0441012e292853d001a0842023c14905ba0c842a38024806f0524104800105721ae416e85313352236443a802526b900b695d8320804b1764000802505ba000c007803328020fe42f385db04120dec36b8ddb31b2623c385841b2dfe49ec21a9a87016e12ccc08847d0176014a012c3210cd6176400082b907ea0f9c39a86cd004a082435c992b0bce17c42f788db11b2235c1fc8833107a22343f6887525925004013864708920a7416b93ad01ca00b43778cb709b65d0403593190f1e218441387a3120e118c2338521355a0b1cb5782671ee20c52016c2090bce0fe419582b907ea0d9c02d8d1f00ca1e3c12d865b355a2042012c04b0642176401284930db20dec2ed83f9280268bc01340258d9a1c44190866b0bb2000415c821109461134012940107f21afc39b894118d6236446b8151047e0e4465c834f05c60ea2012c735004a154402340258642084422686cd0e6a000415c802500a206d4110855b059a031c1a783c701ea001c01b802d00f5014601383210aba191c37286cd0cd6176400083f507ce1cdcd17815311b60dec113883d0db20a2c14e82d70e16103c26280e5061a06ac1b28f610ae63d6a012c3210cd61764691837b1f02103c70480250441012e39a832109a613a402589c10ab2011a025c21d3352236442188db107a1b34912866b02b217641fa821104463e04987844d280210ac4a0880107f217acb994049a80251dc2ec837b085a22e2023c495055900d62ae84f708022a4c01a4045844214b42ae8003080200d201fcb330d7a2bc40ad8ba48073055c28c812700e900ce16e82ef004e00e401982210c8e154cc3c8108806f08847e792e72ada3bec809908d02f63a92019c2ef042200e401980370a76149c1a0403786e614a41df40338292009c01b803f089600e419586d7043a503442d883d004e191c1e38321006619fc0374037804e00e41f286d5043a19b4251844b0c8e503428b885510b6216442f92ef105e20cc4468843267e219c01b84630d061a24024841d0ace10bc162834f02ae135ccb9403f87ca009c110844b069e0f0401f4039805600e40138647007a0f940088221077a00ec0048044807f1b540908071007d01160a4800704221b54038853f089600fe08982091e9e224201ec221005600ec1ec81088073088401d80270c8e0432013c3eb0442009c5eb8039174601e40218b3705ce00f45e4803f00562f1c1de853f0096277201fc039174600f45e4815700f2010c0098bcb044601b201ec02700762f5a01cc02700062f5a013c01300720b84110803f07d6) (q (ReplayFast.packedGroup 6 0x2600880070016003c004801b04b6088400095e9003214940494009802a003400e8009000e19145118001002d00760048011001e0074617801b301a0fcc00f8b070cda2dd4a2a8c1c803b007400fc015001b048c006800f00225284c0680c31e4e10ec40387ae803b002400a800f0016001c32287e107c2028c00b400d801a006e00a8122801b006c0078221001223ac00884510016001c322804108de2d2c0068c2f138a640c03b85d9160e5754612400d80360044007800d294215b400e401b844200245fc80151ac62e441ef812a802b003c004800b0022001c200832b0452003447582210ae615bca50801502962fa456d801b119a23143ef888124725384583801f29c62e4200fcbf9003e48ac9ad963103de30946f98d3c803f1c6c0a88509293a34fc5a5401da63e376c0b280aa8037002400a800b000e1914b168c84802b00440078009080200342b994a10a4a0884475800b000e22dc0498001157d003e004800b000a301c00280070c8a00bc0e04009800e1914005803b000a0704b1688cd0022264c5ed866b001e2b34091828f00120b445fe84470279003e446939d000e001400880010c8a0d4c5fe99590bb6003c5ff810330c20b04039400b802200145d495e90a4a00042378015000e191401d8ba7176e23acd0640058022001c322870f09ee0014005801b002a2eac00e8bb700122e94335844d0002003c5998ba70946007c02f81230d8e030c1a98bad0b1a01a42f3889f0c4a1a1411f82c1193d007e1108ba7094600ac1de8ba5001254346b68ddb0bb20d742af88830e9e2ebc01082bb03e20cf45d68b770b1a1b540fd401d800a006c5d3801d000e19a400880050036005432286cd2d4e000421b80c3174a113449c8940803b0014cf1801b8006002c00880070e1e23ac00d8be9182611342ca8adb00022d2c35e83b3003a2c1cd2c824107ba307415f9222803b000c00d800709ee26945f480110016304c2ca8adb00022d2c5fc84a3089a1c3c90e88cb118a4bbc28381512aaa2e448b782b11c2e309460e867d0189006e0008007000613dc4d288eb0c8a006c36688090946236446b88430eee008c59c801904421134914855b003e2504573815104a25554596812109a2104c5a1867d004a0d7c00e80c51de100963878721009a0ea2011c007000623ac40488d70eee236c25186cd002209d4387921d159211344a081512c36376406d8ad11586641417995348037004413a8007000613dc4d288eb17b22b2c59d844d0d7a48741d98025119a27a40a886950d9e28fc0f44015800e1af4103400b80160114003400b801600145d2400b800e146400286450cd61134294804f006208b401a8141107222740018487100223e4c30896f12e600042148227166661cc98d40058046001c00a8001000a001c322800b17ba2ce401586bd04420ef40ab945a801700040118005000e1914335844d0036002ccaf88cd2c5a2cfc0158221077a2cba00dc2210002006400284f7000e1914347802715f6006c1e080811709009e00080270033004400c8abe804f001401583bd0037055c003864500fd005600a8220800b006c0024025804a1a4434692c50a0d00969d389e902aa2312011c00707120162002c389000a000422c40058022001c5f480050c8a008c6178741119a0d4cac8995880470044003803518262fa40028645000200641a984e9135230746ed88cd0b1a656451985d90bb62c1c61286d91c1257543859a8708350016008800700362fa41c48adb038e3074091840b0656001425d401b8712001c02c833e802b14b401c4011802a000c00080070022010c011801b004e088428d8157004a150c02a8cab077a00ac59f402596721e2c6554011804e001c00d851b002a000c0088ba7174a4d14cdf82208047009c003801b0002005400180230fd200fa011c007004e006c28d8001002a000c0218caf118a4bbca3082208037000400a80030046009c003864503822ea47b386bd17b619ac00d822317f6125439581c5119a009452d401b8046000400a87190056003c0048beb044200dc36b950d1ada00b41528835067a2ffc00d8349040900de0118bdb002a2fac0018ba90442152401583bd004e112400380011ece0704322805f003a549443f88cd15f22ffc33f8488805b0054011802717b611242a481451e9100561108007005a005401180270d8a07045668033a43a231490299b717d500b60138023180e005456d8221000e146c0008b4b29da231497793e717f1005600a802d0046301c01380070a3600045db804316961af4322872b118a4bbc5db822102ae67645f4402d802a008c0038645000200b459e8ba9005f58b4462920508fd00b6003803d004d00560008023004e001c0168ef1002a301c110984117f100560168221000e005401180270c8a1c3c3628b3d17fa1af40198f0b1a3612840178f5717d638c4cdb86cd29f227a446d88d9273a32e418185a508ba031c5ed4033800e1af401180270d8a2ff43878b8333ca0b9436787fd12164d4c46d88d904464e743fa8cb909d212845f584b32a7e0fcc18385a4805b00540118027000e17fc016803304b217f411086c5167a2e0c485822309d200da01ece33108d00ce0198014805b00540118027180e00b4019c2f31e16346c033810103b6014a016c00716961af400a85fd0896) (ReplayFast.packedGroup 1 0x4c0058009000600140038221000200346038acd00662cf2006c0092c520042005c0090006004406f802904e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38835 : (runProg 6 (evenMask 217) (s38835,get4 s38835 0) p38835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h64 h74 h78 h79 h94 h96 h103 h106 h107 h110 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38835 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3583,Z7350,(R u1 Z5 1)⟩,⟨Z952,(R Z4612 u107 107),Z952,Z952⟩,⟨Z1744,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1744,Z1744⟩,⟨(R Z2713 u120 120),(R Z6886 u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u68 Z170 68),Z3789,(R Z7467 u64 64),(R u68 Z170 68)⟩,⟨(R Z1123 u94 94),(R Z4995 u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1975 u110 110),(R (R Z5813 u107 107) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2866,(R (R Z6995 u40 40) u94 94),Z2866,Z2866⟩⟩,⟨⟨Z387,(R Z4118 u79 79),Z7625,Z387⟩,⟨Z1290,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1290,Z1290⟩,⟨Z2318,Z6206,Z2318,Z2318⟩,⟨Z3097,(R Z7116 u74 74),Z3097,Z3097⟩⟩,⟨⟨Z710,(R (R Z4421 u32 32) u96 96),(R (R Z7748 u40 40) u94 94),Z710⟩,⟨(R Z1443 u96 96),(R (R (R Z5434 u32 32) u96 96) u107 107),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2501 u110 110),(R Z6561 u94 94),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3352,Z7227,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,Z7398,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R Z4678 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5644 u32 32) u96 96),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u53 Z2734 53),Z6910,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R Z7488 u64 64),(R u65 Z213 65)⟩,⟨Z1155,(R (R Z5032 u79 79) u120 120),Z1155,Z1155⟩,⟨Z2083,(R Z5859 u120 120),Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z7022 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z512,(R Z4212 u103 103),Z7662,Z512⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5288 u120 120),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z6309 u94 94),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3177,(R (R Z7158 u40 40) u74 74),Z3177,Z3177⟩⟩,⟨⟨Z731,(R (R Z4447 u32 32) u96 96),(R (R Z7768 u64 64) u94 94),Z731⟩,⟨Z1487,Z5506,Z1487,Z1487⟩,⟨Z2581,(R (R Z6670 u40 40) u64 64),Z2581,Z2581⟩,⟨Z3415,(R Z7249 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,Z7423,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4912 u79 79) u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z5700,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z6935,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z269 78),Z3866,(R Z7546 u40 40),(R u78 Z269 78)⟩,⟨Z1182,(R Z5077 u103 103),Z1182,Z1182⟩,⟨Z2194,(R Z6006 u40 40),Z2194,Z2194⟩,⟨Z2999,(R (R Z7043 u74 74) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z564 4),Z4282,(R Z7687 u64 64),(R u4 Z564 4)⟩,⟨Z1374,(R (R Z5346 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2415,Z6402,Z2415,Z2415⟩,⟨Z3242,Z7181,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4466 u32 32) u96 96),(R Z7806 u40 40),(R u65 Z845 65)⟩,⟨Z1565,(R Z5582 u120 120),Z1565,Z1565⟩,⟨Z2639,(R Z6758 u40 40),Z2639,Z2639⟩,⟨Z3488,(R Z7272 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3745,Z7442,(R u4 Z153 4)⟩,⟨Z1081,(R Z4961 u79 79),Z1081,Z1081⟩,⟨Z1942,(R Z5736 u103 103),Z1942,Z1942⟩,⟨(R u117 Z2789 117),(R Z6965 u40 40),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4056 u79 79),(R Z7582 u40 40),(R u4 Z335 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5161 u107 107) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2265 u42 42),(R Z6114 u74 74),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z3040 121),(R Z7077 u74 74),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4336 u107 107),(R Z7720 u40 40),(R u78 Z632 78)⟩,⟨Z1398,(R Z5389 u107 107),Z1398,Z1398⟩,⟨Z2458,(R Z6493 u94 94),Z2458,Z2458⟩,⟨Z3302,Z7199,Z3302,Z3302⟩⟩,⟨⟨Z903,(R Z4534 u103 103),(R (R Z7838 u40 40) u110 110),Z903⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z5603 u32 32) u96 96) u103 103),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2671,Z6837,Z2671,Z2671⟩,⟨Z3542,(R Z7291 u64 64),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R Z7364 u40 40),(R u1 Z11 1)⟩,⟨Z961,Z4622,Z961,Z961⟩,⟨(R u106 Z1752 106),(R (R Z5632 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2717 u120 120),(R Z6896 u74 74),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z174 68),Z3797,(R Z7474 u40 40),(R u68 Z174 68)⟩,⟨(R Z1127 u94 94),(R (R Z5005 u79 79) u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2000 u40 40),Z5821,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z7000 u64 64) u94 94),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4140 u32 32) u96 96),(R Z7637 u40 40),(R u65 Z424 65)⟩,⟨Z1300,Z5250,Z1300,Z1300⟩,⟨Z2334,Z6224,Z2334,Z2334⟩,⟨(R Z3101 u122 122),(R (R Z7127 u64 64) u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z714,(R (R (R Z4426 u32 32) u96 96) u103 103),(R (R Z7754 u40 40) u94 94),Z714⟩,⟨Z1447,(R (R Z5438 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2505,(R Z6578 u40 40),Z2505,Z2505⟩,⟨Z3359,Z7233,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7403,(R u65 Z29 65)⟩,⟨(R u4 Z990 4),Z4692,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6915,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3835,(R Z7508 u110 110),Z225⟩,⟨Z1162,(R Z5037 u79 79),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5914 u94 94),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),(R (R Z7026 u40 40) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4236,(R Z7673 u40 40),(R Z540 u79 79)⟩,⟨Z1349,(R Z5303 u120 120),Z1349,Z1349⟩,⟨Z2403,Z6342,Z2403,Z2403⟩,⟨(R Z3182 u64 64),(R (R (R Z7162 u40 40) u64 64) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4451 u32 32) u96 96),(R Z7784 u40 40),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1498 u94 94),(R (R Z5513 u32 32) u96 96),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2599,(R Z6708 u64 64),Z2599,Z2599⟩,⟨Z3422,(R Z7254 u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R Z7430 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4925 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R (R Z5717 u103 103) u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),Z6939,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z290,Z3875,(R Z7555 u40 40),Z290⟩,⟨Z1195,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1195,Z1195⟩,⟨Z2207,Z6042,Z2207,Z2207⟩,⟨(R u57 Z3003 57),(R Z7051 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4290,(R (R Z7696 u64 64) u94 94),(R u68 Z581 68)⟩,⟨Z1381,(R (R Z5350 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2419,(R Z6425 u40 40),Z2419,Z2419⟩,⟨Z3246,(R Z7187 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z859,Z4482,(R (R Z7819 u40 40) u110 110),Z859⟩,⟨Z1569,(R (R Z5590 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2649,(R Z6763 u64 64),Z2649,Z2649⟩,⟨Z3495,(R Z7277 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3759,(R (R Z7449 u94 94) u110 110),(R u4 Z157 4)⟩,⟨Z1090,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1090,Z1090⟩,⟨(R Z1948 u40 40),(R (R Z5743 u103 103) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2808 53),(R Z6972 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4071 u32 32) u79 79) u96 96),(R Z7595 u94 94),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R Z5197 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2280 106),(R (R Z6129 u74 74) u94 94),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3072,(R (R Z7081 u64 64) u74 74),Z3072,Z3072⟩⟩,⟨⟨(R Z651 u79 79),(R Z4354 u120 120),Z7725,(R Z651 u79 79)⟩,⟨(R Z1415 u32 32),Z5403,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6510 u40 40),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7205 u94 94),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z913,(R Z4542 u103 103),(R (R Z7842 u40 40) u64 64),Z913⟩,⟨(R u65 Z1692 65),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z6855 u64 64),Z2678,Z2678⟩,⟨Z3548,Z7298,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R (R Z7384 u40 40) u110 110),(R u1 Z15 1)⟩,⟨Z968,(R Z4634 u120 120),Z968,Z968⟩,⟨Z1770,(R (R Z5636 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u53 Z2723 53),Z6901,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3803,(R (R Z7478 u40 40) u64 64),(R u1 Z181 1)⟩,⟨Z1131,(R (R Z5011 u79 79) u103 103),Z1131,Z1131⟩,⟨Z2067,(R Z5833 u120 120),Z2067,Z2067⟩,⟨(R u57 Z2917 57),(R Z7008 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4166,(R Z7643 u94 94),(R u65 Z431 65)⟩,⟨Z1312,(R Z5262 u103 103),Z1312,Z1312⟩,⟨(R Z2345 u110 110),Z6266,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7136 u64 64) u74 74) u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z718,(R (R Z4438 u32 32) u96 96),(R (R (R Z7758 u40 40) u64 64) u94 94),Z718⟩,⟨Z1464,(R (R Z5442 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6641,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,Z7239,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R Z7410 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z4704,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z6923,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z251,Z3841,(R Z7516 u40 40),Z251⟩,⟨Z1172,(R (R Z5043 u79 79) u120 120),Z1172,Z1172⟩,⟨(R u106 Z2164 106),Z5966,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4261 u32 32) u96 96),(R (R Z7677 u40 40) u64 64),(R u4 Z548 4)⟩,⟨Z1365,Z5325,Z1365,Z1365⟩,⟨Z2407,Z6358,Z2407,Z2407⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7170 u74 74),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4457 u32 32) u96 96),(R Z7790 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨Z1509,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1509,Z1509⟩,⟨(R Z2608 u122 122),(R Z6725 u40 40),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3428,(R Z7259 u40 40),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3730,(R Z7434 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4941 u79 79) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R (R Z5723 u103 103) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),Z6944,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z303,Z3879,(R Z7561 u110 110),Z303⟩,⟨(R Z1207 u32 32),(R (R Z5121 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2215,(R Z6077 u40 40),Z2215,Z2215⟩,⟨(R u57 Z3013 57),(R Z7068 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z599,Z4303,(R Z7704 u64 64),Z599⟩,⟨Z1388,Z5361,Z1388,Z1388⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z6448 u64 64),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3258,Z7191,Z3258,Z3258⟩⟩,⟨⟨Z887,Z4502,(R Z7826 u64 64),Z887⟩,⟨Z1573,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1573,Z1573⟩,⟨Z2661,(R Z6792 u64 64),Z2661,Z2661⟩,⟨Z3503,(R Z7281 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3775,(R Z7457 u110 110),(R u68 Z162 68)⟩,⟨Z1101,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1101,Z1101⟩,⟨Z1957,(R Z5750 u103 103),Z1957,Z1957⟩,⟨(R u53 Z2818 53),(R Z6981 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4088 u79 79) u107 107),Z7603,(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z5222 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2285,(R (R Z6146 u40 40) u74 74),Z2285,Z2285⟩,⟨Z3076,(R Z7095 u74 74),Z3076,Z3076⟩⟩,⟨⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R (R Z4370 u32 32) u96 96),(R Z7731 u64 64),(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110)⟩,⟨Z1422,Z5409,Z1422,Z1422⟩,⟨Z2487,(R Z6532 u64 64),Z2487,Z2487⟩,⟨Z3319,(R Z7217 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z917,(R Z4552 u103 103),(R Z7848 u64 64),Z917⟩,⟨Z1706,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1706,Z1706⟩,⟨Z2684,(R Z6871 u40 40),Z2684,Z2684⟩,⟨Z3570,Z7304,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7389,(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z4650,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R (R Z5640 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2728 53),Z6906,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R Z7483 u110 110),(R u65 Z206 65)⟩,⟨Z1137,(R (R Z5026 u79 79) u107 107),Z1137,Z1137⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5839 u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2922 57),(R Z7016 u40 40),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4188,(R Z7654 u40 40),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5267 u103 103),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2351,Z6298,Z2351,Z2351⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7146 u40 40) u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z722,(R (R Z4442 u32 32) u96 96),(R (R Z7763 u94 94) u110 110),Z722⟩,⟨Z1472,Z5485,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6661 u40 40),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,Z7245,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,Z7416,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4724,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5685,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6929,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3860,(R (R Z7527 u94 94) u110 110),(R u78 Z262 78)⟩,⟨Z1178,(R (R Z5052 u79 79) u120 120),Z1178,Z1178⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z5982,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z2950 57),(R Z7038 u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4266,(R Z7682 u110 110),(R u4 Z557 4)⟩,⟨Z1369,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1369,Z1369⟩,⟨Z2411,(R Z6378 u40 40),Z2411,Z2411⟩,⟨(R Z3233 u64 64),Z7176,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4461 u32 32) u96 96),(R Z7797 u40 40),Z811⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5538 u103 103) u120 120),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2613,(R (R Z6742 u40 40) u74 74),Z2613,Z2613⟩,⟨Z3469,(R Z7264 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3737,(R Z7438 u40 40),(R u4 Z146 4)⟩,⟨Z1070,(R Z4954 u79 79),Z1070,Z1070⟩,⟨(R Z1919 u103 103),(R Z5730 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2785 117),(R Z6958 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3883,Z7575,(R (R Z329 u79 79) u103 103)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5125 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2250,(R Z6100 u64 64),Z2250,Z2250⟩,⟨(R u121 Z3027 121),(R (R Z7072 u74 74) u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4320 u32 32) u96 96),Z7715,(R Z620 u14 14)⟩,⟨Z1392,(R Z5370 u103 103),Z1392,Z1392⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),Z6481,(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨Z3263,Z7195,Z3263,Z3263⟩⟩,⟨⟨Z895,(R Z4522 u103 103),(R Z7834 u40 40),Z895⟩,⟨Z1597,(R (R (R (R Z5599 u32 32) u96 96) u103 103) u107 107),Z1597,Z1597⟩,⟨Z2666,Z6820,Z2666,Z2666⟩,⟨Z3530,(R Z7286 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3783,Z7461,(R u68 Z166 68)⟩,⟨Z1114,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1114,Z1114⟩,⟨Z1969,(R (R Z5798 u107 107) u120 120),Z1969,Z1969⟩,⟨(R u53 Z2822 53),Z6989,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4106 u79 79) u120 120),(R (R Z7619 u40 40) u110 110),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R Z5239 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2299,(R Z6164 u74 74),Z2299,Z2299⟩,⟨Z3087,(R Z7111 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z706,Z4394,(R Z7738 u94 94),Z706⟩,⟨Z1435,(R Z5420 u103 103),Z1435,Z1435⟩,⟨Z2497,(R (R Z6545 u40 40) u94 94),Z2497,Z2497⟩,⟨Z3337,Z7222,Z3337,Z3337⟩⟩,⟨⟨Z940,(R Z4598 u107 107),Z940,Z940⟩,⟨(R Z1737 u42 42),(R (R (R Z5624 u32 32) u96 96) u107 107),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2700,(R (R Z6880 u64 64) u110 110),Z2700,Z2700⟩,⟨Z3578,Z7340,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3585,Z7351,(R u1 Z7 1)⟩,⟨Z954,(R Z4616 u107 107),Z954,Z954⟩,⟨(R u106 Z1746 106),(R (R Z5629 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2714 u120 120),(R Z6889 u74 74),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u68 Z171 68),Z3791,(R Z7468 u40 40),(R u68 Z171 68)⟩,⟨(R Z1124 u94 94),(R Z5000 u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1976 u110 110),(R Z5816 u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z6997 u94 94) u110 110),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4120 u79 79),(R Z7626 u64 64),(R u1 Z389 1)⟩,⟨Z1293,(R (R Z5244 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2319,(R Z6210 u40 40),Z2319,Z2319⟩,⟨Z3098,(R (R Z7117 u64 64) u74 74),Z3098,Z3098⟩⟩,⟨⟨Z711,(R (R Z4422 u32 32) u96 96),(R Z7749 u94 94),Z711⟩,⟨Z1444,(R (R Z5435 u32 32) u96 96),Z1444,Z1444⟩,⟨(R Z2502 u110 110),(R (R Z6565 u64 64) u94 94),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3353,(R Z7228 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,Z7399,(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z4682,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5645 u32 32) u96 96),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u53 Z2735 53),(R Z6911 u40 40),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R Z7495 u40 40),(R u65 Z214 65)⟩,⟨Z1157,(R Z5034 u79 79),Z1157,Z1157⟩,⟨(R u57 Z2095 57),Z5860,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R (R Z7023 u40 40) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z514,(R Z4220 u107 107),(R Z7666 u64 64),Z514⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨(R (R Z2374 u14 14) u42 42),Z6314,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R Z3179 u64 64),(R (R (R Z7159 u40 40) u74 74) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4448 u32 32) u96 96),(R Z7781 u64 64),Z758⟩,⟨(R Z1495 u94 94),(R (R Z5509 u32 32) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2582,Z6677,Z2582,Z2582⟩,⟨Z3417,(R Z7250 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R Z7424 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4916 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R Z5703 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),(R Z6936 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3868,(R Z7551 u64 64),(R u78 Z274 78)⟩,⟨Z1186,(R (R Z5089 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2196,Z6022,Z2196,Z2196⟩,⟨(R u57 Z3000 57),(R Z7044 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4284,(R (R Z7691 u40 40) u94 94),(R u4 Z566 4)⟩,⟨Z1375,(R (R Z5347 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2416,Z6406,Z2416,Z2416⟩,⟨Z3243,(R Z7182 u40 40),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4468 u32 32) u96 96),(R (R Z7807 u40 40) u64 64),(R u65 Z849 65)⟩,⟨Z1566,(R Z5583 u120 120),Z1566,Z1566⟩,⟨Z2645,Z6759,Z2645,Z2645⟩,⟨Z3489,Z7273,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3749,(R Z7443 u64 64),(R u4 Z154 4)⟩,⟨Z1082,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1082,Z1082⟩,⟨(R Z1945 u40 40),(R Z5737 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2805 u120 120),Z6968,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4064 u79 79),Z7586,(R u4 Z339 4)⟩,⟨Z1235,Z5178,Z1235,Z1235⟩,⟨(R Z2266 u42 42),(R Z6118 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3050 u107 107),(R (R Z7078 u74 74) u110 110),(R Z3050 u107 107),(R Z3050 u107 107)⟩⟩,⟨⟨(R u78 Z633 78),Z4338,(R Z7721 u40 40),(R u78 Z633 78)⟩,⟨Z1404,Z5395,Z1404,Z1404⟩,⟨Z2461,(R Z6494 u94 94),Z2461,Z2461⟩,⟨(R Z3311 u120 120),Z7200,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z905,(R Z4536 u103 103),(R (R (R Z7839 u40 40) u64 64) u110 110),Z905⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2672,(R Z6838 u64 64),Z2672,Z2672⟩,⟨Z3543,(R Z7292 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7367,(R u1 Z12 1)⟩,⟨Z964,Z4626,Z964,Z964⟩,⟨(R u106 Z1755 106),(R (R Z5633 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2718 u120 120),(R Z6898 u74 74),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z175,Z3799,(R (R Z7475 u40 40) u110 110),Z175⟩,⟨(R Z1128 u94 94),(R (R (R Z5008 u79 79) u103 103) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2001 u40 40),Z5822,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7003 u40 40),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4154 u107 107),Z7640,(R u65 Z427 65)⟩,⟨Z1302,Z5251,Z1302,Z1302⟩,⟨Z2336,Z6226,Z2336,Z2336⟩,⟨(R Z3102 u122 122),(R (R (R Z7131 u40 40) u74 74) u94 94),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z715,(R (R (R Z4428 u32 32) u96 96) u103 103),(R (R (R Z7755 u40 40) u94 94) u110 110),Z715⟩,⟨Z1449,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1449,Z1449⟩,⟨(R Z2506 u110 110),Z6589,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3372,Z7235,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,Z7404,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4694 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),(R Z6916 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z3837,Z7510,Z228⟩,⟨Z1163,(R Z5040 u79 79),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5954,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),Z7028,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4240 u120 120),(R (R Z7674 u40 40) u110 110),(R (R Z541 u79 79) u107 107)⟩,⟨Z1358,(R Z5308 u120 120),Z1358,Z1358⟩,⟨Z2404,(R Z6346 u64 64),Z2404,Z2404⟩,⟨Z3183,(R Z7165 u74 74),Z3183,Z3183⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4452 u32 32) u96 96),(R (R Z7786 u40 40) u64 64),(R Z780 u14 14)⟩,⟨Z1499,(R (R Z5514 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2602,Z6714,Z2602,Z2602⟩,⟨Z3424,(R Z7255 u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,Z7431,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4933 u79 79) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R (R Z5718 u103 103) u107 107),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z6940 u40 40),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z296,Z3876,(R (R Z7556 u40 40) u64 64),Z296⟩,⟨Z1198,(R (R (R Z5118 u32 32) u96 96) u107 107),Z1198,Z1198⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨(R u57 Z3010 57),(R (R Z7052 u64 64) u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4291,(R Z7699 u40 40),(R u68 Z589 68)⟩,⟨Z1384,(R (R Z5351 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2420,(R Z6426 u40 40),Z2420,Z2420⟩,⟨Z3247,Z7188,Z3247,Z3247⟩⟩,⟨⟨Z864,Z4486,(R Z7820 u40 40),Z864⟩,⟨Z1570,(R (R Z5591 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2658,(R Z6787 u40 40),Z2658,Z2658⟩,⟨Z3498,(R Z7278 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3761,(R Z7450 u94 94),(R u4 Z158 4)⟩,⟨Z1093,(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103),Z1093,Z1093⟩,⟨(R Z1950 u40 40),(R Z5744 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2809 53),Z6973,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R (R Z7596 u64 64) u94 94),(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),Z5202,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2281 106),(R (R Z6130 u74 74) u94 94),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3073 u64 64),(R Z7087 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4356 u120 120),(R Z7726 u64 64),(R u78 Z680 78)⟩,⟨Z1418,(R Z5404 u120 120),Z1418,Z1418⟩,⟨(R (R Z2479 u40 40) u64 64),Z6521,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7209 u40 40),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨Z914,(R Z4544 u103 103),(R Z7843 u110 110),Z914⟩,⟨(R u65 Z1694 65),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,(R Z6863 u40 40),Z2679,Z2679⟩,⟨Z3550,Z7300,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R Z7385 u40 40),(R u1 Z16 1)⟩,⟨Z969,(R Z4636 u120 120),Z969,Z969⟩,⟨Z1782,(R (R Z5637 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u53 Z2724 53),Z6902,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3805,Z7480,(R u1 Z182 1)⟩,⟨Z1132,(R (R Z5021 u79 79) u107 107),Z1132,Z1132⟩,⟨Z2071,(R Z5834 u120 120),Z2071,Z2071⟩,⟨(R u57 Z2918 57),(R Z7010 u40 40),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4167,(R (R Z7646 u40 40) u94 94),(R Z461 u14 14)⟩,⟨Z1313,(R Z5263 u103 103),Z1313,Z1313⟩,⟨(R Z2346 u110 110),(R Z6270 u40 40),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7139 u40 40) u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z719,(R (R Z4439 u32 32) u96 96),(R (R Z7759 u94 94) u110 110),Z719⟩,⟨Z1469,Z5451,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6653 u40 40),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3378,Z7241,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z7411,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4714 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R (R Z5659 u103 103) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z6925,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3854,(R Z7518 u110 110),(R Z253 u14 14)⟩,⟨Z1174,(R Z5044 u79 79),Z1174,Z1174⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5970,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7034,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4262 u32 32) u96 96),(R Z7678 u110 110),(R u4 Z551 4)⟩,⟨Z1366,(R (R Z5327 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2408,(R Z6361 u94 94),Z2408,Z2408⟩,⟨(R (R (R Z3209 u94 94) u110 110) u122 122),(R (R Z7171 u64 64) u74 74),(R (R (R Z3209 u94 94) u110 110) u122 122),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4458 u32 32) u96 96),(R (R Z7793 u64 64) u110 110),(R u78 Z797 78)⟩,⟨Z1518,(R (R Z5518 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2609,Z6728,Z2609,Z2609⟩,⟨Z3441,(R Z7261 u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,Z7435,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4948 u79 79) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R (R Z5724 u103 103) u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z6945 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z304,Z3880,(R Z7565 u64 64),Z304⟩,⟨Z1209,(R (R Z5122 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2242,(R Z6078 u40 40),Z2242,Z2242⟩,⟨(R u57 Z3014 57),(R Z7069 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z612,Z4308,(R Z7706 u40 40),Z612⟩,⟨Z1389,Z5362,Z1389,Z1389⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6450,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3259,(R Z7192 u94 94),Z3259,Z3259⟩⟩,⟨⟨Z888,Z4506,(R Z7831 u64 64),Z888⟩,⟨Z1590,(R (R Z5595 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2662,(R Z6800 u40 40),Z2662,Z2662⟩,⟨Z3505,(R (R Z7282 u40 40) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3776,Z7458,(R u68 Z163 68)⟩,⟨Z1103,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1103,Z1103⟩,⟨Z1962,(R Z5789 u107 107),Z1962,Z1962⟩,⟨(R u53 Z2819 53),(R Z6982 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4092 u79 79),(R Z7604 u64 64),(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),(R (R Z5235 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2287,(R (R Z6148 u40 40) u74 74),Z2287,Z2287⟩,⟨Z3084,(R (R Z7101 u40 40) u74 74),Z3084,Z3084⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z4371 u32 32) u96 96),(R Z7732 u64 64),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1423,Z5410,Z1423,Z1423⟩,⟨Z2488,(R Z6533 u94 94),Z2488,Z2488⟩,⟨Z3321,Z7218,Z3321,Z3321⟩⟩,⟨⟨Z922,(R Z4590 u107 107),(R (R Z7850 u64 64) u110 110),Z922⟩,⟨Z1712,(R (R (R (R Z5621 u32 32) u96 96) u107 107) u120 120),Z1712,Z1712⟩,⟨Z2689,(R Z6872 u40 40),Z2689,Z2689⟩,⟨Z3574,(R Z7306 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7392 u110 110),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),Z4656,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5641 u32 32) u96 96),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u53 Z2729 53),(R Z6907 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R (R Z7485 u64 64) u110 110),(R u65 Z207 65)⟩,⟨Z1146,(R (R Z5027 u79 79) u107 107),Z1146,Z1146⟩,⟨(R (R Z2080 u103 103) u120 120),Z5841,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z2926 57),Z7019,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4201 u32 32) u96 96),Z7657,(R (R Z466 u14 14) u42 42)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z5281 u107 107) u120 120),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2356,Z6301,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7151 u64 64) u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z723,(R (R Z4443 u32 32) u96 96),(R (R (R Z7765 u64 64) u94 94) u110 110),Z723⟩,⟨Z1473,Z5486,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6662 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3386,Z7246,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,(R Z7417 u40 40),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z4732,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R Z5689 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),(R Z6931 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3861,(R Z7528 u94 94),(R u78 Z263 78)⟩,⟨Z1179,(R (R Z5053 u79 79) u120 120),Z1179,Z1179⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),Z5986,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z2951 57),(R Z7039 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4268,(R Z7683 u110 110),(R u4 Z560 4)⟩,⟨Z1370,(R (R (R Z5343 u32 32) u96 96) u107 107),Z1370,Z1370⟩,⟨Z2412,Z6394,Z2412,Z2412⟩,⟨(R Z3234 u64 64),Z7177,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4462 u32 32) u96 96),(R Z7802 u64 64),(R u1 Z814 1)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5555 u107 107) u120 120),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2623,(R Z6746 u74 74),Z2623,Z2623⟩,⟨Z3470,(R Z7266 u40 40),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3738,Z7439,(R u4 Z147 4)⟩,⟨Z1076,(R (R Z4955 u79 79) u103 103),Z1076,Z1076⟩,⟨Z1924,(R Z5731 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2786 117),Z6959,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3884,Z7576,(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1231 u120 120),(R (R Z5126 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2252,(R Z6102 u74 74),Z2252,Z2252⟩,⟨(R u121 Z3029 121),(R Z7074 u74 74),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4322,Z7716,(R Z621 u14 14)⟩,⟨Z1393,(R Z5371 u103 103),Z1393,Z1393⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z6486,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨Z3291,(R Z7196 u40 40),Z3291,Z3291⟩⟩,⟨⟨Z897,(R Z4524 u103 103),(R Z7835 u40 40),Z897⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R (R Z5600 u32 32) u96 96) u103 103),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2667,(R Z6823 u40 40),Z2667,Z2667⟩,⟨Z3531,(R Z7287 u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3784,(R Z7462 u40 40),(R u68 Z167 68)⟩,⟨Z1115,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1115,Z1115⟩,⟨(R Z1971 u110 110),(R Z5800 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2843 117),Z6990,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4108 u79 79) u120 120),(R Z7620 u40 40),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z5240 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2308,(R (R Z6166 u64 64) u74 74),Z2308,Z2308⟩,⟨Z3088,(R (R Z7112 u40 40) u74 74),Z3088,Z3088⟩⟩,⟨⟨Z707,(R Z4406 u120 120),(R (R Z7740 u64 64) u94 94),Z707⟩,⟨Z1436,Z5424,Z1436,Z1436⟩,⟨Z2498,(R (R Z6546 u40 40) u94 94),Z2498,Z2498⟩,⟨Z3339,Z7224,Z3339,Z3339⟩⟩,⟨⟨Z941,(R Z4602 u107 107),Z941,Z941⟩,⟨(R Z1738 u42 42),(R (R Z5625 u32 32) u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2701,(R Z6882 u64 64),Z2701,Z2701⟩,⟨Z3579,(R Z7342 u64 64),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3586,(R Z7352 u64 64),(R u1 Z8 1)⟩,⟨Z956,(R Z4618 u107 107),Z956,Z956⟩,⟨(R u106 Z1749 106),(R (R Z5630 u32 32) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2715 u120 120),(R Z6892 u74 74),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z172 68),Z3792,Z7472,(R u68 Z172 68)⟩,⟨Z1125,(R (R (R Z5003 u79 79) u103 103) u107 107),Z1125,Z1125⟩,⟨Z1995,Z5818,Z1995,Z1995⟩,⟨(R Z2881 u64 64),(R Z6998 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4137 u32 32) u96 96),(R Z7631 u64 64),(R u1 Z392 1)⟩,⟨Z1296,(R (R Z5245 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2320,Z6221,Z2320,Z2320⟩,⟨(R Z3099 u122 122),(R (R Z7122 u40 40) u74 74),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z712,(R (R Z4423 u32 32) u96 96),(R Z7751 u94 94),Z712⟩,⟨(R Z1445 u96 96),(R (R Z5436 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2503 u110 110),(R (R Z6568 u64 64) u94 94),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3355,Z7229,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,Z7400,(R u65 Z27 65)⟩,⟨(R u4 Z987 4),Z4683,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,(R (R Z5646 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z6913 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3832,Z7503,(R u65 Z218 65)⟩,⟨Z1160,(R Z5035 u79 79),Z1160,Z1160⟩,⟨(R u57 Z2097 57),(R Z5864 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2937 121),(R Z7024 u40 40),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z515,Z4224,(R Z7667 u40 40),Z515⟩,⟨Z1346,Z5293,Z1346,Z1346⟩,⟨Z2401,Z6322,Z2401,Z2401⟩,⟨(R Z3180 u64 64),(R (R Z7160 u40 40) u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z765,(R (R Z4449 u32 32) u96 96),(R Z7782 u40 40),Z765⟩,⟨(R Z1496 u94 94),(R (R (R Z5510 u32 32) u96 96) u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2585,(R Z6689 u110 110),Z2585,Z2585⟩,⟨Z3418,(R (R Z7251 u40 40) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R Z7428 u40 40),Z88⟩,⟨(R u53 Z1038 53),(R (R Z4917 u79 79) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),(R Z5704 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z6937,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z277,Z3873,(R (R Z7553 u40 40) u110 110),Z277⟩,⟨Z1189,(R (R Z5102 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2198,(R Z6026 u64 64),Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R (R Z7047 u40 40) u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4286,(R (R Z7693 u94 94) u110 110),(R u68 Z577 68)⟩,⟨Z1377,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1377,Z1377⟩,⟨Z2417,(R Z6409 u94 94),Z2417,Z2417⟩,⟨Z3244,(R Z7184 u110 110),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z851 65),(R Z4470 u103 103),(R Z7816 u64 64),(R u65 Z851 65)⟩,⟨Z1567,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1567,Z1567⟩,⟨Z2646,Z6761,Z2646,Z2646⟩,⟨Z3491,(R Z7274 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3756,(R Z7444 u94 94),(R u4 Z155 4)⟩,⟨Z1087,(R (R Z4968 u79 79) u103 103),Z1087,Z1087⟩,⟨(R Z1946 u40 40),(R (R Z5739 u103 103) u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2806,Z6969,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4069 u32 32) u79 79) u96 96),(R Z7587 u64 64),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),Z5184,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2268 u42 42),(R Z6122 u74 74),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3052,(R Z7079 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z634 78),Z4342,(R (R Z7722 u40 40) u64 64),(R u78 Z634 78)⟩,⟨Z1409,Z5396,Z1409,Z1409⟩,⟨Z2467,Z6497,Z2467,Z2467⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7201 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z908,(R (R Z4538 u103 103) u120 120),(R Z7840 u40 40),Z908⟩,⟨(R u1 Z1663 1),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2675,(R (R Z6842 u40 40) u94 94),Z2675,Z2675⟩,⟨Z3546,Z7295,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R Z7369 u64 64),(R u1 Z13 1)⟩,⟨Z966,Z4628,Z966,Z966⟩,⟨Z1761,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z6899 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3800,(R Z7476 u40 40),(R u1 Z176 1)⟩,⟨Z1129,(R (R Z5009 u79 79) u103 103),Z1129,Z1129⟩,⟨(R Z2002 u40 40),Z5826,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u57 Z2914 57),(R Z7005 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4156 u107 107),Z7641,(R u65 Z428 65)⟩,⟨Z1305,Z5256,Z1305,Z1305⟩,⟨(R Z2342 u110 110),(R Z6230 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3104 u122 122),(R (R Z7134 u74 74) u94 94),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z716,(R (R (R Z4434 u32 32) u96 96) u107 107),(R (R Z7756 u40 40) u94 94),Z716⟩,⟨Z1450,(R (R Z5440 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6600 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R Z7237 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7405 u40 40),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4696 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R (R Z5650 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6917,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3839,(R Z7511 u64 64),(R Z249 u14 14)⟩,⟨Z1164,(R Z5041 u79 79),Z1164,Z1164⟩,⟨(R u121 Z2126 121),(R Z5958 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),(R Z7030 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z4244,(R Z7675 u40 40),(R (R Z544 u79 79) u107 107)⟩,⟨Z1363,(R (R Z5314 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2405,Z6350,Z2405,Z2405⟩,⟨(R (R Z3205 u110 110) u122 122),(R (R Z7166 u64 64) u74 74),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R (R Z4454 u32 32) u96 96) u120 120),Z7788,(R (R Z781 u14 14) u32 32)⟩,⟨Z1505,(R (R Z5515 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2605,Z6716,Z2605,Z2605⟩,⟨Z3425,(R (R Z7256 u64 64) u94 94),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,Z7432,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4938 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R (R Z5720 u103 103) u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z6942 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z301,Z3877,Z7558,Z301⟩,⟨(R Z1203 u32 32),(R (R Z5119 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2212,(R Z6061 u94 94),Z2212,Z2212⟩,⟨(R u57 Z3011 57),(R (R Z7062 u40 40) u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4296,Z7700,(R u68 Z590 68)⟩,⟨Z1386,Z5355,Z1386,Z1386⟩,⟨Z2421,Z6430,Z2421,Z2421⟩,⟨Z3256,Z7189,Z3256,Z3256⟩⟩,⟨⟨Z882,Z4490,(R Z7821 u40 40),Z882⟩,⟨Z1571,(R (R Z5592 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2659,Z6788,Z2659,Z2659⟩,⟨Z3500,(R (R Z7279 u40 40) u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3762,(R (R Z7452 u64 64) u94 94),(R u68 Z160 68)⟩,⟨Z1095,(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107),Z1095,Z1095⟩,⟨Z1951,(R (R Z5748 u103 103) u120 120),Z1951,Z1951⟩,⟨(R u53 Z2810 53),(R Z6976 u40 40),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4076 u79 79),(R Z7599 u40 40),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R (R Z5209 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2282 106),(R Z6142 u74 74),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3074 u64 64),(R (R Z7089 u40 40) u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4364,(R Z7728 u110 110),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R Z1419 u32 32),Z5405,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2485,Z6526,Z2485,Z2485⟩,⟨(R (R Z3316 u96 96) u120 120),Z7212,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z915,(R Z4548 u103 103),(R (R Z7845 u64 64) u110 110),Z915⟩,⟨(R u65 Z1698 65),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,(R Z6868 u64 64),Z2681,Z2681⟩,⟨Z3566,(R Z7301 u40 40),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,(R Z7386 u40 40),(R u1 Z18 1)⟩,⟨Z970,Z4638,Z970,Z970⟩,⟨Z1787,(R (R Z5638 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u53 Z2725 53),Z6904,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3806,Z7481,(R u1 Z186 1)⟩,⟨Z1134,(R (R Z5022 u79 79) u107 107),Z1134,Z1134⟩,⟨(R (R Z2077 u103 103) u120 120),Z5835,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2920 57),Z7013,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4174 u120 120),(R Z7649 u94 94),(R (R Z462 u14 14) u42 42)⟩,⟨Z1314,(R (R Z5264 u103 103) u120 120),Z1314,Z1314⟩,⟨Z2347,Z6286,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7143 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z720,(R (R Z4440 u32 32) u96 96),(R Z7760 u94 94),Z720⟩,⟨Z1470,Z5452,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6654 u40 40),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,(R Z7242 u40 40),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z7412,Z35⟩,⟨(R u68 Z1010 68),(R Z4716 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),(R Z5661 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R Z6926 u40 40),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3858,(R Z7522 u94 94),(R Z254 u14 14)⟩,⟨Z1176,(R (R Z5047 u79 79) u120 120),Z1176,Z1176⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),Z5974,(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z2947 57),(R Z7035 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4263 u32 32) u96 96),Z7679,(R u4 Z554 4)⟩,⟨Z1367,(R Z5329 u103 103),Z1367,Z1367⟩,⟨Z2409,(R Z6362 u94 94),Z2409,Z2409⟩,⟨Z3211,(R (R Z7172 u64 64) u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4459 u32 32) u96 96),(R Z7795 u64 64),(R u78 Z799 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5519 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2610 u122 122),(R Z6730 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3443,Z7262,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,Z7436,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4951 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),(R Z5725 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2763 53),(R Z6953 u40 40),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z306,Z3881,Z7567,Z306⟩,⟨Z1211,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1211,Z1211⟩,⟨Z2248,Z6094,Z2248,Z2248⟩,⟨(R u57 Z3015 57),(R Z7070 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z614,(R (R Z4317 u32 32) u96 96),(R Z7712 u40 40),Z614⟩,⟨Z1390,(R Z5367 u103 103),Z1390,Z1390⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z6453 u94 94),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3260,Z7193,Z3260,Z3260⟩⟩,⟨⟨Z890,(R (R Z4518 u103 103) u107 107),(R Z7832 u64 64),Z890⟩,⟨Z1592,(R (R Z5596 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2663,(R Z6805 u64 64),Z2663,Z2663⟩,⟨Z3506,Z7284,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,Z7459,(R u68 Z164 68)⟩,⟨Z1105,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1105,Z1105⟩,⟨Z1963,(R (R Z5792 u107 107) u120 120),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z6983,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4100 u79 79),(R Z7606 u40 40),(R u68 Z371 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2293 u107 107),(R Z6157 u74 74),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3085,(R Z7105 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R (R Z4372 u32 32) u96 96),(R (R Z7735 u40 40) u94 94),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,⟨Z1424,(R Z5412 u120 120),Z1424,Z1424⟩,⟨Z2489,(R Z6537 u94 94),Z2489,Z2489⟩,⟨Z3323,Z7220,Z3323,Z3323⟩⟩,⟨⟨Z935,(R Z4594 u107 107),(R (R Z7851 u64 64) u110 110),Z935⟩,⟨(R Z1734 u42 42),(R (R (R Z5622 u32 32) u96 96) u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2690,(R (R Z6873 u40 40) u64 64),Z2690,Z2690⟩,⟨Z3575,(R Z7310 u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R (R Z7394 u64 64) u110 110),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z4658 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1814 u103 103),(R (R Z5642 u32 32) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2731 53),Z6908,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3827,Z7486,(R u65 Z208 65)⟩,⟨Z1151,(R (R Z5028 u79 79) u107 107),Z1151,Z1151⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5848 u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2927 57),Z7020,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z493,(R (R Z4202 u32 32) u96 96),(R Z7659 u64 64),Z493⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5283 u107 107),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2362,Z6302,Z2362,Z2362⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7152 u40 40) u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z724,(R (R Z4444 u32 32) u96 96),(R Z7766 u94 94),Z724⟩,⟨Z1484,Z5492,Z1484,Z1484⟩,⟨Z2560,(R Z6666 u40 40),Z2560,Z2560⟩,⟨Z3412,(R Z7247 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,Z7421,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),Z5691,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z6933,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z264,Z3862,(R (R Z7530 u64 64) u94 94),Z264⟩,⟨Z1180,(R (R Z5060 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2191,(R Z5989 u94 94),Z2191,Z2191⟩,⟨(R u57 Z2953 57),(R Z7041 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4272 u103 103),(R (R Z7684 u64 64) u110 110),(R u4 Z561 4)⟩,⟨Z1372,(R (R Z5344 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2413,(R Z6398 u64 64),Z2413,Z2413⟩,⟨(R Z3235 u64 64),(R Z7178 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4463 u32 32) u96 96),(R (R Z7804 u40 40) u110 110),(R u65 Z840 65)⟩,⟨Z1553,(R Z5562 u120 120),Z1553,Z1553⟩,⟨Z2634,Z6749,Z2634,Z2634⟩,⟨Z3471,Z7269,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3739,(R Z7440 u110 110),(R u4 Z149 4)⟩,⟨Z1078,(R (R Z4957 u79 79) u107 107),Z1078,Z1078⟩,⟨Z1929,(R Z5733 u103 103),Z1929,Z1929⟩,⟨(R u117 Z2787 117),Z6960,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3885,(R Z7577 u64 64),(R (R Z333 u79 79) u103 103)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5135,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2263 u42 42),(R Z6106 u74 74),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z3036 121),(R Z7075 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4328 u103 103),(R Z7718 u40 40),(R Z624 u14 14)⟩,⟨Z1394,(R (R Z5386 u107 107) u120 120),Z1394,Z1394⟩,⟨Z2454,(R Z6490 u64 64),Z2454,Z2454⟩,⟨Z3293,Z7197,Z3293,Z3293⟩⟩,⟨⟨Z899,(R Z4526 u103 103),(R (R Z7836 u40 40) u64 64),Z899⟩,⟨(R Z1601 u96 96),(R (R (R Z5601 u32 32) u96 96) u103 103),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2668,(R Z6828 u64 64),Z2668,Z2668⟩,⟨Z3534,(R (R Z7289 u64 64) u110 110),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3786,Z7465,(R u68 Z168 68)⟩,⟨Z1118,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1118,Z1118⟩,⟨(R Z1972 u110 110),(R Z5801 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2845 117),(R Z6991 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4112 u79 79),(R Z7621 u40 40),(R u68 Z378 68)⟩,⟨Z1282,(R (R Z5241 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2313,Z6174,Z2313,Z2313⟩,⟨Z3095,(R Z7113 u74 74),Z3095,Z3095⟩⟩,⟨⟨Z708,(R Z4408 u120 120),(R (R Z7742 u40 40) u94 94),Z708⟩,⟨(R Z1441 u96 96),(R (R Z5431 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2499,(R Z6549 u94 94),Z2499,Z2499⟩,⟨Z3341,Z7225,Z3341,Z3341⟩⟩,⟨⟨Z945,(R (R Z4608 u107 107) u120 120),Z945,Z945⟩,⟨(R u106 Z1740 106),(R (R Z5626 u32 32) u96 96),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2706,(R Z6883 u64 64),Z2706,Z2706⟩,⟨Z3581,Z7344,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3587,(R (R Z7361 u64 64) u94 94),(R u1 Z9 1)⟩,⟨Z958,(R Z4620 u107 107),Z958,Z958⟩,⟨Z1750,(R (R Z5631 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2716,(R (R Z6895 u40 40) u74 74),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z173 68),Z3794,(R Z7473 u64 64),(R u68 Z173 68)⟩,⟨(R Z1126 u94 94),(R (R Z5004 u79 79) u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1998 u40 40),(R Z5819 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2882 u40 40),(R Z6999 u94 94),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4138 u32 32) u96 96),(R Z7632 u64 64),(R u1 Z398 1)⟩,⟨Z1299,(R (R Z5246 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2321,Z6222,Z2321,Z2321⟩,⟨(R Z3100 u122 122),(R Z7126 u74 74),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z713,(R (R Z4424 u32 32) u96 96),(R (R Z7753 u64 64) u94 94),Z713⟩,⟨(R Z1446 u96 96),(R (R Z5437 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2504 u110 110),(R Z6577 u40 40),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3357,(R Z7232 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7401 u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),Z4690,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6914,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R Z7506 u40 40),(R u65 Z219 65)⟩,⟨Z1161,(R Z5036 u79 79),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5872,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2938 121),(R Z7025 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z517,Z4228,(R Z7672 u64 64),Z517⟩,⟨Z1347,Z5296,Z1347,Z1347⟩,⟨Z2402,(R Z6326 u40 40),Z2402,Z2402⟩,⟨(R Z3181 u64 64),(R (R Z7161 u40 40) u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z767,(R (R Z4450 u32 32) u96 96),(R (R Z7783 u40 40) u110 110),Z767⟩,⟨(R Z1497 u94 94),(R (R (R Z5512 u32 32) u96 96) u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2598,(R Z6705 u64 64),Z2598,Z2598⟩,⟨Z3420,(R Z7252 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3722,Z7429,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z5705,Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6938,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,Z3874,(R Z7554 u40 40),Z281⟩,⟨Z1192,(R (R Z5115 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2204,(R Z6030 u74 74),Z2204,Z2204⟩,⟨(R u57 Z3002 57),(R Z7050 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4288,(R Z7695 u94 94),(R u68 Z580 68)⟩,⟨Z1378,(R (R Z5349 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2418,Z6422,Z2418,Z2418⟩,⟨Z3245,Z7185,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z854 65),(R Z4478 u107 107),(R Z7818 u40 40),(R u65 Z854 65)⟩,⟨Z1568,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1568,Z1568⟩,⟨Z2648,Z6762,Z2648,Z2648⟩,⟨Z3493,Z7275,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3758,(R (R Z7447 u40 40) u94 94),(R u4 Z156 4)⟩,⟨Z1088,(R (R Z4975 u79 79) u120 120),Z1088,Z1088⟩,⟨(R Z1947 u40 40),(R Z5740 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2807 53),(R Z6970 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4070 u32 32) u79 79) u96 96),(R (R Z7591 u40 40) u94 94),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R (R Z5195 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2279 106),(R Z6126 u74 74),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3068,(R Z7080 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u78 Z635 78),Z4344,Z7724,(R u78 Z635 78)⟩,⟨Z1410,Z5398,Z1410,Z1410⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6509 u40 40),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨(R Z3313 u96 96),Z7204,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z911,(R (R Z4540 u103 103) u120 120),(R (R Z7841 u40 40) u64 64),Z911⟩,⟨(R u65 Z1689 65),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R (R Z6847 u64 64) u94 94),Z2677,Z2677⟩,⟨Z3547,Z7296,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R Z7382 u64 64),(R u1 Z14 1)⟩,⟨Z967,Z4630,Z967,Z967⟩,⟨Z1765,(R (R Z5635 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R (R Z6900 u64 64) u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3801,(R Z7477 u40 40),(R u1 Z180 1)⟩,⟨Z1130,(R (R Z5010 u79 79) u103 103),Z1130,Z1130⟩,⟨Z2003,(R Z5828 u120 120),Z2003,Z2003⟩,⟨(R u57 Z2916 57),Z7006,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4160,(R Z7642 u64 64),(R u65 Z430 65)⟩,⟨Z1310,(R (R Z5259 u103 103) u107 107),Z1310,Z1310⟩,⟨(R Z2344 u110 110),(R Z6253 u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7135 u74 74) u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z717,(R (R (R Z4436 u32 32) u96 96) u107 107),(R (R Z7757 u40 40) u94 94),Z717⟩,⟨Z1452,(R (R Z5441 u32 32) u96 96),Z1452,Z1452⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6630 u40 40),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z7238 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,Z7408,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z4698,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6921,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3840,(R Z7512 u94 94),(R Z250 u14 14)⟩,⟨Z1169,(R Z5042 u79 79),Z1169,Z1169⟩,⟨(R u121 Z2128 121),Z5962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),(R Z7031 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4252,(R Z7676 u40 40),(R (R Z545 u79 79) u107 107)⟩,⟨Z1364,Z5322,Z1364,Z1364⟩,⟨Z2406,Z6354,Z2406,Z2406⟩,⟨(R (R (R Z3207 u94 94) u110 110) u122 122),(R (R (R Z7169 u64 64) u74 74) u110 110),(R (R (R Z3207 u94 94) u110 110) u122 122),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z4456 u32 32) u96 96) u120 120),Z7789,(R (R Z782 u14 14) u32 32)⟩,⟨Z1507,(R (R Z5516 u32 32) u96 96),Z1507,Z1507⟩,⟨(R Z2607 u122 122),Z6720,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3427,Z7258,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R Z7433 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5721 u103 103) u107 107) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),Z6943,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z302,Z3878,(R Z7560 u64 64),Z302⟩,⟨Z1205,(R (R Z5120 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2214,Z6074,Z2214,Z2214⟩,⟨(R u57 Z3012 57),(R Z7066 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4298 u120 120),Z7703,(R u68 Z592 68)⟩,⟨Z1387,Z5356,Z1387,Z1387⟩,⟨Z2430,Z6442,Z2430,Z2430⟩,⟨Z3257,Z7190,Z3257,Z3257⟩⟩,⟨⟨Z885,(R Z4498 u120 120),(R (R Z7822 u40 40) u64 64),Z885⟩,⟨Z1572,(R (R Z5593 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2660,Z6790,Z2660,Z2660⟩,⟨Z3501,(R Z7280 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3763,(R Z7455 u40 40),(R u68 Z161 68)⟩,⟨Z1098,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1098,Z1098⟩,⟨Z1954,(R (R Z5749 u103 103) u120 120),Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z6979,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4080 u79 79) u103 103),Z7602,(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5210,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2284 106),(R (R Z6145 u40 40) u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3075 u64 64),(R (R Z7091 u74 74) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R Z4369 u32 32) u96 96),(R (R Z7729 u64 64) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R Z1420 u32 32),(R Z5408 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2486,(R Z6530 u64 64),Z2486,Z2486⟩,⟨Z3317,Z7216,Z3317,Z3317⟩⟩,⟨⟨Z916,(R Z4550 u103 103),(R Z7847 u64 64),Z916⟩,⟨(R u65 Z1700 65),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,(R Z6869 u40 40),Z2683,Z2683⟩,⟨Z3568,(R Z7303 u110 110),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3603,(R (R Z7387 u40 40) u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z4644,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1788,Z1788⟩,⟨(R u53 Z2726 53),Z6905,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3808,(R Z7482 u64 64),(R u65 Z202 65)⟩,⟨Z1135,(R (R (R Z5025 u79 79) u107 107) u120 120),Z1135,Z1135⟩,⟨(R Z2078 u103 103),Z5837,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2921 57),(R Z7015 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4184,(R (R Z7651 u64 64) u94 94),(R Z464 u42 42)⟩,⟨Z1316,(R Z5266 u103 103),Z1316,Z1316⟩,⟨Z2350,(R Z6290 u64 64),Z2350,Z2350⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7144 u64 64) u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z721,(R (R Z4441 u32 32) u96 96),(R (R Z7762 u64 64) u94 94),Z721⟩,⟨Z1471,(R (R Z5455 u103 103) u107 107),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6657 u40 40) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,Z7243,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3680,Z7415,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4722,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),(R Z5678 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),(R Z6928 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3859,(R (R Z7525 u40 40) u94 94),(R u78 Z256 78)⟩,⟨Z1177,(R Z5048 u79 79),Z1177,Z1177⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z5978,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 Z2948 57),(R Z7036 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4264 u32 32) u96 96),(R Z7681 u64 64),(R u4 Z555 4)⟩,⟨Z1368,(R (R Z5340 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2410,(R Z6377 u40 40),Z2410,Z2410⟩,⟨(R Z3232 u64 64),Z7173,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4460 u32 32) u96 96),(R Z7796 u64 64),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5520 u32 32) u96 96),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R Z2611 u122 122),(R Z6740 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3465,Z7263,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3735,Z7437,(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),(R (R Z5728 u103 103) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),Z6957,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3882,(R Z7568 u94 94),(R Z328 u79 79)⟩,⟨(R Z1229 u96 96),(R (R Z5124 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2249,(R Z6098 u64 64),Z2249,Z2249⟩,⟨(R u121 Z3026 121),(R Z7071 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z615,(R (R Z4318 u32 32) u96 96),Z7713,Z615⟩,⟨Z1391,(R Z5368 u103 103),Z1391,Z1391⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6470 u40 40),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3261,Z7194,Z3261,Z3261⟩⟩,⟨⟨Z892,(R (R Z4520 u103 103) u107 107),(R (R Z7833 u40 40) u110 110),Z892⟩,⟨Z1594,(R (R Z5597 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2665,Z6816,Z2665,Z2665⟩,⟨Z3527,Z7285,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3780,(R Z7460 u64 64),(R u68 Z165 68)⟩,⟨Z1108,(R (R (R (R Z4987 u32 32) u79 79) u96 96) u120 120),Z1108,Z1108⟩,⟨Z1966,(R Z5795 u107 107),Z1966,Z1966⟩,⟨(R u53 Z2821 53),(R Z6986 u40 40),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4104 u79 79),(R Z7617 u64 64),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z6162 u74 74),Z2295,Z2295⟩,⟨Z3086,(R (R Z7106 u64 64) u74 74),Z3086,Z3086⟩⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),Z4374,(R (R Z7737 u94 94) u110 110),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,⟨Z1429,(R (R Z5418 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2490,(R Z6541 u94 94),Z2490,Z2490⟩,⟨Z3331,(R Z7221 u40 40),Z3331,Z3331⟩⟩,⟨⟨Z938,(R Z4596 u107 107),(R Z7852 u64 64),Z938⟩,⟨(R Z1736 u42 42),(R (R (R Z5623 u32 32) u96 96) u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2694,(R Z6877 u64 64),Z2694,Z2694⟩,⟨Z3577,(R Z7333 u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7396 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z4672,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1815 u107 107),(R (R (R Z5643 u32 32) u96 96) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2732 53),Z6909,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R Z7487 u64 64),(R u65 Z212 65)⟩,⟨Z1153,(R Z5029 u79 79),Z1153,Z1153⟩,⟨(R Z2082 u120 120),Z5854,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2928 57),(R Z7021 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z505,(R (R Z4204 u32 32) u96 96),(R Z7661 u40 40),Z505⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5285,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6306,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3158,(R Z7153 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z725,(R (R Z4446 u32 32) u96 96),(R (R Z7767 u64 64) u94 94),Z725⟩,⟨Z1485,Z5494,Z1485,Z1485⟩,⟨Z2576,(R (R Z6669 u40 40) u64 64),Z2576,Z2576⟩,⟨Z3413,(R Z7248 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,(R Z7422 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R Z4910 u79 79) u103 103),Z1023,Z1023⟩,⟨(R u68 Z1860 68),Z5696,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z6934,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3863,(R Z7540 u40 40),(R u78 Z268 78)⟩,⟨Z1181,(R (R Z5075 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2193,Z6002,Z2193,Z2193⟩,⟨(R u57 Z2955 57),(R Z7042 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4278 u107 107),(R Z7686 u64 64),(R u4 Z563 4)⟩,⟨Z1373,(R (R Z5345 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2414,(R Z6400 u64 64),Z2414,Z2414⟩,⟨Z3237,Z7179,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4464 u32 32) u96 96),(R Z7805 u40 40),(R u65 Z843 65)⟩,⟨Z1564,(R Z5573 u120 120),Z1564,Z1564⟩,⟨Z2635,(R Z6754 u94 94),Z2635,Z2635⟩,⟨Z3472,(R Z7271 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3741,Z7441,(R u4 Z152 4)⟩,⟨Z1079,(R Z4959 u79 79),Z1079,Z1079⟩,⟨Z1931,(R (R Z5734 u103 103) u120 120),Z1931,Z1931⟩,⟨(R u117 Z2788 117),Z6962,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z334,Z3886,Z7579,Z334⟩,⟨(R (R Z1233 u96 96) u120 120),Z5136,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2264 u42 42),(R Z6110 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3038 121),(R (R Z7076 u40 40) u74 74),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4334 u107 107),(R (R Z7719 u40 40) u110 110),(R u78 Z631 78)⟩,⟨Z1397,(R Z5388 u107 107),Z1397,Z1397⟩,⟨Z2455,(R Z6492 u64 64),Z2455,Z2455⟩,⟨Z3296,(R Z7198 u110 110),Z3296,Z3296⟩⟩,⟨⟨Z901,(R Z4530 u103 103),(R (R Z7837 u40 40) u110 110),Z901⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R Z5602 u32 32) u96 96) u103 103),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2670,(R Z6833 u40 40),Z2670,Z2670⟩,⟨Z3540,Z7290,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3787,Z7466,(R u68 Z169 68)⟩,⟨Z1121,(R Z4994 u79 79),Z1121,Z1121⟩,⟨(R Z1974 u110 110),(R (R Z5812 u107 107) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2847 117),(R Z6992 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4116 u79 79),(R (R Z7622 u40 40) u64 64),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z5242 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2316,(R Z6193 u94 94),Z2316,Z2316⟩,⟨Z3096,(R Z7115 u74 74),Z3096,Z3096⟩⟩,⟨⟨Z709,Z4416,(R (R Z7747 u64 64) u94 94),Z709⟩,⟨(R Z1442 u96 96),(R (R (R Z5432 u32 32) u96 96) u103 103),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2500,(R Z6557 u94 94),Z2500,Z2500⟩,⟨Z3351,(R Z7226 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z950,(R Z4610 u107 107),Z950,Z950⟩,⟨(R u106 Z1743 106),(R (R Z5627 u32 32) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2707,(R Z6884 u74 74),Z2707,Z2707⟩,⟨Z3582,(R Z7347 u40 40),Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38835 ok38835)
