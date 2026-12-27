import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s30456 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 90117) (lf 90117)) (node (lf 105014032031887) (lf 1026916381008625710) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685025441) (lf 7305550241306580729868) (lf 12685025441) (lf 12685025441)) (node (lf 130307497435301) (lf 7969840199041750106134) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7379454317793767374980) (lf 98965107228724) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825606697) (lf 14227767374) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 7010609501709550452748) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 7305658338692754096160) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 12482723868) (lf 14026940557) (lf 14026940557)) (node (lf 105015105904783) (lf 1022405085873045518) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586627) (lf 7231871352502177021966) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 990888686185218086) (lf 1007707) (lf 1007707))) (node (node (lf 14563942553) (lf 954849990877544478) (lf 14563942553) (lf 14563942553)) (node (lf 11437512784544570687510) (lf 124809335013408) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 12691900403601361141784) (lf 7010510426915794632724) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3391797) (lf 7969885260326791331908) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 1319071) (lf 116560312827956) (lf 1319071) (lf 1319071)) (node (lf 14161600707) (lf 7969660049559096819724) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 7969714100451206758426) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 14227767303) (lf 1155085) (lf 1155085)) (node (lf 3959775267) (lf 14227996756) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 1044949472155140108) (lf 14698504331) (lf 14698504331)) (node (lf 974899) (lf 7674674284960909033504) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 1026938369496236060) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 1022418280415428628) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610133) (lf 1044942875219492878) (lf 64327403610133) (lf 64327403610133)) (node (lf 3293449) (lf 7674674293757002055728) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 10604232734) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 127558583894054) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020317460381850) (lf 7010609506107596963860) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3350935))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 963872580610670650) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377247941) (lf 7674539165976971395084) (lf 125908377247941) (lf 125908377247941)) (node (lf 909355) (lf 7674674281662374150170) (lf 909355) (lf 909355))) (node (node (lf 43432789811215) (lf 126452763705446) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403915789) (lf 15301738596) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 5682272792713718054926) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 1044939577892519968) (lf 1859795) (lf 1859795))) (node (node (lf 954862087250813060) (lf 774706002561171486) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 837768498751226002) (lf 1022420479572934678) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134705007206549) (lf 5903651739295679725588) (lf 134705007206549) (lf 134705007206549)) (node (lf 3326229) (lf 7969930285327948841008) (lf 3326229) (lf 3326229))) (node (node (lf 33537319477261) (lf 11543642156) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 1022424880169648188) (lf 33539064438813) (lf 33539064438813)) (node (lf 1576309353374924830) (lf 127558113984532) (lf 1576309353374924830) (lf 1576309353374924830)) (lf 3440973))) (node (node (node (lf 598041) (lf 963857190736281630) (lf 598041) (lf 598041)) (node (lf 88859811084653856798556166) (lf 102263038083130) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 7231862344203410636812) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056395) (lf 1044953871141240858) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 981879282806915100) (lf 1140973581) (lf 1140973581)) (node (lf 130304812884109) (lf 1022418279878557708) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 6125039686479826386958) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 6936723459416915230756) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410071) (lf 7822257243650597011486) (lf 3825410071) (lf 3825410071)) (node (lf 101716973625493) (lf 127558583795738) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 7231844334202947633172) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227941) (lf 7674701321951836094524) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 112161863598126) (lf 2080595991) (lf 2080595991)) (node (lf 8523341855) (lf 127558584156230) (lf 8523341855) (lf 8523341855)) (node (lf 811043) (lf 1044923084546768918) (lf 811043) (lf 811043)) (lf 3342681)))) (node (node (node (node (lf 155655) (lf 3539303) (lf 155655) (lf 155655)) (node (lf 855771900802187414) (lf 11677974574) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1515697) (lf 1044913188270882828) (lf 1515697) (lf 1515697)) (node (lf 8707908163813707907236) (lf 7969849206241004863510) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5033271307) (lf 12483338298) (lf 5033271307) (lf 5033271307)) (node (lf 15637749927) (lf 117656200593486) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 990895281510252556) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 1044926383752790048) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 13690830876) (lf 1204243) (lf 1204243)) (node (lf 7010555477762724118670) (lf 1022418280012775438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916739) (lf 6936768483318561112078) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 7674674288259443916838) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 32437673631771) (lf 117658348077086) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 1022408385884373028) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 6936768486617095995412) (lf 14564384921) (lf 14564384921)) (node (lf 3359031) (lf 1044953873959813188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 6124994649384040972300) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 6494001596149522546714) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000833945388945089052676) (lf 14362001413) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550774955) (lf 119861129461846) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 5682263785514463297550) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 7010609512704666730528) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 119854284357660) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 1022431474555158548) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237843) (lf 1044943974731137038) (lf 121510599237843) (lf 121510599237843)) (node (lf 3260685) (lf 7231970450385677025328) (lf 3260685) (lf 3260685))) (node (node (lf 981886983952621714) (lf 98967589650476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399648923) (lf 846773495223779376) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832804045) (lf 990895282047123476) (lf 14832804045) (lf 14832804045)) (lf 3195205))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 12482887738) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 6125039685380314759180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133264657432618) (lf 7969840201240773361690) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723237347941498886) (lf 1089656) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 90673421238057828838834188) (lf 15436021862) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 6936651389728249266190) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 990899680899006496) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 774706005782396958) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538930286613) (lf 124809334931478) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002018649834406036) (lf 6936669407425293664276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277079) (lf 7010609525898806263864) (lf 3277079) (lf 3277079))) (node (node (lf 18144022454295) (lf 6862999539014284247086) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685107373) (lf 124809335242812) (lf 12685107373) (lf 12685107373)) (node (lf 14832836769) (lf 7010456384819777716246) (lf 14832836769) (lf 14832836769)) (lf 3260753))) (node (node (node (lf 1253511) (lf 86870345105438) (lf 1253511) (lf 1253511)) (node (lf 127005338427555) (lf 116561923440716) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035945575395639430) (lf 7969741114352389636108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194661) (lf 6789140497428692369440) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 11677319196) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 1022421578413490188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 7010483402019495477262) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800679) (lf 7674638258362913259556) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 102265185058846) (lf 5972893717) (lf 5972893717)) (node (lf 134702322458773) (lf 1022413883174158368) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 990879888884105236) (lf 118211661586583) (lf 118211661586583)) (node (lf 3309863) (lf 1044942878306500668) (lf 3309863) (lf 3309863))) (node (node (lf 34636696838159) (lf 11677581358) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 124809335406672) (lf 12819226783) (lf 12819226783)) (node (lf 1859747) (lf 6936723451720333836310) (lf 1859747) (lf 1859747)) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3539307) (lf 286731) (lf 286731)) (node (lf 10625473221738958618640) (lf 112162266251316) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1597507) (lf 6051198665889813790732) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 127558114000918) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11476770955) (lf 981896877879017548) (lf 11476770955) (lf 11476770955)) (node (lf 12416589993) (lf 917582) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 990896381021896716) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 7231916398394055458848) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 7516831772) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 1022435872199081998) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 990888684574605326) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 7969840207837843128358) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 981871588641816606) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279119913) (lf 1022431475628900388) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 990888684977258516) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 127558114394182) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 12080513076) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 990874390789013516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541542600) (lf 990883187821690906) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835723) (lf 117656804900950) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745452171) (lf 14362280022) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 6789068429939049660430) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 7969840204539308245024) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840614172431630340) (lf 15301640220) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959857203) (lf 138003474448404) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237829) (lf 5903633724897170210836) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260687) (lf 990895283926171696) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 112161729380396) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029098) (lf 138003474677808) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107619359) (lf 990896381558767636) (lf 6107619359) (lf 6107619359)) (lf 3342661))) (node (node (node (lf 1368199) (lf 9060335644) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 119859250413626) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 7010483400919983849484) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941707) (lf 7969849208440028119066) (lf 1941707) (lf 1941707))) (node (node (lf 96217938927759) (lf 1106046) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915460059277) (lf 1032312) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 990874390923231246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564565) (lf 990900780410650656) (lf 7852564565) (lf 7852564565))) (node (node (lf 711652314142883974) (lf 95668115193886) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93091568025198314593337364) (lf 1130500273828397082) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 990876590349172756) (lf 1761367) (lf 1761367)) (node (lf 3490077) (lf 7674701319752812838968) (lf 3490077) (lf 3490077))) (node (node (lf 18144022421519) (lf 810743598894448686) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 120959030550590) (lf 1564735) (lf 1564735)) (node (lf 1777873) (lf 6493974572352735019030) (lf 1777873) (lf 1777873)) (lf 3424597))) (node (node (node (lf 1384581) (lf 981879285692973100) (lf 1384581) (lf 1384581)) (node (lf 1035923583082487942) (lf 125358016593996) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286983) (lf 7010555458514021908492) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 7969732118148251156512) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 954862082686615580) (lf 5436088337) (lf 5436088337)) (node (lf 34637904994343) (lf 1022435872064864268) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432081) (lf 990879888481452046) (lf 14027432081) (lf 14027432081)) (node (lf 974951) (lf 990893084097576996) (lf 974951) (lf 974951))) (node (node (lf 10268893333) (lf 918821193455861790) (lf 10268893333) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 855771896774901792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068054) (lf 6936714443421567451156) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3522861) (lf 127558114312252) (lf 3522861) (lf 3522861))) (node (node (lf 88521357615255) (lf 954858786970566702) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564861) (lf 127558584303704) (lf 1564861) (lf 1564861)) (node (lf 107598678076771388835266596) (lf 1044926383081701398) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297054836638023696) (lf 98964100202548) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13356277955) (lf 6936642381429482881036) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 6936696432321592819738) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624270987) (lf 1089614) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 7969885229540465754124) (lf 13758980291) (lf 13758980291)) (node (lf 1657386792662171696) (lf 990888685782564896) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403111059) (lf 116556286296092) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 1022405086275698708) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972369477) (lf 7674701296663068655630) (lf 48933972369477) (lf 48933972369477)) (node (lf 3178761) (lf 7969930279830390702118) (lf 3178761) (lf 3178761))) (node (node (lf 120407194820755) (lf 10604118046) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 1022420480646676518) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 7674674278363839266836) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3522875))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 918836586618650682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 6493947545257412608012) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108407095464) (lf 7674638252865355120666) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7527046280383705464964) (lf 14630469639) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 14630649946) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 7305577264003856629774) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 7305766425083811184672) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 983068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 1022405086409916438) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 7010438369321756573716) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195157) (lf 7674728336952530599984) (lf 3195157) (lf 3195157))) (node (node (lf 33537051025429) (lf 117659287601196) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227823600260169882) (lf 1022431476971077688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523538511) (lf 7969876226739257507860) (lf 8523538511) (lf 8523538511)) (lf 3260743))) (node (node (node (lf 204817) (lf 229383) (lf 204817) (lf 204817)) (node (lf 8412526040113556504708) (lf 126456320278586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 990879888347234316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 1044942876024799258) (lf 1958091) (lf 1958091))) (node (node (lf 783705509597364358) (lf 86869471903772) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915728511117) (lf 1022405085738827788) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 6493947546356924235790) (lf 5436465223) (lf 5436465223)) (node (lf 16443547829) (lf 1044949473497317408) (lf 16443547829) (lf 16443547829))) (node (node (lf 963857191810515078) (lf 810734802398773278) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103915996995733) (lf 1022431474957811738) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 6493974571253223391252) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 7969930289725995352120) (lf 3277089) (lf 3277089))) (node (node (lf 2214846479) (lf 837765196256067630) (lf 2214846479) (lf 2214846479)) (node (lf 69823216705583) (lf 127558584139844) (lf 69823216705583) (lf 69823216705583)) (node (lf 120960776274080) (lf 7231844335302459260950) (lf 120960776274080) (lf 120960776274080)) (lf 3211609))) (node (node (node (lf 1646737) (lf 95666572345390) (lf 1646737) (lf 1646737)) (node (lf 3288670247) (lf 112158642733132) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 7231952416195958210572) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 6789149504627947126816) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456911) (lf 102259816349724) (lf 11879456911) (lf 11879456911)) (node (lf 91277957943850287122169894) (lf 1022398488803180558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107603027) (lf 1044925283033186318) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 127558114115620) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805780629) (lf 10603839518) (lf 10805780629) (lf 10805780629)) (node (lf 4228325399) (lf 1022425977802244128) (lf 4228325399) (lf 4228325399)) (node (lf 1777753) (lf 990882087907393556) (lf 1777753) (lf 1777753)) (node (lf 3244337) (lf 7969930293024530235454) (lf 3244337) (lf 3244337))) (node (node (lf 105014166282391) (lf 119858445107246) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564849) (lf 6124958620587021942796) (lf 1564849) (lf 1564849)) (node (lf 134705812644037) (lf 6936804516513626652694) (lf 134705812644037) (lf 134705812644037)) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (node (lf 105014031999119) (lf 11677859886) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548465) (lf 7674485122781442850828) (lf 1548465) (lf 1548465)) (node (lf 134705543946405) (lf 990895282181341206) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1138699) (lf 102263507501114) (lf 1138699) (lf 1138699)) (node (lf 11342766245) (lf 116556688949326) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 7231970430594467725324) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 7674593220167616217120) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 102263037575196) (lf 14027071633) (lf 14027071633)) (node (lf 105015105872015) (lf 1022407284896333838) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586579) (lf 7305658328797149446158) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 1044931881713664038) (lf 1007675) (lf 1007675))) (node (node (lf 14564139161) (lf 8043744273325080887326) (lf 14564139161) (lf 14564139161)) (node (lf 11437512784544167936022) (lf 138003474546720) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 14564384981) (lf 7674593213570546450452) (lf 14564384981) (lf 14564384981)) (node (lf 3424565) (lf 990900782826569796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 1319057) (lf 117659824472116) (lf 1319057) (lf 1319057)) (node (lf 8338874188302428700867) (lf 990873291277369356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 990879889286758426) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 24740957921293) (lf 14228185172) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959775243) (lf 116556689178708) (lf 3959775243) (lf 3959775243)) (node (lf 981896882577490058) (lf 990910674673270796) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 7969822190140798730272) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 117655797940252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702697) (lf 1022420479438716948) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486623812) (lf 7674737325460087685134) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326217) (lf 990893084902883376) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868939) (lf 95669054717996) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 1022418282294476848) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853205) (lf 7231970434992514236436) (lf 14832853205) (lf 14832853205)) (lf 3547567))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 981886979388588090) (lf 125905424130211) (lf 125905424130211)) (node (lf 7822338331541218279556) (lf 7969687071156861091852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811083) (lf 990893083426488346) (lf 811083) (lf 811083))) (node (node (lf 43433863667727) (lf 126452897923174) (lf 43433863667727) (lf 43433863667727)) (node (lf 90673421238059478307651620) (lf 15301804132) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 5903633721598635327502) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 7305793446681575456800) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 7895981169550786134046) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1022425977131155478) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 6125012668180596998164) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162391) (lf 990906279042613296) (lf 3162391) (lf 3162391))) (node (node (lf 33537050976269) (lf 11543707692) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 1022425979681292348) (lf 33538661785629) (lf 33538661785629)) (node (lf 1576329144852725790) (lf 5903651740395191353366) (lf 1576329144852725790) (lf 1576329144852725790)) (lf 3457357))) (node (node (node (lf 598057) (lf 981871589245796382) (lf 598057) (lf 598057)) (node (lf 96218610196643) (lf 12483280954) (lf 96218610196643) (lf 96218610196643)) (node (lf 963880284776317062) (lf 7674584201973245181964) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056363) (lf 127558114033690) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 94566053412892) (lf 2214731791) (lf 2214731791)) (node (lf 6936768500368374268044) (lf 846753702403866636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523156041) (lf 6493974567954688507918) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147495) (lf 1044926384021225508) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893719) (lf 7896044219945569435678) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025317) (lf 1022407286104293408) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 7305631310497920057364) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260709) (lf 990896384243122236) (lf 3260709) (lf 3260709))) (node (node (lf 34636696870927) (lf 954858784151945262) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216607263) (lf 972891875365814352) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876195) (lf 6125057705276382412822) (lf 1876195) (lf 1876195)) (lf 3391835)))) (node (node (node (node (lf 286727) (lf 3359083) (lf 286727) (lf 286727)) (node (lf 855771900802187406) (lf 837768491972378676) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1515681) (lf 5534689831825006821388) (lf 1515681) (lf 1515681)) (node (lf 9003056068993060733092) (lf 990896381692985366) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812062219) (lf 112159112151116) (lf 1812062219) (lf 1812062219)) (node (lf 11879653541) (lf 14630469710) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 1044938477038698508) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 6789194540624220913696) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 112158642372636) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1022420479036063758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 7010555459613533536270) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 1044936279760240678) (lf 3162371) (lf 3162371))) (node (node (lf 50029859676187) (lf 963857190132301854) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639541) (lf 1022413883442593828) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 7010555462912068419604) (lf 14564368585) (lf 14564368585)) (node (lf 3424567) (lf 127558114377796) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 1026919679543509044) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 6493929530858903093260) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 6789149501329412243482) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 14362386518) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 981902374967394390) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 5903624714399380570126) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056437) (lf 7231970441589584003104) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 119854821228572) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 972858890016981012) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307530437) (lf 990906276760911886) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293453) (lf 7305757426680649449520) (lf 3293453) (lf 3293453))) (node (node (lf 981886983952621706) (lf 810742499382820908) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916399583387) (lf 1130506872374657072) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510666338508) (lf 1044938477575569428) (lf 121510666338508) (lf 121510666338508)) (lf 3227973))) (node (node (node (lf 581639) (lf 86870478536732) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 102263037739066) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167501956) (lf 6493974566855176880140) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958125) (lf 990895282449776666) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723245044590043142) (lf 8926511224) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318390292645) (lf 15436071014) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 7010438366023221690382) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121131109) (lf 1044942876427452448) (lf 8121131109) (lf 8121131109))) (node (node (lf 118207768879251) (lf 6862972508620426952734) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638464533) (lf 127558583762966) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 7010456383720266088468) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293463) (lf 7674692312553558081592) (lf 3293463) (lf 3293463))) (node (node (lf 18144022454287) (lf 810743595673223214) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665325) (lf 138003474776124) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810641) (lf 990876590483390486) (lf 1810641) (lf 1810641)) (lf 3342673))) (node (node (node (lf 1384583) (lf 86870479323166) (lf 1384583) (lf 1384583)) (node (lf 783718705347707014) (lf 954875279644983372) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1646665) (lf 990883186882166796) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 6936714450018637217824) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 95665967710236) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 1022425976460066828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 7305631307199385174030) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800663) (lf 990888686051000356) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 837756400565698590) (lf 3825475609) (lf 3825475609)) (node (lf 6936804533563976614036) (lf 1022418281220735008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1044923084412551188) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375405) (lf 7674737350748855124028) (lf 3375405) (lf 3375405))) (node (node (lf 2080563215) (lf 95665967972398) (lf 2080563215) (lf 2080563215)) (node (lf 105015911243935) (lf 127558584238160) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876069) (lf 7231871356900223533078) (lf 1876069) (lf 1876069)) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 10625473221738958618640) (lf 963869282075787316) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294659) (lf 6124985642184786214924) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 6125039693076896153626) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 13624254603) (lf 13691297868) (lf 13624254603) (lf 13624254603)) (node (lf 15637815465) (lf 983118) (lf 15637815465) (lf 15637815465)) (node (lf 5167996995) (lf 1044939576550342668) (lf 5167996995) (lf 5167996995)) (node (lf 16040911023) (lf 7305703374689027883040) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 8053702684) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959233624260750) (lf 127558583697422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569923) (lf 7010609502809062080526) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 7674701309857208188966) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707979) (lf 125354929586206) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622761) (lf 127558583877668) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388194831515674) (lf 6936804515414115024916) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440955) (lf 1044953874765119568) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 12080578612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 1044917586317459468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542568) (lf 1044926383350136858) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112711552868493) (lf 119855693889626) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550758563) (lf 117656200872022) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 6936642382528994508814) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 990895282852429856) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371656237060) (lf 15435874332) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 483379) (lf 127558583746580) (lf 483379) (lf 483379)) (node (lf 134705007239381) (lf 6493929535256949604372) (lf 134705007239381) (lf 134705007239381)) (node (lf 3293455) (lf 1044938479454617648) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 11543363628) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150620029082) (lf 127558583975984) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523571279) (lf 1044939577087213588) (lf 8523571279) (lf 8523571279)) (lf 3162439))) (node (node (node (lf 1630343) (lf 9060679708) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 981886981804605498) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 7305631306099873546252) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 990896381961420826) (lf 1941675) (lf 1941675))) (node (node (lf 96217938911371) (lf 810734797835190300) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511141) (lf 1022398488668962828) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 1044917586451677198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852564533) (lf 1044943975939096608) (lf 7852564533) (lf 7852564533))) (node (node (lf 7895918115861830975622) (lf 783713205037154334) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 1022420479841370138) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401683) (lf 1044919785877618708) (lf 5973401683) (lf 5973401683)) (node (lf 3178785) (lf 7674728341350577111096) (lf 3178785) (lf 3178785))) (node (node (lf 34636831121431) (lf 837765193437495342) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228341807) (lf 124809335259198) (lf 4228341807) (lf 4228341807)) (node (lf 14564335777) (lf 6789122477532624715798) (lf 14564335777) (lf 14564335777)) (lf 3473749))) (node (node (node (lf 1646725) (lf 11543814188) (lf 1646725) (lf 1646725)) (node (lf 1035923583015338118) (lf 126457528238156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 7674638245168773726220) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 990882088712699936) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 98964099989532) (lf 5436219409) (lf 5436219409)) (node (lf 26941189316623) (lf 124809334849548) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912656949392) (lf 1044923084009897998) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577781975) (lf 1044936279626022948) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 112160789856286) (lf 10805780631) (lf 10805780631)) (node (lf 9002857884217955877012) (lf 1022421579755667488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 7231862348601457147924) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3359023) (lf 7674728344649111994430) (lf 3359023) (lf 3359023))) (node (node (lf 88521357615247) (lf 117659421818926) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819308721) (lf 15571116252) (lf 12819308721) (lf 12819308721)) (node (lf 134706081112293) (lf 6936768487716607623190) (lf 134706081112293) (lf 134706081112293)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 1297054836503805968) (lf 12080234548) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13624713411) (lf 7010429357724455305228) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 7010483408616565243930) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476885643) (lf 9060728910) (lf 11476885643) (lf 11476885643)) (node (lf 3154485291) (lf 119860995244116) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 990900779068473356) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510795824) (lf 1044931881311010848) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 14227767324) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 1022407285298987028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369429) (lf 990896381156114446) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 127558114132006) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776331) (lf 86869875228702) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638710399003) (lf 1022421580158320678) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020867820241050) (lf 7969822183543728963604) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3244349))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 112162668904506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 6789095450437302304780) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 990888685379911706) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 15301910628) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538393350181) (lf 14630715482) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 7674512145478718750734) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 7674701306558673305632) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 8456699932) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12148170899) (lf 1022407285433204758) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 7969669061156398088212) (lf 134704738771093) (lf 134704738771093)) (node (lf 3227925) (lf 7969876242132420296752) (lf 3227925) (lf 3227925))) (node (node (lf 33537051025421) (lf 119858310889516) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 1022435875017654328) (lf 1548349) (lf 1548349)) (node (lf 5839118367) (lf 1044942875622146068) (lf 5839118367) (lf 5839118367)) (lf 3342663))) (node (node (node (lf 335889) (lf 1105948) (lf 335889) (lf 335889)) (node (lf 8412526040113757855876) (lf 12483166266) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848774) (lf 1044923083875680268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958059) (lf 990900780007997466) (lf 1958059) (lf 1958059))) (node (node (lf 783713206245908614) (lf 10603446300) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103915460010125) (lf 1022408384273760268) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 6936669404126758780942) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443416757) (lf 990910676015448096) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 98966650126366) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 1022435873004388378) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151127) (lf 6789122476433113088020) (lf 5839151127) (lf 5839151127)) (node (lf 3326241) (lf 990906279579484216) (lf 3326241) (lf 3326241))) (node (node (lf 4228128799) (lf 102266258800686) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705567) (lf 1022431477910601798) (lf 69823216705567) (lf 69823216705567)) (node (lf 827491) (lf 7674566193072293806102) (lf 827491) (lf 827491)) (lf 3227993))) (node (node (node (lf 1384601) (lf 12080685108) (lf 1384601) (lf 1384601)) (node (lf 3825541159) (lf 13691240524) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 7674674273965792755724) (lf 14027399367) (lf 14027399367)) (node (lf 130307430383788) (lf 6936723457217891975200) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14026940559) (lf 954865381221548060) (lf 14026940559) (lf 14026940559)) (node (lf 91277957943849737030778894) (lf 1022399588314824718) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107619411) (lf 6494001589552452780046) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583224) (lf 6936768496512700645414) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12416393365) (lf 86869874950174) (lf 12416393365) (lf 12416393365)) (node (lf 3825524759) (lf 1022431475360464928) (lf 3825524759) (lf 3825524759)) (node (lf 66526426882133) (lf 1044925283435839508) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260721) (lf 1044949475510583358) (lf 3260721) (lf 3260721))) (node (node (lf 105014166282383) (lf 981880384734838830) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564833) (lf 6493893502061884063756) (lf 1564833) (lf 1564833)) (node (lf 134705812644005) (lf 7674674279463350894614) (lf 134705812644005) (lf 134705812644005)) (lf 3424613))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 7010483411371519295630) (lf 11677925422) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548449) (lf 7969633027961332547596) (lf 1548449) (lf 1548449)) (node (lf 9003074085041039229124) (lf 1044938477709787158) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1006739467) (lf 963872583899070522) (lf 1006739467) (lf 1006739467)) (node (lf 11879653543) (lf 117655797940302) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 7674692288364302270476) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 7969741125347505913888) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 963882476215304220) (lf 14027202705) (lf 14027202705)) (node (lf 131403384938639) (lf 1022408384407977998) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 7969741115451901263886) (lf 14430150867) (lf 14430150867)) (node (lf 2056411) (lf 6936804525309719674918) (lf 2056411) (lf 2056411))) (node (node (lf 7969822190145161576596) (lf 8412679154799943008286) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 127558583844896) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 990883187419037716) (lf 119311441764553) (lf 119311441764553)) (node (lf 3473717) (lf 1044943978355015748) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 963869284760207412) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1044916486805815308) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1044923084815204378) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 42334217805837) (lf 981902375571374166) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 14228062292) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1044953870201716748) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 990893083829141536) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 14362001436) (lf 1220629) (lf 1220629)) (node (lf 11879702673) (lf 1130506870495608852) (lf 11879702673) (lf 11879702673)) (node (lf 12544308436063486623764) (lf 7969885230639977381902) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195149) (lf 1044936280431329328) (lf 3195149) (lf 3195149))) (node (node (lf 837756402512576650) (lf 783720901618548780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 846773493613166640) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832853197) (lf 7674692292762348781588) (lf 14832853197) (lf 14832853197)) (lf 3424579))) (node (node (node (lf 122887) (lf 3441023) (lf 122887) (lf 122887)) (node (lf 99517413499043) (lf 1026922976333381690) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 990876589812301836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811051) (lf 7010609509406131847194) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 1089648) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421184014633310388236) (lf 15301853284) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960629957) (lf 6124994650483552600078) (lf 130306960629957) (lf 130306960629957)) (node (lf 1728691) (lf 7674728328156437577760) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 774706005379743774) (lf 5838725143) (lf 5838725143)) (node (lf 29140480991253) (lf 1022431474689376278) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 6493947549655459119124) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211543) (lf 1044949474571059248) (lf 3211543) (lf 3211543))) (node (node (lf 10478020865789331144716) (lf 94566456688684) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1423171020843745308) (lf 1022431477239513148) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 14832836817) (lf 6125012669280108625942) (lf 14832836817) (lf 14832836817)) (lf 3178833))) (node (node (node (lf 79791760605869320014184452) (lf 10604290078) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 127004935774371) (lf 112158239735884) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035937878814244998) (lf 990882087370522636) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1663147) (lf 6125057710773940551712) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 11543085084) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488486564) (lf 1022420478901846028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434573) (lf 6789122473134578204686) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147479) (lf 6936768495413189017636) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797333) (lf 837756399626174494) (lf 2214797333) (lf 2214797333)) (node (lf 134702591025301) (lf 1022408385615937568) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 7674566191972782178324) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309861) (lf 7674728343549600366652) (lf 3309861) (lf 3309861))) (node (node (lf 2080595983) (lf 963865983540903982) (lf 2080595983) (lf 2080595983)) (node (lf 12819325103) (lf 1022435876628267088) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 6494001593950499291158) (lf 1892579) (lf 1892579)) (lf 3440987)))) (node (node (node (node (lf 548871) (lf 3391851) (lf 548871) (lf 548871)) (node (lf 855771900802154638) (lf 102266661453876) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1450145) (lf 5682263784414951669772) (lf 1450145) (lf 1450145)) (node (lf 9003074083391570215076) (lf 7969876227838769135638) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9597722763) (lf 954875276826345479) (lf 9597722763) (lf 9597722763)) (node (lf 12416524453) (lf 119855223881806) (lf 12416524453) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 7231979437793722482700) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735119) (lf 6936768493214165762080) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 117653516173340) (lf 1812111379) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 1022421578547707918) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 7305703364793423233038) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 7010609516003201613862) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 981871588239163422) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639529) (lf 1022418281489170468) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 7305703368091958116372) (lf 14564368537) (lf 14564368537)) (node (lf 3522871) (lf 990906280519008326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 6936651388628737638412) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608659657) (lf 7010510430214329516058) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81000834017453136398098436) (lf 14362001415) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11745452195) (lf 125358687682646) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386380) (lf 6124985643284297842702) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007267) (lf 7305757417884556427296) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 14630469660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 1022435872601735188) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 1044949472289357838) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 7674692308155511570480) (lf 3162383) (lf 3162383))) (node (node (lf 981886983751221386) (lf 102266124582956) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 1022431476434206768) (lf 105015911276699) (lf 105015911276699)) (node (lf 6107619407) (lf 7231979442191768993812) (lf 6107619407) (lf 6107619407)) (lf 3260741))) (node (node (node (lf 1171591) (lf 98959536390151) (lf 1171591) (lf 1171591)) (node (lf 125905692598437) (lf 116560715481146) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 6789122472035066576908) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 1044938477978222618) (lf 1941731) (lf 1941731))) (node (node (lf 87420906365067) (lf 9060728952) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460059301) (lf 983152) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 7305586271203111387150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121131093) (lf 7674737335355692335136) (lf 8121131093) (lf 8121131093))) (node (node (lf 118208171548823) (lf 7822203200455068467230) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661720085) (lf 1022405086678351898) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002017000365523092) (lf 7674539170375017906196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326231) (lf 7969840217733447778360) (lf 3326231) (lf 3326231))) (node (node (lf 34636831121435) (lf 8043591159733843034158) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685058221) (lf 127558584074300) (lf 12685058221) (lf 12685058221)) (node (lf 14832771233) (lf 1044919786011836438) (lf 14832771233) (lf 14832771233)) (lf 3375445))) (node (node (node (lf 1646727) (lf 94566926106668) (lf 1646727) (lf 1646727)) (node (lf 8486285992611741450374) (lf 117661435084876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 6789194529629104635916) (lf 4899528773) (lf 4899528773)) (node (lf 7584194605) (lf 7010501426313609642016) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 837768490630152220) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 936825694951440396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716465226405969936) (lf 7674566188674247294990) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1040503) (lf 1044931881579446308) (lf 1040503) (lf 1040503))) (node (node (lf 5972959257) (lf 7896125284738862252062) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424759972) (lf 1022420480244023328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068102) (lf 6125057704176870785044) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3440941) (lf 990906279847919676) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 954858786031042606) (lf 4228112407) (lf 4228112407)) (node (lf 105015844126878) (lf 120960775381080) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134604257418382426180) (lf 7305658333195195957270) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162463)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 1297054836638056472) (lf 1035926877187457076) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 5570601027) (lf 6493920523659648335884) (lf 5570601027) (lf 5570601027)) (node (lf 135805726957799) (lf 6493974574551758274586) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10403045515) (lf 117656804573262) (lf 10403045515) (lf 10403045515)) (node (lf 15637881001) (lf 8456699982) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 1044942875085275148) (lf 6107537483) (lf 6107537483)) (node (lf 16040902830) (lf 7674638256163890004000) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013707411) (lf 639004) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1022401787740766228) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7305757407988951777294) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 990896382766727206) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957988797898440714) (lf 1026907584915603486) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622745) (lf 1022413883576811558) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439131) (lf 7010591491709087449108) (lf 121510733439131) (lf 121510733439131)) (node (lf 3473723) (lf 127558114476112) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 1351717) (lf 98964503199796) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 5903651734897633214476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 6936768489915630878746) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 774698310208405636) (lf 14630469637) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550758539) (lf 14362329174) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849541) (lf 7010429358823966933006) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 1044938478380875808) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 917532) (lf 117110136283283) (lf 117110136283283)) (node (lf 417827) (lf 1022401787874983958) (lf 417827) (lf 417827)) (node (lf 121510599237781) (lf 6789077440436839301140) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326223) (lf 7674701315354766327856) (lf 3326223) (lf 3326223))) (node (node (lf 33537319477275) (lf 116559775957036) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224227824150619963546) (lf 846777891659677752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107553823) (lf 7305793440084505690132) (lf 6107553823) (lf 6107553823)) (lf 3211591))) (node (node (node (lf 598023) (lf 229381) (lf 598023) (lf 598023)) (node (lf 8412490009117514285188) (lf 125356808634426) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 7674566187574735667212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 7969876230037792391194) (lf 1958115) (lf 1958115))) (node (node (lf 6420178585566483398790) (lf 837756396002066460) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318390243469) (lf 1022401787203895308) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 5903651735997144842254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852433461) (lf 7969930276531855818784) (lf 7852433461) (lf 7852433461))) (node (node (lf 963853893275631750) (lf 6862999530218191224862) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740181) (lf 1130507970409906202) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401671) (lf 6051252713483388846100) (lf 5973401671) (lf 5973401671)) (node (lf 3211553) (lf 7969876246530466807864) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 8412553062806469427246) (lf 2214846487) (lf 2214846487)) (node (lf 4228341791) (lf 127558584090686) (lf 4228341791) (lf 4228341791)) (node (lf 1777825) (lf 6936696430122569564182) (lf 1777825) (lf 1777825)) (lf 3490133))) (node (node (node (lf 1253521) (lf 11678031918) (lf 1253521) (lf 1253521)) (node (lf 1384489) (lf 13691125836) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 990888684440387596) (lf 5973286981) (lf 5973286981)) (node (lf 15906676941) (lf 1044925284241145888) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 12080021532) (lf 9731956877) (lf 9731956877)) (node (lf 34637904994319) (lf 138003474382860) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 6125057700878335901710) (lf 1728595) (lf 1728595)) (node (lf 16577773782) (lf 7674692301558441803812) (lf 16577773782) (lf 16577773782))) (node (node (lf 12416393367) (lf 963857187447881758) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 1130507970812559392) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270018969750) (lf 7305649324896429572116) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3522863) (lf 7969876249829001691198) (lf 3522863) (lf 3522863))) (node (node (lf 105014166282395) (lf 963865986225324078) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819308705) (lf 5460875833932270125068) (lf 12819308705) (lf 12819308705)) (node (lf 130307766132933) (lf 7674638250666331865110) (lf 130307766132933) (lf 130307766132933)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 10805829785) (lf 98964502855732) (lf 10805829785) (lf 10805829785)) (node (lf 14161584323) (lf 7231790286609372577804) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 7231844337501482516506) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624369291) (lf 14227767301) (lf 13624369291) (lf 13624369291)) (node (lf 3959791659) (lf 125358553464916) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 7969930265536739541004) (lf 13758980235) (lf 13758980235)) (node (lf 958547) (lf 6936804522011184791584) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 116556688949276) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795094032) (lf 1022408384810631188) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 7305793436785970806798) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 6936804530807277813808) (lf 3227913) (lf 3227913))) (node (node (lf 120407194820747) (lf 10604183582) (lf 120407194820747) (lf 120407194820747)) (node (lf 94905178124558541550665770) (lf 1022425978204897318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020867820175514) (lf 990893083023835156) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3277117))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 88255274414891845003001860) (lf 918836587021303866) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182403) (lf 6936669403027247153164) (lf 125908377182403) (lf 125908377182403)) (node (lf 892971) (lf 6936804518712649908250) (lf 892971) (lf 892971))) (node (node (lf 918828891648401540) (lf 15301927012) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 14630764634) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 7969660050658608447502) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056403) (lf 7969849211738563002400) (lf 2056403) (lf 2056403))) (node (node (lf 7822230218758660702340) (lf 1032220) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 1022408384944848918) (lf 12550824099) (lf 12550824099)) (node (lf 134705007206597) (lf 990874391325884436) (lf 134705007206597) (lf 134705007206597)) (node (lf 3277077) (lf 1044942877501194288) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 125355869110316) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 127558584041528) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523538463) (lf 990900779605344276) (lf 8523538463) (lf 8523538463)) (lf 3375437))) (node (node (node (lf 598033) (lf 9060728860) (lf 598033) (lf 598033)) (node (lf 1368103) (lf 102263038017594) (lf 1368103) (lf 1368103)) (node (lf 118210990497987) (lf 6789140486433576091660) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859787) (lf 990906277566218266) (lf 1859787) (lf 1859787))) (node (node (lf 783713206178758790) (lf 86869874556956) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304812884133) (lf 1022413881831981068) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465167) (lf 7010456380421731205134) (lf 5436465167) (lf 5436465167)) (node (lf 134705476960436) (lf 1044953871543894048) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1677910037) (lf 810734802801426462) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447589) (lf 124809334964250) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839052823) (lf 6936696429023057936404) (lf 5839052823) (lf 5839052823)) (node (lf 3178789) (lf 990910677626060856) (lf 3178789) (lf 3178789))) (node (node (lf 17044242358287) (lf 837765196658720814) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 1022435875957178438) (lf 4228243487) (lf 4228243487)) (node (lf 843875) (lf 7969714098252183502870) (lf 843875) (lf 843875)) (lf 3277145))) (node (node (node (lf 1646745) (lf 12080701492) (lf 1646745) (lf 1646745)) (node (lf 3288670245) (lf 963886874261880910) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 7969822179145682452492) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 7010510433512864399392) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 981886979388424220) (lf 10805715085) (lf 10805715085)) (node (lf 97318524477583) (lf 1022401787338113038) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839151171) (lf 6789149494732342476814) (lf 5839151171) (lf 5839151171)) (node (lf 13872496543863466033208) (lf 7231916401692590342182) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877013) (lf 954849990474891294) (lf 14563877013) (lf 14563877013)) (node (lf 4228177943) (lf 1022435873407041568) (lf 4228177943) (lf 4228177943)) (node (lf 12691760790363645214744) (lf 6494001592850987663380) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3309873) (lf 127558114328638) (lf 3309873) (lf 3309873))) (node (node (lf 87421577519247) (lf 1026916380605972526) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685090977) (lf 6789041407241773760524) (lf 12685090977) (lf 12685090977)) (node (lf 128108474179749) (lf 7010609507207108591638) (lf 128108474179749) (lf 128108474179749)) (lf 3457381))))) (node (node (node (node (node (lf 90119) (lf 3457383) (lf 90119) (lf 90119)) (node (lf 720663361889681550) (lf 95665968316462) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12416589985) (lf 990869992742436876) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229092) (lf 7674701301061115166742) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812045835) (lf 981886982274367546) (lf 1812045835) (lf 1812045835)) (node (lf 12416524455) (lf 14362001486) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 7969840193544191967244) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 990883188224344096) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 981896874993221660) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131404458745999) (lf 1022413881966198798) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 990883187016384526) (lf 14698586323) (lf 14698586323)) (node (lf 2056379) (lf 7305739406784581795878) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 963857189729648670) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 138004279853088) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 6789194534027151147028) (lf 14564384969) (lf 14564384969)) (node (lf 3506485) (lf 1044949475913236548) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 5903633720499123699724) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 990882088310046746) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 117656670634070) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 14228111444) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 127558113918988) (lf 44535388921925) (lf 44535388921925)) (node (lf 111830139851395718072385586) (lf 1044936279357587488) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004497941) (lf 117656200593436) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686313) (lf 1022425976996937748) (lf 11879686313) (lf 11879686313)) (node (lf 102762974708232082422267924) (lf 990900779202691086) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3244301) (lf 7010609521500759752752) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 810742496161595436) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105016045559963) (lf 1022420481317765168) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733455565) (lf 7969840197942238478356) (lf 121510733455565) (lf 121510733455565)) (lf 3178821))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 102262098214970) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 1044919785340747788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 614443) (lf 7674692296060883664922) (lf 614443) (lf 614443))) (node (node (lf 81605370651179753903570950) (lf 1106032) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651596) (lf 15435956326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 6493929531958414721038) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056518695862450) (lf 7969876233336327274528) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517438318590189256710) (lf 94568603549726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538930286629) (lf 1022435872735952918) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117540287063797563540) (lf 6789095454835348815892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3227927) (lf 127558114213936) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 11543756844) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 1022435875286089788) (lf 12685107381) (lf 12685107381)) (node (lf 1810649) (lf 6936669408524805292054) (lf 1810649) (lf 1810649)) (lf 3244369))) (node (node (node (lf 1187975) (lf 10604306462) (lf 1187975) (lf 1187975)) (node (lf 127005338443943) (lf 13690847308) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 7010510422517748121612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 6493992592248802672672) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 94566456066076) (lf 5435957263) (lf 5435957263)) (node (lf 8707655931444491223180) (lf 1130506869958737932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434569) (lf 6936696425724523053070) (lf 62127843434569) (lf 62127843434569)) (node (lf 991351) (lf 7010555471708161441828) (lf 991351) (lf 991351))) (node (node (lf 3825410069) (lf 837756400163045406) (lf 3825410069) (lf 3825410069)) (node (lf 103915996881045) (lf 792721501991600160) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 7969714097152671875092) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162407) (lf 7969876248729490063420) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 95665565319214) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 120960238510160) (lf 12819325087) (lf 12819325087)) (node (lf 1859779) (lf 6789149499130388987926) (lf 1859779) (lf 1859779)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3457387) (lf 155659) (lf 155659)) (node (lf 855771350710796430) (lf 837768495193604148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 855787295642878112) (lf 5903624713299868942348) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1892455) (lf 990906277297782806) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 963882479369502796) (lf 10403029131) (lf 10403029131)) (node (lf 15637749925) (lf 15301640270) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 7674701295563557027852) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 7010555469509138186272) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 119852807864348) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651726) (lf 1022431474152505358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 7674638246268285353998) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 7674692302657953431590) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 119857371365406) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639513) (lf 1022420480512458788) (lf 8120639513) (lf 8120639513)) (node (lf 977398781112287384) (lf 7674638249566820237332) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3359035) (lf 1044949476047454278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 1035926878798266420) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 7010438364923710062604) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608659625) (lf 7969741122048971030554) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 95117487743115) (lf 14362402902) (lf 95117487743115) (lf 95117487743115)) (node (lf 12550791339) (lf 14362214486) (lf 12550791339) (lf 12550791339)) (node (lf 12249124496039062568972) (lf 6493920524759159963662) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 7674692299359418548256) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 119855223881756) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 434227) (lf 124809334915092) (lf 434227) (lf 434227)) (node (lf 121510330785989) (lf 127558113935374) (lf 121510330785989) (lf 121510330785989)) (node (lf 3244303) (lf 7969840213335401267248) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 837764097147093036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 124809335144496) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523571287) (lf 7674701299961603538964) (lf 8523571287) (lf 8523571287)) (lf 3293509))) (node (node (node (lf 1237127) (lf 102263641554972) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 117660227125306) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 6936696424625011425292) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056429) (lf 7305766421785276301338) (lf 2056429) (lf 2056429))) (node (node (lf 96216999387275) (lf 1089662) (lf 96216999387275) (lf 96216999387275)) (node (lf 95119232770189) (lf 1032304) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 7969669057857863204878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121131061) (lf 7969885240535582031904) (lf 8121131061) (lf 8121131061))) (node (node (lf 118208171532435) (lf 783713204634501150) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593337380) (lf 1130491477735243802) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834291348) (lf 7969687075554907602964) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162395) (lf 990895284463042616) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 98967723868206) (lf 2214846491) (lf 2214846491)) (node (lf 103916332548268) (lf 1022431477373730878) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810593) (lf 6125039690877872898070) (lf 1810593) (lf 1810593)) (lf 3391829))) (node (node (node (lf 1253509) (lf 963864887183458348) (lf 1253509) (lf 1253509)) (node (lf 1035920284480454790) (lf 119860458373196) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 6936768482219049484300) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 7674584212968361459744) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 98961281417244) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 1022431474018287628) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 7969714093854136991758) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 7674674287159932289060) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 8043699237328807100446) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759956) (lf 1130506871300915232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 972895731106496662) (lf 6789140490831622602772) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3457325) (lf 1044949475376365628) (lf 3457325) (lf 3457325))) (node (node (lf 4228112399) (lf 116559910174766) (lf 4228112399) (lf 4228112399)) (node (lf 12819341473) (lf 124809335472216) (lf 12819341473) (lf 12819341473)) (node (lf 13134604257418382426148) (lf 7674593214670058078230) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3408241) (lf 548899) (lf 548899)) (node (lf 1297054836638056464) (lf 98963563331636) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 97322144410151951708749891) (lf 6789068428839538032652) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777095) (lf 6789122479731647971354) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476787339) (lf 8926462030) (lf 11476787339) (lf 11476787339)) (node (lf 8560118009301034123428) (lf 1032270) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 7674737324360576057356) (lf 6107553867) (lf 6107553867)) (node (lf 1657386792662171728) (lf 7969786161343779700768) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14161191059) (lf 8456355868) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 720657310883774484) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 1044938477172916238) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 1044943976341749798) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776339) (lf 126454441230366) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716906541208) (lf 1022418281623388198) (lf 101716906541208) (lf 101716906541208)) (node (lf 121510733373595) (lf 7231952420594004721684) (lf 121510733373595) (lf 121510733373595)) (node (lf 3506491) (lf 127558114541656) (lf 3506491) (lf 3506491)))) (node (node (node (lf 172037) (lf 3473785) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 12080627764) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904068) (lf 6125012663782550487052) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108541313192) (lf 7010555466210603302938) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 918813498284261508) (lf 14630821978) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 7231790287708884205582) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7231979448788838760480) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 8456634396) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 1130488178931875862) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771141) (lf 6936651393026784149524) (lf 134704738771141) (lf 134704738771141)) (node (lf 3178773) (lf 990896383437815856) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 954857687458938924) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224218816401005428890) (lf 1022420481854636088) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523571231) (lf 7674728321559367811092) (lf 8523571231) (lf 8523571231)) (lf 3227975))) (node (node (node (lf 335877) (lf 1089564) (lf 335877) (lf 335877)) (node (lf 8412526037914533249156) (lf 1026922978078392378) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 7969714092754625363980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056431) (lf 990899680496353306) (lf 2056431) (lf 2056431))) (node (node (lf 711647915559436422) (lf 963857187447488540) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304007577765) (lf 720652912837263372) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 6125012664882062114830) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547861) (lf 990906277968871456) (lf 16443547861) (lf 16443547861))) (node (node (lf 963857191877664902) (lf 7527082316872943042590) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103915996995749) (lf 1022425977399590938) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973401623) (lf 6125039689778361270292) (lf 5973401623) (lf 5973401623)) (node (lf 3244321) (lf 990899682509619256) (lf 3244321) (lf 3244321))) (node (node (lf 34636831121423) (lf 837765195719196718) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341883) (lf 1022425980218163268) (lf 8523341883) (lf 8523341883)) (node (lf 1712289) (lf 7010483406417541988374) (lf 1712289) (lf 1712289)) (lf 3178841))) (node (node (node (lf 1384593) (lf 95666438127662) (lf 1384593) (lf 1384593)) (node (lf 2751782949) (lf 13691191372) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 6936804511016068513804) (lf 5973352521) (lf 5973352521)) (node (lf 15906676909) (lf 6494001599448057430048) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715087) (lf 98964502642716) (lf 10805715087) (lf 10805715087)) (node (lf 34637770711055) (lf 127558583681036) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 7305649321597894688782) (lf 5839167571) (lf 5839167571)) (node (lf 66528440164409) (lf 990906278237306916) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14563877015) (lf 86869472296990) (lf 14563877015) (lf 14563877015)) (node (lf 4228325415) (lf 1022424878290599968) (lf 4228325415) (lf 4228325415)) (node (lf 1108003719927611542) (lf 7674584206371291693076) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211569) (lf 7674737351848366751806) (lf 3211569) (lf 3211569))) (node (node (lf 88521357582479) (lf 981880384332185646) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564857) (lf 5903597691702104670220) (lf 1564857) (lf 1564857)) (node (lf 130307766132901) (lf 7969786155846221561878) (lf 130307766132901) (lf 130307766132901)) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 10805829777) (lf 8486457135990288580660) (lf 10805829777) (lf 10805829777)) (node (lf 13624729795) (lf 7674512144379207122956) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 7674566195271317061658) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7453250302387237781643) (lf 14228168788) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959808043) (lf 126458065109076) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 990906276626694156) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 7010591498306157215776) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 981902372551442460) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914660876304) (lf 1130500273425743892) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 7674728318260832927758) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 7010591507102250238000) (lf 3260681) (lf 3260681))) (node (node (lf 120409073901723) (lf 86869875294238) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 1022431475763118118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224362949183415074970) (lf 1044936278552281108) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309885))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 954865381221711930) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747322053) (lf 7010456379322219577356) (lf 117111747322053) (lf 117111747322053)) (node (lf 909411) (lf 7010591495007622332442) (lf 909411) (lf 909411))) (node (node (lf 1171471) (lf 15436144742) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 126459138850916) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 990873291411587086) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 990896382364074016) (lf 2056371) (lf 2056371))) (node (node (lf 954862087049461892) (lf 6862963501421172195358) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 1022418280549646358) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 1044917586854330388) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293461) (lf 990900781484392496) (lf 3293461) (lf 3293461))) (node (node (lf 33537319477269) (lf 126455380754476) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504349) (lf 1022421581634715708) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523472927) (lf 990906277163565076) (lf 8523472927) (lf 8523472927)) (lf 3391821))) (node (node (node (lf 335897) (lf 86870478929950) (lf 335897) (lf 335897)) (node (lf 6912598055) (lf 12483231802) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 6936714439023520940044) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859755) (lf 990910675612794906) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 837764092583575580) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 828739303894351884) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 990876589946519566) (lf 5302181903) (lf 5302181903)) (node (lf 2023543) (lf 127558114082848) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 837756397344473118) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447573) (lf 138003474497562) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 7010483405318030360596) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195173) (lf 127558114279480) (lf 3195173) (lf 3195173))) (node (node (lf 34636696870935) (lf 7822338317239982850094) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 124809335324742) (lf 8523341871) (lf 8523341871)) (node (lf 811075) (lf 990879889018322966) (lf 811075) (lf 811075)) (lf 3293529))) (node (node (node (lf 1646761) (lf 98964973010996) (lf 1646761) (lf 1646761)) (node (lf 3825541157) (lf 116556286296142) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 990893082486964236) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 7231871362397781671968) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 102262098051100) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155279) (lf 1130488178395004942) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839151123) (lf 6936723447322287325198) (lf 5839151123) (lf 5839151123)) (node (lf 1040507) (lf 7674638259462424887334) (lf 1040507) (lf 1040507))) (node (node (lf 12416458905) (lf 116558836432926) (lf 12416458905) (lf 12416458905)) (node (lf 11437512784544570687526) (lf 120957017284640) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 103972048106303450790821912) (lf 6789149498030877360148) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3375413) (lf 7674737355146901635140) (lf 3375413) (lf 3375413))) (node (node (lf 105014032031895) (lf 125356003328046) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548473) (lf 7010402336126691033100) (lf 1548473) (lf 1548473)) (node (lf 134706081079461) (lf 7674692293861860409366) (lf 134706081079461) (lf 134706081079461)) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p30456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e601f813881b3013406c40dd809a0372315c5e50c553efe01f8fbe82a7013c0a94155809e05520acc04f02b1055e027815681b7013406d40d5809a035206bc04d01ad02e601e80b8817b00f405e413d807e04f20a8c04f02a1050601f81408c0f178c303460b8bc6182a314c5e50c51189e2f286268c4b179431242538082094a12dc04104b5095e020825684b3010412c444580861112221c043088511260218448888f010c223444b8086112a1d8c70707610ece38383b2876b1c1c1da43b78e0e0eda304c5e30c1118362f1860ca14f0134853480b80a2202a385c70b00311e3e3c78841105e1be2858c4670bce108436350af8cbe0ad415986c70a1f143c2888032a15b197c32e809f203d42ae77d8f1d06f637ca854c6870c25429e07d90a2a14b107c23250a38132035a850c04d00a20c3284fd09f0b7216fc4c4509f92f216f4543509d8e021bfc55e509b80a615ba84cc5db0bba2afa84bc5050a9542566488db1037a3afa849c47d0906108a848c1b1037a31126b1cd651956136c6b1508f9d7233a426d8eba8fef3e743fb4fa58bba1a2c378825f0c251c5e38b878e8edf20743b74e2b836e2d32709ce151ab206dc6254db3853e3e92624ce13189206dc6ab4dad9c5635fc0d88e78992736cc64981bd1d81323601f803d008636b475b81bd1919423661e8c4f036e386261ec1b1037a30f2845c3410d8d4226381829f07a60e72412c83509ea20927e1cfc30d4d421e13b8ba0a0ef41dc032508580ca41dc05650838256215a3fec81d0ff9420634386108e3b20b438e8064a0ff1f2c10987a10eb5416682c8064a0bb019482e8238a0fb159410647d78fae1d0e41c8742904720f441186a6a0f7084c834d0690e8d41e63ec873990761ce283bd0610e3541d63ab821a8e671df43f88732a0e7042c0a3500182ee0542392d0010e4941c61ef89da8f1720d43c5506f906a209641286a68f0320f43c047db905a1f6a836c7530e5b20e4396506b8fb641a64168756a0cf419c828d0511551419e2d790658b722a2a831c8070f29418641d8724a0bf040c04047cd8f9a149282ec75f0e351c7e032871f0fb9416682c871ca0b71f6c82cc82d0f8d415e0268312a0ab011401a808501c2031411e90538e5e1d864168760835703ec04041a98356009c0d450518b662a1a2a7c27d0471151e2a386af0a9d413e21084190a89413619f833d20491a96381818d0d491e663d18798900f2074403500f8e060f5c80747098e060ccc1ea839c8d431bfc38486a10739412e80f8666a09303e406b504788a61842822cdb1037e3afa7cdc48501013e663838f99076e3e6c19e833f20551d3e41c874ea0871d64820c71f00c93e66383866505660ad47cc50378b0640da81fc61f0c691c5e38b876a901f203c32450278e0e1b1419e833f204e168281ec513006540ee272869aa0731c1c15783e5076940de28285709f6b1c1c0d184a11f6a40d638382b503460eda817c119034d407608c81588a171424285803292b31c1c80e4775a05e25622bac7070ee915be2ba86b70add40ce34786ff0dda0f7c38450318dfe1ba43438708a05f16fc50c502d85120a0c303480b8bca17a413647e98e2e202c32447138e261fa23f1c83d0fc540ae2509026a05302740d09027893e00ca812c49d093200ca811c02f034d40864028844a03f179c2f48032a03b0f9c1dc47c3903a1f0a80dc66d09ca124405284ac8ee73e7440a42f98cda0be434c8773108220527efc6791fbd406634090178dfe1c2280ac2af061d404e2f186771fbd1dd60cf8fa08e2b1c543ba4805906a201217cc29b062e0be2808c6490fce2074407500f86660e72806c29f06660e9241fc83f10821ef2805c0dd01b6009c03a8152a01309ac349826ea00f014413586931f911c7e409871e86eb1064232436b80820a0c114825685b30dac3588374816b00f416c80b4a00b0594086812d042a400e39c900190761d527ffc50d0b353ff607482109ff7045c08a86c69ff30cdc1d84ff788f613ca7fac6b90d8a15b27f8cff11d9e11bc76a4ff39dba11dc76c4ff188e211dc7664fef807e05ec0404fd78c3e11fc7eb4fed8bca18843334feb8db20dba7f4c22904a93f9e1b7836b0db20a3c31a4fe586de1b6c2fc84469fc70a1414182e49d873b0c237846d1d893b0e76684731d853f865bc846f16f53b2e769846d1d953f7e38382a90ccd3f5e0288fd69fbb014414380809fb7044c09c4fd9822605ec09c4fcd9f9a0c6a7ebc26f0062119a7eac05308fe02027e9c2db1f9d3f467e780b70cf20b927e7c03d01693f363bb875f90761d7a7e4c2831f913f2e1fa840707fa3c9a7e4c051045209ba3d9c8390f653f1e27780808d4b0e8c35285929f8b12240404fc3904a20d43c94fc187ce3eca7dfc111027d3ef60cc819d00653eee28687050b42127c2324fb990821e3a7dbc6ff06661bb41d28fa70e113ed636285a08c6718cc2d04fb38e0e0aa41e483b4859319cc1644fb1866e0dca302c5e30c093ebe37f83db03120f0414e83a09f5b063c1d24fab887600ca7d4c2510bc611043064fa790861e4641e8790859302941644fa586620e727d1c4850c6d1f1639688390f893e8628685a0901b1924421883d10193e7e19983a29f3b210441f4f9b8b3e1b141db4f998b3e18ce2898515006518c6318807f0c65) (ReplayFast.packedGroup 6 0xcc11282ad23060c2c3b480f920920a4c3a581c70102206c0be8d5e8a6f17e429b8446a30b11bc75c84771d7a11ac20c84630aca375c76083750c3e39f42a8806100ba018c0c3810f03c208240a391810e961d14628876920c2460c054822706f606dc0dd8e6d1d3e3afc6af8ea906ba060c2988140a30711ac2378eb91d820dd4307861f04c239f28c0c08d01ea035a350c7030d3e203c3ca88470d411a7e34f86a322ff405c7d3839ca2fb02448bdc101016d45e61458256a2ef0a3412a4f9b80863e6a8bac5fd08951f3e3e78830a2e71fcc37d51718db6142c2a5516f8e4220ba8b6c0e501c63a528b5c08b018d45a607880e719c53cee23b84731e75459e01b803b007235ca65bc037007632da8b2c47717d5458e3b2871aa2c31e843a6515f8a1e15c2810c6e920624084409515d8d721b142b84db388f236ca8adc7f310894566113823885ab0b5412a515782fa05028aac2a90769454e19f83b6a2a305cc0ab514f81ee036a8a6c08f034d0b2611a82c8a2970774674514982560d428a3c3b9067e05628a2c7290e79450e15783b8895f125425751418232054a89fc32f070144f611a84250c1944ee36d86c6a273122c31c5137846e1b4c2f7479f879243c2388c79f0e2144d615282e8a2670a941875131854a199a897c25106e542be19b90af1ff144b61d486c6a1531b64854512b8de61b1a894c6d90c09449e0468032a22f0f9488b51258af6148a891c17102a144861288606a23f40847d2511d8bba1bc4837511b866e0eca88cc2b507693ea636b8fa8a22f0abc871511582b2407408d83b2a087410c10851138e3a1cba888c4190a95443e33282e8a21b0ccc1cf510b82ee055a884ca31077e296a883c28704e1412e0d181a1075e412a882c0790889440e2a485470dae1112880c5050a9143fe36d836e887310e42a250fd83120e7a87dc33706dd43e6201830aa1ef0b7433350f582e60542879c2510cee1832878c2a9076143be19b86c6a1db025c06e50eb8552438a874c2b50a15439e0488fcea1cb0914172500589364012871c3c71ff143861f290baa1bf1e8c3e350dd80520d0286dc5070a8943661168252a1af106423150d58a0a1512067c2b1019e0c3a869c28904d543467e8856ea19f10c43d88064a19b20cc37c90cb8f9220ba864c09501a9431e08c90c582ea0542861c02f08c9430614a8636a17f0c3c18882ad04dd1df63be871aa17b05ec09c50bb855e0ec285cc09501b942de7fd81389f6f19bc7db50a984a20db2842c7430e1d11062d484410a0a160c36b8544a10302548245073812a035a823c1190349403619283230101169e2d385070b311ffe29187d50ffd402e07d80daa00b16942cc4fe586520c9c0404fd1823205427ddc50d0b313ede21785ec9f5b178c30286090d561b6414586670596094a7cfc2930c6d36ce20c8466987b14c42c748418af61be241ec035210920ee0218fe48d4b125435242f9862e0be241cc1b1200918ce3828632906b00f47e848338dde411a416c0531f7520ae3818fac90530f5c7db48278bba42a2410c1bf187920763818db29037011c83948138bba42022a7c0390a9d2046027900a90030f4c80643a18e060e822f6c5db0bd904b601b812c8c231774308423b807208ea11ec039047908e601c8238886700ec2194431807610c221ac03b086902ae01a80aa814f00d405340a9806a02a2056c0350159051e0238146826300dc09840c5808a0312064c0450191031e02280c681970114065426180920982099c037026510de01d8436825f00dc09747f98e063e7a22bc04b08ad1166025845888ab012c22a445b8096116a3dfc83d0f7d1f3e41e87ce8feb20f43fc472190821c823e4c84110011e2642087888033204c00c47ad90261eb23b1c8130ec51ca640987288ef7204c3bd473190261cc23dcc8130f911ede40987b88f5720b43d54747905a1d1a39dc82d0e751e8e41687b68f1b1e8c3c647718f461dc23eac7f50fa91d463fa8750901f207440747fb903a206a20bc835082d1fce41a88328f0720d43c147d1906a1f423f8c8350ff51e863d087f28f631e843d847e18f421f823e5c7a10f951eee3d087ba8f3f1fc43cf477d8fe21df23b4c7f10ed11d963f887648e1b20ec38647a990761ea2385c8390e151fb641c87ec8ecf20e43b346a790561a9a3d2c8290d4d1c8e41386a68e43208435346499022192220bc7a5082d019639180648e371c8403247198e360192387c71900c9006638780188e231c4400c470d8e1a006285ac42f0cde1b4425780a105d608d42f850b38cfe184e2ee8612873b1c0c1ce43a58e060e921cfc703073d0e8e38183a28b271c042c945ef8bb617ba2f8c5db0be1429602990a4a147013485150938bce424a800c04f200141260269048a00f0a0c803500980a2402205ac0ff016940b62f1902c86eb014c1ba501d809e40727d0c7051f413ffe3828ffe9ff31c1c7fc4fe985063fa27ecc03f1fb13f5e1448fd69fb700fc7ed426b80a209aa136c05104d909be028826e84e70144139446780a6119a234c05308d11196029846488c7014c231427180a209c212ac04104a91676382859c8b371c142cd43b98e0e0ee22d0c7050b41166638285988b3f1c142cf40bb807a02ea05bc03d016d08ce2f482328847179c211413f807e04fa09dc03f0275)) (q (ReplayFast.packedGroup 6 0x1cd23d1c0e701521c9c3d184db08a90ab615691ab84d2469e349830aa34b069488b80d4a347147c085813089af192c32c84d0899f135c32884cea33b132c25c8666a0ff03c483f84eaa3330cf415983b68e5711b4209812f0e5610c28cac17902751ebe23a834b1b6608e43b287aea3230c143a3518d8cee181a099c0e9006a0594099873d0e52410400380a8a31300d4076870ea30b17d425e8444a307185c23251458c36158c233513181d200d4023810b0e321ce486bc1bd025d414e08681b1025d3ae636c860c9d6f1eec3a64db38a3e104c21845a78936169a646c6a90d6e15223a3c67922611cae3d887408a67046480044e38726103a261c4b30986199a09ec2952271003e0078e8f0a66041475d84731d6e03fc62880f919d2021409e846f1d72463475e918321ae138c75f4533a34e003c74791830086465475d846f1d723b041498fd4801f463475e800f1d7211bc8c2400f88d6003c6288533232a3aec2398eb70832110c2638ebe8abf047c04783a9035914ce8c68ebd232a3aec239918886af0cec1cb400f9d820d5c0078e6d0082460c235828f234a3adc8ba852b004a10648ce80808a5717f42234529823e1b1a210c02f08c50d5e760918d1d7a0d5c2998ebe86af463475e83571d7211b48c443578e56463475e83570d6e186c2b18db30b8e15321abc00f1cda0a3c8c180411faa145c8c68ebd08d62dcc5ba852b23223adc2398ebb01f633a429484210d8e0d5c17782f304d639f2210c4210abe118a1abc3430e56357c0078e6d00c20d5c75481c30e8e04cc39d87788a57003c736828f231a3af45b98b75234a3adc29585fd0d8e1d7611682568a53003c736918d1d7a2dcc5ba822d0d8e14a475f472ba31a3af48d1800f1cda463475e918308d62dcc5ba872b1d6e11b47608eb90eba04ec1b4c28f005a3fec1b487698bf6095a3aec5630b1d1cae007872b1cd91cfe141826a8e5711ac760828f035f17f431c400fa34e3b0415e8769001e357c0d782891cfa089c8c68ebd0a72460c02e806308d604ec0a0802f02260d0c2218e1b047212940438761228906be01f918d1d7a460c2358fd501023ae4011846d1d6e14e409d400f9d821da415e918d1d7a460c235872b1d7e070c0db8ea91c361cfc73e8227234a3adc6468531001e33a404282f3035e3f540408eb9004a11bc22184bb1d7506be8c68ebd00ba018c14a85c51d3e3aec1a5813d0472414c064400fa31a3af4298918300ba018c235804d012a3e6c14a8e9f069608e43ae87610e861c9c2e28ebb08de3ae420c8537088612940d7800f0155451639380aa8e7f460c23580510512020400f8c8d08da3ae430f84648e573b043b491830e56089c73e805105123e6c8d3472ba28a3b043b482bd23061cac1a58e9f052a469475b91991f351cae030805d00c608e43b2873f0e56467e096800f014d466602e806308d601340128ce9088e02142f59198a28b0af428b9145233e3ae423691911d6d4516030805d002200548a2519f8ed23b048c18053057a46ac7cd8eb700c246b439e919ea35b017403187290ec602b4215823aa35701840318289052a39f474f8227069604cc8c58238a35315940aa47699d821da48d3ceb7234b11cc8ca8ebaa34714d475f51978c3618d23b4c2bd23060174031846b0ed2020c0078011010a021c6748e1b01f63aec2378eb90832464422384430bd6129411d875d0ec21d0c39380ad232e4686089813aa32f11ac8c68ebd083214dc6af8ebf03863aa40d7c46b0832110c8c68ebd230601845b98b75187a15442b2855f0ac616946eb86c7028e0ea408f81c7035d1da68c68ebd0ed2465a8cfc13306860d2c1cb8e9ea32f465c2358447089610648ceceb908de13c475d519780ee0af402e806308d617ac8cb84a501561c9c3b0823b044e39f42788ebb08de3ae48cdc61f0c6d465e8c8846b0886106475c919708de33a407d8ebaa333029c11d87650e55465e18a80a1017e041c8cad18d1d7a171475f5191a31a1da475e5145814e4514097518d88ea3adc23b8ebb08d63afc25d918d19d203ec279518d88ea3adc23b8ebb1d7e12ec76084751d6e11c475c841908d611142fe8e6d0bd611dc75d806308ca13cc307861f0202041473e8c511d1e089c17982bd04c2463411d5187811e02da8c1d1871d7a11d475b9183232214bc75f5191a30e3af42358ec108ea3adc8c1919100f6464c2a491871d7a11dc2e58ebaa32717e431c5191a306461c75e84751d6e14fc75f518f8136069a8c1d1871d7a11d475b84711d7210642358443230e3af423a8eb708ee460a8c6c7670eb9462e3b2873ea3131da475b51878b12435c8c2c5d11d75435e235846f08e63ae486b8eb6a3073aec25d8ebe8e970214064474780ba018c15f831a89c70214030805d0aa215946eb81eb018e1cbc3a38147103604246af8535027504f62358b7316ea11bc27184771d723af4760805306ea1064231861b0c2e15442af85651bae137467485370d8e1d2c09e820901ba026404b86670bea111c3b4c5311d7d04f6021806100ba42e404a811f038e0364019807501f203d419c822d1d1e314473682bd01561c9c3a3881b1abe14e409e474b96ea2dcc2378eb908ee3af4235841908c6157c76083750c3614dc36385651bae154430b861f00a6010c030806305de461470d8095023e) (ReplayFast.packedGroup 6 0x106423c8442a5e303b425480a8a5db021c05452e588163c728a0c46f08a930f60af81c920f6051a483c3031e4d16360e381d10b1746046844535a5ca1754746858b0b06163428b91411e6214d42e28c3d0b4616a46c48f2d1e5203c4239890718de4bb46f992ef1c6a06c40869002a5df04640aa52ed9d1a042c80181b11c6a461c975c10b008e00dc746807725d604c41a182190eae1c741c383971e394bae39c875504314ba604692e8920f11cc25481bd120e41fc2d68904a5d303d405b52e7851e3f528a0c1c7039e07548a052e58baa3a342c1858d02ca057c6c48df3022205528a0cdf3228238d2971c5070b3521a6435886901014b8613d82771e3a0d8477252df811e20d296ec01d0046020296dc22d0681006e00d802101010d8e7fd813a86a70d8c1a986c6a5b311bc26c84eaa33f41848cf52d7808e072482152d588361112969c4c70a62110a968c04b0826433a967c35304ad4b360ea9254a0a7059482952cb8122024c3334009806e086c3aa87570e721c74004812ea59317f422252c789ba0764063452b890a14aa906c2f701890a0e141920ca58b136c06352c383ba45aa947c037251d4b0601b816908ee4a3a95fc1f723014af604284a9015545060bb9140a57703d47e752b9807a03f4040441d883a112295bc46b00f21e9c6d984a5016d4ad62ac8146a56704341a5812ca5630af4055519b80f601f48cd41af890a06ba835d06b0af94abe2fd836aa0f341e42be52ad80560362955c277044e08f2954c295051a181a3dbc7b72082001422a523981de48e2801c213200604ba7e2c1051f894a9e01d847520814a9624084bb0a7e110a920c08b018930361b28541248120864108c0d036a3062944d289038206d456a52a38cbe178c2f49299016e01dc07f825705c94a862ac8b4aa53f025480f52998cbe4a6294ecb1b171a2edc1a68b20a537038c587529985d645e41745297963205a45be529585e20c6a949cbd908e62faa843d08717254a461a69158965b05b40b28b2ca51f410439e812ea51b03d404680d4a51717941bd8fc917414a265a981b315c94a1e0e08af695c32edc0e08ae0a50b010401e82eaa2f3178c2f49178a50703cc0728b0e964705c4088813a96374a0c591834716354a0e1a4834b171d4a065cc8349163949fe03d824b028149f620990dea4f7130405b5279844e417293bd277037e06d458a5277964606c45a9527581d203c4577519f8e72467a939c40905c949c629f84c70891499e9338ae5037a2c8a933c1bf24cd49be0108067016d29f635a86c10ada2c645bd8b7916fa2ddc53e526d86c248c2935c049008a2c12934c08d01b13f8e7f1826ea4cf07045695265976609e45d0526396f606c45ac5261901e1e541d1478d8cd21e3253ec4d90aaa29f292fc179028149760b185570faf051c3eb857ca1bf155486f525b822604fa92ccfdb00d248b290ec171243948c62f185e924611dfe7dc877ea4af009c05b525582be051a929c04b008e2d0a928c6b50d8217942f384650ae5493e2f285e904dd49363238592a497178c2f4828f04ad2dde5bb851f16f949262f185e70a62111a923c4bb248b1204222522d807e48b2921cb9316660d2c5de524182f6050291fd22f11e148f64218791073d48ee137830aa4731c7490952378efa0c6a91ac36b061548ce0ce8199203d48c61468256a45f2dac5b1834b163148b6089808f203d48ae29a9156a4531a043709016a2431b64890503f88fe40fa38fc71f0af9437e23b84d908aa437c27552278c96194c187522588e2104c28f84590afe1f763db87dca44708bc1a0522186d6483490fc6770c0946a60bb91a8a43b044409c521b82ee159423e858ea07f0a2481f52198832111a90bc7ad0fb9188e311826ea42b15a42b586c6a4271d5c10c5211850e09ba907c11102e20552906c22904a5482e19e82b30761482631590d30c49481e306828f0c09481633a843b0c19480e33c82eaa403068c88c51ff82fa3f6a2f6c6cb0bd947f607b90c8841f013c026820ea3f70f9c8fbc19f204e47da81ec665056640f42cc51f9893616942ce51f7833e47d41dc50278d8a409a8fac66505660ad431951f38dda405a8f8c6f3215d47be2f286f3227547b62a584c70a9144ee282913aa3d720bc37e48338bba20ca866c6830bba43328f4c17502ad479e03a8150a04f16842509026a3cb14342b651e3848a47028f0c6f30ad941d638e9074a3bf19dc17451dd8aea067c33283b8a3b7023c1da51d9833e0eca8ebc7991092405a3bbc0eb0636029c8308776a3ab46ec37c47818f0220c2320d0170c820e728e9c7830fe641bc1a8851b0df9474637986248ed71fa43b54723901e1c8a8e7d15b202d4736147825aa27b0cbc39042c38f861dbc255913d0585472e14e839c8f1b1a04370878d202d472617282eb065202da874c6c5233243a41db4fa98cf23ea28e3c6b906d947168db8846a38709441248fab2385470619b91c0a387126c81a84d5099a04047e751c19f620db40bd813aa37f17f42a551bd84a219dc17247f58fea205a8b9d173108946ee3fa8830903f1dc440f51b985da0ba412282ab006546de3fd8698a24319dc89050af8e0e42ba3c6c7730d2d0e0e7d2825f10121e341c151b5805a009c0a5915ea367038c0e58210a3630d2c11c51af823a046c36351ad8f76))) (q (q (ReplayFast.packedGroup 6 0x37c2528fd5017205fc63780e91d1914460608f2b08fe050c0168257067614447f3861f21551446016825708fe00bc5d38bab0c6a186c1a9851108c51d360138023003a00b48b8473b88fe009c011801d005a00bc29585fd0a16095c19d86db232e1b1a060cd8902ba011c01b80570212009c011801d005a00bc1b4906b1e5e030479484850a5617f496485170a16095c1a186db026215248f6873d097631bc820843581da3cb2060c55902ba011c01b80570212009c01684130a3e11648d1834304ae17ac21a87a70f521ecc3a180c10e3111662ac804700ae042401387370e7a1ecc3a190410183115495a80df018210860e39306870f050c011801d005a037c040818303023c748558e8d06f209ac071890686d311c42368f2f06ae3ca21b2c4c11e610d5e245802d005e14ac2fe825706760d5c41d413d82ba011c02b8027091212147968f2923124adc63740578e7637cc09e8f1d1e66015c23f848b090a3cac7978f2906ca36241c3932286cb04f478e8f3304fe3b9413d8efb04ea00b45d38bab06c9015e09e8f1d1e6609fc772827b1df609d40168ba71756015c1b2d32506d1015e09e8f1d04f63bec13a802d04de00bc09e8f1d04fe3b9479984210a563ca46c4827b1df61cec6f9805f0c1e187c79580571e5e4c8c2ac83912449015e017813d1e3a09fc7728f33084214ac794827b1df6187c7958413005a09d487f861d0c1e1da46c4873b1be6015c5d38bab06ca163c0c08e8d0e9a1b1c09084588e9b04f478e873b1be6015c08f84599c6a07241c3883886cb04f478e8f3304fe3b94016827504ae17dc3b4825304f63bec39d8df300c6017c0848027004600745d38bab0aa2143c22c83650d8e1eec174811f0e9a38d40a381c91d1a46fe0c092b8a1ff00bc09e8f1d04fe3b9479984210a563ca46c4827b1df61cec6f9834306763f9c30f8f2b26463cbc835c5c71e61108609e8421067643fa210c023003a00b4013850b027a3c74799827f1dca09d412b87690bfa14d42a54365805a0a94135413d9e66008c00e802d004e04f42858275005e2e9c5d584211b120d94795847f1ff63bec13b8ee520d61b6c1a9861b228a46fc31a506ba606095c3b491be884304d498d43658e7637cc13a836506864c0c797855904ea04f428b873b1be6018c02f805b26063cbc1cb817f20d63a321b2c125027a145c39d8df300c6017c13a810902621d043f083651e520d5c79785590af90d5e242802f1756060c980853726060d5c1b991ef0bfa18d21b2c10900be04f428b81310e7a1eb439d8df300c609d45d58413264610d479785eb03064c0424593030c6a0d5c8f7413d8e7637cc02f805b04ea042401784211e564c441a1833b1e660d946c4813d06e614ac79493231e5e060c980848b0aa24b741118e8d259a41a68349312827b0d946c48f3326220d0c2108f2b0e7637cc01786d926163ca4991813d1e5d0d967999311067609d40168ba71756045c1b292e10d8e4c9e77d93258c3a09ba991c55900c6017c8d1851f20f14c868c09132a33f086c8cf8754a63f1724798531d898e3cc2988c42126214c6e0bd8396a42f485c2be53118e7637cc795827526063cbc02f805b0212009c1cb807502f605fc6c48e8d26261d4c3a192b5261f071c97b9306a607060c1cb4ffb8c3e09ba311c55108c5108698886231b121084981462384ea00b45d38bab02f63fec1cb92e10c463bea210c275005a108477d826f0c3e3cca210d30f1e5e10842a8873b1be6018c02f805b005e09dc7998ee50a563ca428f906ba0d64c4a98cc47f1e65108639d8df300be016c13a93130eaa1ce4210807d08f20e5c794834323454c5623d8462a6234c3c13a9311072e01f498a8420a62f09ac77d53158d5e1aa439d8570a627086c10c81bd0b1a31ba988c6af0d522e9c5d583530db23b9413b8efb207e3cca987c73b1be6017c02d82750212008c00e818308fa02042c782230aa23a340ea92cd261b41a410c52ed836e4bb2985c485088d4c0629a9138a43f094c90f8256a5ff06dc63780fd25fb131c05b51398306122c2c7473b84ea44e478e81750e754abe07e80b6a2733ccc13a802d04f63bec137861f1e5600bc13f8ee5174e2eac30e91af255e1b6c2958f2908260d0c30781111b12018c02f810922723cbc28f81310e6e1ecc2aa8458a27309fc7728f33174e2eac13a802d04f63bec137861d235e17ec89c4fcb83623a3239dc39702ea3ccc97e83430222362408c8e35023a09d40848023003a2e9c5d5873b1df609dc77283530de6055c97f93010102087c746473b868604446c481191c6a017c02d8275021200b4135873b1d1a06c409687390eaa084497b81cd120f241c684473b84ea00b4804826b0686009c7e583f50e7607dc984c0f701ad1cee17781111b12046471a805f00b604240138d092266078c920872f0e7604b40db8c6f260b03f47e752fd9e660d0c0888d8900c6017c13a8109004e2e9c5d59305235e1b6497e8634a60f035c6845305868604446c481191c6a046c08486a906de4c04981c40b1d194c0602f805b036204b439c8755039e084297fc06300be042401392fd80f211fc244848b090a3cac7968f2f1e52147c098873d0f5a36cc25284a925f702dc63752f9823a00b48d783530ed14bde0e881cb1be6046471a52f58a2e147c2218f28a5e7) (ReplayFast.packedGroup 6 0x21471a8d090232048408f8df30d8e04f479791451e5611bc79680fb0102060c78e83791e4e080406b413d8212015c947846b025e00dc01782ed1e5604a630d846481130d5c05180c11dca362401b8057021200bc5d48ba5174e2eac28b81291e5e05a428f85210a363ca47988485088e110c2fc84a509763cb4076847720821c6438e883d0e7a41843e382c1057204b40548345010e022471a8121023e1b1c36f872309da1a0c27541298a2e028c0608ee51b123cc4245802f174e2eac0948df3023205dc71a858f0b92486c2b385c51d1a3cac8d78f2d02ca14dc26c81cf08de3ca4254907e8253057424580370212172474680e9027a04b41a58f1d030641a4094413d808e122c02b8109005e1cdc39e8743208204a42c08f2b08da11bc7948f2d0976110a094c5c91d1a163c2a892cc814703047728d89014604a4095823908b231bc0db8e351e620464090811f1be6108409e80470a2e00dc02b802d005e2e9c5d5851f25ea3ca425d84471e5a17ac2fc80ed08ee1b1c38c875f25564c9a22cc027004603f405b83691e5e147c98e8f2886d3122c8df4239825200dc02b8027005e3a340d881bd1c6a31bc798811908b237cc023813d02663cbc9698f2904723cb4239851084730404260917d106904ce28f92f5098e3ca2051c0c11dca3624013813306d237cc0518e8d036206f471a8c6f1e6208e479784590b1a11dc23a8f2d1e5212ec8bd458d82ba011c01b80570a2341043ac931288b3037c078918709823cb211cce8d0b1a057401b8057004e00bc9698f2908b23cac28880b700ea08e2288c46d094a130496880f11e5911660ae8109047216040c187451e3a1ce41a58130847300bc9698f2902ba4b7406f81011e5a11cc97540a39b1204cc1b48df301823b9479880a325ba08e4210c5c91e5d08e60818f2d01be0574023803700ae042423b90410e7a04c41a592e481473624060813306d237cc2108c6f1e6205740238ee5006e015c084802d030205fc7978f1d069604c439e8763014608e48ac80171df60bb47fd8f2a85db11c422c40a380ae028c82084770b9a3cb2171c2e30ca60bb2210c15d1dca015c0848027004600b495c80fd1f9e05fc41a82b71e3a0a941a581310e7a1d8c8ac931686d3008c08c8e35036206dc7468c6f02e64ae2099c07908d611fc244848b090a3cac7968f2f1e5205a409e8df3023204cc7e58e34827b122c7978169090a3ca423f8f2b08261224796846b00f204240138559027a1ecc3a1914102934ad426d8420826700dc02b8027023238d40db8c6f257e02dc68484a50e7503066c4803700ae009c01180c11be6046471a836902663a340b985110e5605240db8c6f1e624ae407e92bf016e130497f847f1a1212947968f291e561cee07392d08e5700bc28b852b1e52147c2c5d31f1e5d05266c480c11be614441ab81331d1a05cc1b480570212009c011801d02924a3c79480df01023f542448f2b1e5a1cac07684a525f514465d38bab02d2059c7978f1d25f2116e2b3930086af00b43a04149818237cc0998e8d02e60da46c480570212008c5d38bab0e763e6c79580df00964a3a099c369018237cc08c8e35023a362402b802d005e06c40a48f29090a14ac2fe92c906ae145c12b84a506861b6c09991ed18dd05266c480c11be6046471a81b102ca0da402b810900460074016851108b63cb4244808102ee0524797851f0e824a3c07480e30b1631ba3a0c04b00923cac7fd8efa88b714441b480c11be6046471a8d8901e21d0479781770916116a3a0c0f10362059402b8109004e147c9479003008a1082288cd89018237cc08c8e35036205941b4810900f201d406f85111e5a116c797851f039e400a22dcd8902ca14d40608df3174e2eac1b4811b1b1200dc02b802d2436163c79585510ace012c8d792f90e1e1da47f384d90f66183c22d451181be046471a81b102ca015c08480fb1a12011494784298a3e3cbc2e28f3086d303046f9802f174e2eac23583691e561cec79484751e5e0d4e2b28462818336245d38bab01823cac39d8f2906a611d4797810908e63cb423f84c31d1a14440ea84731e5a01740ae80fb0202342463781bd010a10a43aa8212885306f402e90610e7202a421490d68987060408192dc86a72eac5d380c11e561cec794847f1b120574023803700ae008c016802f09864514288807501be1c3c38e87430e4e0d4c2bf8e8d2572040c07b8c6f1e5a342495e82b704a6095419d8fea86a7009c011801d005a2e9c5d593010a1e0d4c1cb4511803a00bc2888fd48b03060474681830aff04240a192cd0aa23f5c855451188fe162423144c397562e9c0608f2b0e763ca46c48f2f0a3e14443d384c31e3a16042f5851f08fe0574017883b086e1ea43d887d90e82468c2318551071615fa41dc027094a02dc63784a91e62172c79645818a3e0574023803700ae037c03290410fc21cf48d1838b0b01130e01682530bd60574023803700ae130c03287b1086e129441d906b80ea0e5a483c0752572040c63784a91e5920ee0ae8057004e00747ea80b702fe31bc8988e8c898711fc00e802f174e2eac06f8fd502fe3a3407480f118de3cb41679183098613ca3d3c5110bf617ac6c48bab174e0304795873b1e52147c0ae8047006e015c013801d06860cec12891a306de1cf43d69041086e)) (q (ReplayFast.packedGroup 6 0x1fc0178459088501860af80470212072492a87490e861d4c030815f0429052601d84732081018600e807700ae009c01781b1036636246378f31022a045c1ab80b71e52130401d8f2d01e20d14820401d80ae042401780610226044471a8df3008e052474681c902be0bb479683651a12038c1618f2f003a0404637803509863cac2ae92550e92410423684bb1e51130e0a48e8d00c2044c71a82ed1e5a0b0c797801d020231bc0d984ed06ca34240888df3021200bc31180e318790b0e27681491d1a0d9468480e305da3cb403081111be6057c0898e350392011c02b8109005e130c7958f31254a3ca495387490585130e0a48e8d06ca34240718061022237cc0af81131c6a0724023805702124ad43a492a709863ca2276c1491d1a0d9468480e305da3cb403081111be6057c0898e350392011c02b810908f6121c2408f2b1e5e3ca495a92a70e910d961768f2d01f613b4637836525d113b603081111be60524746815f022638d40e480e9036613b4109401d804600740be8487010113b62618f29007601840888df302923a340af804700ae1d5c3ac871d254e11ac797817d25b9130e1768f2d00c200bc25dd2a51e610bb61768f328843022c96242ed805e018408a8117068a052474680f1022237cc0af81131c6a0724023805702121084387874305da051c7958551256a3cbc0be848b05811086030802d005e00ec01c8f291dca14ac2fe813504ad0bb623f810900c2044c71a81111be60524746802f02be0724176434588d611bc79983451e55105e0d9803501e2057c96b4345974e2eac23984771e521084797414980c2045c08a8023005e2e9c5d58179082e3cb40a492dd257231bc1a2847308ee11bc7998f291e5e3cac210c537228a1b1a1a2c1131c6a04446f980f71a120774043803501be011c02b83451e564b143978f310e3a058c2104345822638d40888df303ba00d40238057021200bc98f8f2f02c60d120a4c58b02924c64795414980c204446f9816300f2105c79681131c6a042401381490e864ad4249c1c703ba4c1a0a4c1491e5204446f9816308d601e40238057004e46241b44149822237cc2ac816308d601e408480270826124c3d9874302921152249c413007604446f9855902c6011c02b81090e1e46240738c6f1a1246040e384d9256a3adc8a0406180c23cca22dc04b20e910d62aa8f2a8267145c28f8f291e6211e49798133097610d4637445989763cc2227c81b038e07ac983442b9e5a105e2e68f30870f12fc05b436998de0d5e97e8f30868b1c3c176c7430587188c0a34129838e04a20cac1bd18de3cc40a5c10124f504a601392f71a12030607d80d68147021c97840619b12008c03080a302ca05a474683691e5d028e0308357014603047728d89006e015c011801d02523cbc24583691d1a052c04082c101be03d408085511a123cb497b907b103637cc08c85651c6a3cac045846f22264b120bfc7530425052e01183691d1a122c1ab803700ae04240168177030637cc78e834b025a1cdc39e872d0e8615fc1bc8f2b1e4e42ac1c3826b20820bbc1818d0925ee032c227881a825301841ab80a31b12015c084801d005e022409787370e7a1d9c3d681290296129498e8f2908ea4a9c6d9843708623cac2f5801708fe3f5481f86351df6183c13082ef02fe3a3407192691a1105fe0b9817f2155052e6c480a306ae0184017808924ae04a602b810901be04049608f2c8113145c28f8f291e621214263844280c33624051835718de022409480611e5e05a41768109025e1aa402b802f0586052c0ca928f08e20ae62318f2a832b4b74797816901d203847468d0902e6065415c8f2a85db015c084846b091210d4947414b8aa231bc04480a30212362409480611e5e05a409787370e861ac435786a905864b740a58df30246051c2b981c7005a41cc7fd8d0921564bdc0bf8e8c858704240b4812f0e7a0d5c02b80df254e464c794406186ae015c0848023003a00bc24585371e5201846f9815d025e1cdc3a182c301020b0406f8551251e11cc79684c3259a3a32161c15d00ae06042c08e8d1e5611b489842c18a6a163a030c48b06ae015c0848023003a05dc04080df00c24a3c2368f2b027b14d490d4061823238d4043801d0916008c0bb808100c205940b38e8d1e3a130c48380f726023cb468485510aca3cac20987a2825336245d38bab025205740b481671be63cbc78e845b235d04a66378089014636240848023003a00bc097813d01be03a407680e11d1a3cb4684848909860204797817305723cac0948194857337cc39b87430212009c95a81c701ad0656011801d005e46d4231413d98de022405181091b1204bc39e87290e6e1d3c3a1835701823b9401b8057004e008c00e802d005e2e945d38bab251e11ac09e84a505da4b0423a84711e523cac22184450a1617d409491af0d8e37cc08f8e351ff6021c77d80a7044e0b0415c8019092612ac16187c10f2a105c27e8501028e1c240ca42ed9b12028c6378089027a12941ab810900ae4a3c235812f0e6e1d0c0178f2f05da3ca422185311e610bb62358109005e2e9c5d5846d08e63cac7969145098646bc7468df30afe4b342a893008473129423585eb08561114794413d86ae042402b928f08d604bc39e8729004e008c00e802f174e2eac0548013010e) (ReplayFast.packedGroup 6 0x41e6371867f0c26432c37d50698cda0b1a82fc70109f2208a825c6071f46183202bc6cd00ad40f68fa902707713eae1248faaa05b18349038252a0570abc1f583b88d4b1254324880f0f321f9c352500f811e02ea803c337200e044c7d8917706dd401e19b91c104aa01ec146813b06dd400e23f86389ff71aa48e34feb854e43927f4c11102a53f9e8f4815702e20dba7e5c6c5067640ac2d04fc78b36167428a8fc5894200ca799c513093e1662797c49b1fbd3cb62788fc69dcb3b948cc4f2ba2e648a2794c70324c13c763408669238a48a2369c6d318193bee28690049dcb00a401681a68ed70c5c14d876b058d3ade01482a7239119c633886d3181a46ec89b4091817602448ed4df387be36ce606915b2451342619883bf21f930f619883bd239530361c586e70df500260b280088f5f09fc3d74bab8e0e412a317c6ff0c5d162e0bd858a868b11d41a24ba9856a40f23dbc04b0f6d2e9602990b08ddf1bb4377452188ee1482555c64d25452a3603791b4951305ac8d946f18222448a1c1c6f107051a7e31f869e85f31a1417c4839806e20e231dc3330c75262e34091f282e7013c0b9490782ce4aca210c0e7084120f607592b09077039c962483381ce4b1a413c1632569206e13b92909027059486b480d82c6468a2fac27f236105de0bb85f48e9b12248c2436989020da209ac1350e99200614692ce835f0a3c0d747dd85123fea3dac27722b117b633485ec8f67193494c47b188fe460a3d3c689106514de24285368e9703843a542d585160b523d1c0e722d91e5607991688dd31ba4413476982ba206a3a7c6e910251d0638188008e7f023495d473b82f2468239bc47924311cae07a92688e53120c92447238db243ca38dc47b21491c36114900686eb11e41ba470980823fa2377c3d723ae403a31dc29d07ae0e72317c5dd101a40c2214c33b085118a60de8d928c4718ec31e917e8c170a2c1294601852618e22fac56702a904be221812f088d172623b80f30e1d16c608080bc8b1b1b5c305458b981a0d8a2c0c5550b021f742be45818aaa136422a457f8de618a229ac25322520952064c013019114c626e81eb019514a624291748a431374275451182de1c7227ec03b0f561c74006843089db03fc03044c381f24322260c0e1010a137496384bb8f8a13aa255c64b0cb60b92249c77b0eb1116607d80d8889f0a4c7e24435813a026c333438782020e1a215d02d04dd10a619c803286d312f4300844486cb08a439f43538c660684019417382e6417a1a2d21708610c4638390ee8613124425542c38bce179436086b50ada0b0623d846485730ae44c5897b0b5a264215cc2b9151216d455542b98b7616c454642398622196c1844195854a0c8491382e8827b179c2f18446826703dc83941298d521ae41b740b9877e0e7a044c0fd00c3023c7e740578dde15ec866401d853e20a200bc01d00fe01ec00b8551089e005c21a80170aa210a200bc2b900c237cc0888d89003a042400b8f2b01723ccc147829502523b9478e8f2f0696015c83c813080af007479982891df6012400b8f2b02523cbc05c82b900c237cc0888d89006e046471a807f00ae00bc099808925ea1c6463784a520c24bb208ec02f06a502e6799802f00c237cc08e811b068a3cb402e82b90222362408c8e35003a01dc02b8109004e0a2414782951df63b9478e834b02523cbc1b481310e7a1ca43b1915925560adc11c92ed08ea31bc79484bf017104a6030813d1be5005e0308df3003a01ec03f802f174e2eac00b847108da3cbc7948f330a6e0b042b391ae802f0074094804b003a01dc01380171a12035c15c80611be604446c48037023238d402b81c703ee3a340d88f3120863a3400e8077004e03c407483651e59005e26f80611be6012c15c81111b1200dc02b8195002e11543d9870f01c6039c2158e8c832b012c15c80611be604446c48037023238d400e807700ae009c22c845508263ccc794828f052a3b9478e82c320821c6c39e8765256606540db8c6e8587007403b802701ce0384161445980c237cc08c8e350116012c15c81111b1200dc00e807700ae042401387b50f661c34387841301ce038479482c39e5a0e1c63742b980c237cc0888d89003a059c1618f1c80c3018400e807f0aa201ec15c844f85823cba214c01d005e01fc2314357824214a215cc0610aa2007403f802f0ab20ae208ac08506ad018608a80610bae3a321b4c01d00fe00bc28f92f508b23ca21b2d27b18dd0d5e07080a8822b3cb408a81611e3a0074161c2951e6504be33a8606822b011c00e807700ae0424013802f025e36240898115022e38d41a282c306ae051c3a48743029246241b48f2886af007403b802709250bb61678666825304a477d42c381ce34240768c6f003a01dc0138fcf24d20a9441a828f1e6504be0308e8d058603b40738c6f1a1246040fd8f27025e0df477d42c3808e007403b8027089e1d143a48739006e015c0a490411e52007403f8109005e11bc7998f2b051e0a542328ee51e3a18bc1a5930b0a2e04c20cac34b22b20adc7e7412f803a04a61448f3280c3011c00e807700ae009c017815f00c238d4090811f0226362401b81291e5a03c41a290410e924c3c40d412980c238d40898d8902be04240138129032a49543a28739025e145c2148f29003a)))) (q (q (q (ReplayFast.packedGroup 6 0x18140cf8999266316fc5485299955e16f44cc47bfa532298c52d933114764cdc33586810f7e4ce640c8696a66f139452447bf94b64cc451d890107be276c34083d10fe238d452a8a49266a205c3df901b135a19dc86b533589ca19ac34b53338de6143479984610b8e15b2998cefb149e4cbe2dc8a48a2b3143438286f3265245642b65299a532298a996c33b2657171c3894f61892213942568ebb03823d8294cd29914b61a0491488470ff628ec33592ab149147ae03a91eaa533298c77d8a5b245221143f9881f149d493621d84cca28b0f0c14d8317058d44fe1c5913ea0d31b648a245198fe61b342ed8518873b0a7c1e080a5062e0e7438b906885f3097c17c5249a4924a6492653298bca44aa8e8c69323a14c9e0dc926886a30e2c09583bf06a14c9608d8158a6471be434b8699071e0e342e447898f1244c28eac6cd085e47521bfc25d06fd4c7e891862aa4d31b34934531d80ea0caa8e0c33706e6044c8e051cb8812472a98dc33f03420eca102c04f009a081298cc6cd22dd4c5e1909300a0f30e2c83c5313877e1a7a963cb230add456619c8fcb08c23ef2895c50d22551a7e1c583d706661b8438186410d3e4b1a890c72323ea44841288fa3005601dc1499158a6230afc256530f878218ea86bc32121ad3dee7bd9228a3d7053410e92f8842f00b40d24215842a016410b513da27a47aa983c17502a91a4614f8690a607061c14c8828a6030a948de524d831a49341d251d5a3aa17b28dfc703053a12448df52af851209c28eec25f0c25409e0cf902723b910d621a81ac8d470f0414e866d0d451b9636684f70dc93ebe1ed8faf1f4e48a291ec08f255d45fe1ec868f053e45fa7e1c43503491f360c483db247a405a390c6cd09ee15ec39087cc9ef7176c37086ff0d9a211c42287fd0fe6146628c906e8fd313947bd46f783b2344a348c69109221fa2321c4f902561b34198818d077e1bdc2c986470c863f0c1d14fc58cb60ba23d2c43b08451c4e7998fc50b311bde19886cd0fca1fac38987d10f061e64292835107461bdc32287a4a5d70b8c33b8256a5c31ab42f1870906d9456605b82e2883b456420e85a0a2c3067c7ff45c3a2c2170a8a2d2eb2289498628687050ae207fc9708fa0a16b06c46d34fe9808200fc1b946a18d1a1244350468782e23fa2317c6870c5d19be3e187fd0bb619bc93090b48fef48a43fb8e34a5ff13e4353c6ff0d4d4bee34790168c831e4c32046a78d3e1a9c83787990c832114320469f8c8a1a7a97cc20d0412025406c40ab810a0384055477f8efe342297bc3ab0ccd162e897858b21514ace21a92b2a5eb070c61a52f1a2464822976c4650add44f6373913c8dcb1b948b7d16f103d4bae02180410c1945168a291e88fff1b3421787ff1c6949a627b9268a5cb313c75784a91d554b2e029850f242a048a26ad2cb0175111e269844709a94b867e592d78cba1b1a351c6a307454ac62d292b09f970ce47e552d388521b1a497c02b0062127c319418f831e062449752d1836e316290dc18d2435146637c85190bd94b3e33282e684db01fc13652c78dce4b1a964d0c50ae14b1e19791d2a167097485946138cfe1b8c30952c58dc61bea3d0c6750c111d6e3d0875aa4af01d492b508b805e00c484552c189ca0c2295ec51f1db51f5606881068a47148c3ea87a4a577143436352b98b12061295bc6f30e354ad6018843b2059207e366881ea2631b34898512589ee449275cc6832555128e04c84a29c6b10bc2f64017802e06c40de8e3518de368e04781ac8a4f3ae4212852690833aac0de8da28a4f1b341b881250a4d207e37288408d37207c34d52b386ae06b23e7c07d00f618e2293c7cf0a4d4ac68fc8f331f794aae2728696a54b1a0c334842f09ca1fd62f687f50d2d4a8e0d88e42a5331e4c2c9864320dd4a46721925b1b3949ee12891f5005647224c8c18d1321435e15290e521ae1c3417250038c4e400c31552698af61492930c299101d492638187e50fd641bc3cc86450749474e36691d2a44b120c221521b89f2125c2c9521999e607ac6f05217808200f417151e99d7247a43035207805600bc0d2444789de111a8fac723224247a62428442a3b719ac3348a70a25f1b6489746a38d46203a3c3c7870ea207128ebc73f04150b1e0528673058d472e16c836f05161b6412a51c79b5232240de8eb2a38b15ec55a51bf8ce6203a8dacddd03d633ba8d9cce703d637528d1c1c31d65465e20d84a2a32733c40f58ddea31307540ec8cc8a30b05ec8d051838372385a8bec2a9066e0f2c1db503b8d0640ea83cc25f20f145ee15783b48c0b47d481383b689931b6430244b7896e132433351779c863a940d98c7ea2eb06fc0e08c24a2e74b2c05b5171837e070460b478987021e24417516d9df6069a8b4d1c9011e0baa8adc0ff0179456620d84489f571a1434c46058cea18147d58606a28b092401950238056408a8a0c41b088544de03287cb09d544c6372857b0df944a674c8d91036238ea891c05308c200ca808d0110b25444e08080608f931f2440a50ffa0e608e2879c07901b143be03c84649ebb027404784d29eaf3d746ce851f1ead439617492e90471435e17492e922654336027804d041942c6979860508fe41ea3e7c7cf0df142ae1859049062541fe7fa90010aed41ee90386370c09) (ReplayFast.packedGroup 6 0xf5c91488450fe61b346068a2686330f5c19986e70d9a145c55c8f7b2452211442187f30f222adc496930f1376094479586f9070a15e48548ffb05b21b14216401f81860f5c19986ff0dce1b3400f83190a461a0491488450fa21fcc31f84f722621a9c837838b0c8a1dbc47a463f94464c4c492452387ae0ccc37f86e70d9a28c4557838b09ee44c4418882f10463e7431f90168633030c00f83d706661bfc37386cd0a2e0c643408f7b2452211442187d10fe60cb43c885230cde1c8427b86a720de19143b7d32710511c8645588af155a26e48fa82510cee24bc98191688cdf207c49245238fe61f44987829d124a215c42d8931105244c436c8187070a3f2c1b7812524d10c6600f831907ae0ccc37f86e70d9a145c5578999118e231449a84f70af61a9c1e089c1095a29d42918ac123ea094433b892f22d24c640c382990c7e20a2291c5db085e148a256d005256219e435786c5095913d6103820907d21caa196c3330dfe0cb2256c245054e49cc1b64319803e0f5c19985bd155e1a047bd9229155a210c3c889251f5e06244dc88290e820a6418c89f2865b40148fc84f5030e41bc3228828803f0f5c19986e70d9a3bec00f866f004a3dec9148847108a210c3e187f3065a1e44390876d04421dbc2e58789268a286c33583d7066613942488f61095a0fa461e89ce8edf3bec7ff8fbb1e66061c3288665221a1dbc9429169268a21f451482471f791dbe4d483bf11c91db69a2895a8cdf007c1eb83330dce145c3378f7b0eda1dbc4d98b2b151d1dbe1eb922910861e4498789148edb1a041eb922910861e443df85cb0b9e211c3fd87c31df60ccc373876d0ede1ffc595893123b629c443284e509220fa425689ff187b45fc0dd874096573bec890933323e921968ed8f6114e11ffe99a89b08edf0adc987858e8edb219443388db12e6406c3b6876e8f7f3bec7ff8fbb1e66061c32884a110521d0414e876f044206643df83e913fe47d44d147bfa19a41a44ff90d713791dbe4c991f5128d19be4cc8a911df629d449a8221118a231c1eb86ff0a2e1a342489017108e210c3c8930f13821dbc1f48a030e82061c7d0892f0ca247d43378ac08edf24d41eb868d202e210c3c8930f138221143c5833306fe280c8bf8741030e06d40dd820b0e5631421bfc32121ae0a94207864b06160e141bf401f87ae007c012922910861e442df876e8f13303447a476f922a342450d472187ae4c3c61e88f4865b4d14508402594621a7c1df8934803f071c77d83d70666145c9988f7b065a16fc547872123ea007c012876da40e24ba390c3d72452210c3c889151f5e06243a089a2865b0cb4998458f9212239433584e5092240ec988863a865b0f5c1998f7b0b7e24545478faf262e26ca18cc32123790076347801c858b16fc54540c38186298c0c1ca5102ab16cc52441458cea409492680328187145c3df80c307a2482c900931b058a055488a831911a2233c49e89a1156a00cc1ee81450af6144c24f8a09222e28dc09f838b025634d469d81832126163a18cc15507a24c6c900920b0dce145c37f83e107be2624432886711b625442bd8033222e42ec09f895b065a3ccc09585c716561c82162c0c307a24c6c900920b0a2e143499d831911a2233c49e89a100661c4c1ee85c71412445c85d8a37027e0b1218cd33b0a1a0f4498d92012416145c1f083df10ca219c46d895100661c4c30291172176171c92d895b058b1ae47fa838b025615c4230845d02a201ec0ba86371b3d030e99b83190186055449e89a1156a05142bd8789146e0cdc88b876d141229ec16283f7222a382c2e38e08858b15ec27b87ff158a1b64335836f21520db409289c7046a49a4052831705361f4c3b782c48f131b9c1c5832f0f111db646888cf0b4a3e64366851723862b14334881f106e1ff42f7823523821b4e357900481874cdc18c85170a1a3bec7da933b11a2233c49e89a114f618140d09163146e496c1c5812b268a1db43698ac51b2a28248a289c7055219dc8e480dd152e091c27280c30e26172c65d4d9587ca42ec6ca8db10d72171c96446d39c6a46ec36951639df64cdc18c87050a2e0cdc88b8a0922c62b1436c932922422b2c17c89c6a2c73bec45fca7b115b4a9454b48a98552477a292c5ef0df61be411a83850af23fec16c842d964615c218cc6cd2452211c42287fd0fa21fcc45f8155063210b44c4897309ee15ec8988e350a4a0e141c58993024a256c36c90fa885b22fc19ac5bd0b7e2a1a18cc8bf245221143f985a5103e48a442287f30d9a303445788a9115622b491488470ffa1b9c36685171446445c4f991c3155a3dec3c68f1d0cd217b479585ef085a0cd407983170632153c1c79162a3870cdc7cc81a3034219d436c91c323814d0e49285bd11b522fe45f933b87ce4cea45fcefb2452211c3fd87c30ffa211428b933d268a4d0c4b9895b0cd638d445f8993203640ec4a38315055246f29a2c7f30d9a30329a1d33d1df648a442387fd0a2e299c71a85bf143622fe3358efb108e201c3b78705066e4d048ee8a8f0db24ca47f49121137e029418b829b058a22fc302823523814d0688b89e894cf16fc533533da67a236a99fc6f30ae14cf62df8914a677067c2ba866507694cde99b8ace82ab0f9c0cf8221219a4c6c8fb820900de055299bc8c7118a)) (q (ReplayFast.packedGroup 6 0x1b6c00f82a3125a141c2d1887d122a24c47d4933512110a8e00f8019069e0c6436d83d7245221143c588470ffa009437383330e060a8c0c38189082a263c11084a713f24c5c1f48ab706fe16a44e744a7a452211c0c384150db61fec3408703053e129c55b8fa914de19ac34b84ad89ca2a2a253d229108e1ff442286810bb619a43c685ed139e203c2d484a714dd105628385a30b350a8e00f834f00320c6428b83d72452210c3c888450fe6211c3fe80250dce0ccc381801d074a191415182a1095a22e445a89f9262e2adc3658f1d1e561e342f6885b20de03cc1c7838d082a11d438f85c909fe1c2a256c33307ae48a44218791074a18f414c801d0db621143f9878b108e1fec3fe80250dce141c2d1887d0a020c8498b9217117a149411083e9095a0dfa292c6e72452211c3fe88450fe61b6c2d1850710fa14944c94553837e34f2292c6e72452211c3fe88450fe61b6c2d1850710fa140e2df8a8e8a0327fc4f48fa9237a278418a903a803f00641eb834f2452210c3c888470ff61f0c00f892d0a0e168c48a85990936163a00fc3d72452210c3c88333261e26ec4d9801f10460e7c28085bf128d14062d1822107d2169c971900f10c90c6618c832d8d9e0f5c6d9431987ae48a44218791108e1fec3408333144e286c00f83a50c7a4aac2d38a10803f168c3df4019869e0c6400f8025065a006436586cd153a246c98b818d003a27ba00cc32d06860adc1eb922910861e4442287f3108e1fec34086e706661c0c00c88a1113a246c0c683a50c7a191415182a120de140c2808f2b0e164c8a00cc3d72452210c34086e7066613e4424905f0d4e216442a83c50c8a177c2f0879d1052064c0c88018865b0f5c3738333065a1b3c19983d724521b9c1968789108902e60c680b8865b288442488f4803f0c641a780250732007c01288a3113e2a6c3908a21065a1b2c54e931713de00740c382510cee47e493d8eb70cca0aac319432d8e42288448d889d11420adc1eb922910861e4442287f3108e1ff434080250dce0ccc29289ef054a0c8419691bd12fe2a740c48f1d0cd23cac3c685ed10b60e941c7838d0bde03cc23a82a120b914963908a210e0a246c44f88a307ae48a442287f3108e201c3fe80250dce0ccc38191dd22fe007454f8187031206ec0dc81b50bca25fc11091f91f9629a4335876d0aa62a6428686f30a4a162c54e45538aa62c8c10392e915ae309c2ad906e8aa71fcc58b912f20de154c42d8a9c8edb2dfc412859a8e43246c1eb922910861e444228681004a1b9c19986cf077e34248bf897f065a27ba18cc3d7069e48a44218681004a1b9c19983990e421b3400f85b71092417c46d885910aa239432285df0bc208844148193032208563858753042a2dc41fc83e906322d9a390c3d72452210c3c889b5261e246a1a7ca29069e2ae42f8c5b315210d3e37383d70e42210c3c888450f06168c283802506660e6449a930f138217c456086770eda0c84152930105ca28c4884823507161b3c1a7476d94061db400e45f18dce0f5c39088430f2224d498789c1108a2a4434680250d962aa419689990be23bec3e6c5bd155d17c619983d70dce1c844218791126a0e64548868d0f9a442498789c1108e1ff42d180250be10cb63c583d7066608841f4832d06fd2aa637383d70e42210c3c88935261e270442387fd15221a3442285a3004a0ccc1cc8a0322fe442419685f094e34aa41cb4a29954228a40128399003e2a82514c3d70dce0ccc4248934939f1fcc4e749f38e061a3c14f880e939f176c365882510f924be3678c0c915f091475b4849831a212243ec5ed10b610942bc854490cb3afc0e08c9090b71b2c37c48498e061b3427c924890470ccc1d28741053a268a377c137010117c636d8507118a231c2cc92e30ca21994250818723920e9411a824504a218f43898ac102261b2c2f884250a991a864d985b313751a7e15282e48c832a042df897e8c7716f455440258dce1904012869f07760f5c350868d202e210c3c8910d0c76208a34fc3bb053a1bbc340869e8d43286c1e689b2804b1b9c01283d70666168c28383bb0b36061c1cf879910921c8231dc3bb0c760f3435088e490631bcc1ba4823944e063447a47ff8a0a160c2b785710d521bcc1ba854a804b00941dd87ff15421a04377829d079a26d23ffc0251442190636786408f7f061c971464187761b9c1eb83330c821e263f98c0c8edb061c2cd4721a452405c34fc68d152100961dd86cd07ae1b9c19980250d3e0f3497f89bb15720a74390469f804a0eec36683d70dce0ccc97f869f144d1a861eb910d0c7606344dd46238b6624421a8c6cd06660d42184c3e90411009636683bb07ae1b9c19986a70d3e13dc0128aaf14461a041e686ef053a26e2012c6e707760ccc1eb8623080a0fc477d8025079a0c2453a89c1053a1a8454843099df60f5c34092290dde211c14e87fb0ffe26ca012cefb0dce0eec36683d706661a9c34f86230c82145c01288f514221a0491487cd108e210c3b687c30f2244340c38a1b1ffe082427285cb1f7e36bc28e83088edf0a9418647218d021bba31fc3bf139d148e37986930c4d10b603b906a86330a7434083170dde0f0447442cb8de6117c2b640c385960b5c333401f8186007c18c8ab907ae48a442287f3103e2aa218cc3191572) (ReplayFast.packedGroup 6 0x1d863b086af0ea2401453347518efe1ac43b0869f0c82129c17c86af0ea2401451d8a49254a296a3c2c22104111e0e00c8a588eff1dfc32084a705f225cc4bc92a513311dfe36987618ec21dfc3c0c5b30b6e25e23bfc7610ee30b144c7476d8b7e290a3b0c4a700321d843b68a51222e27e23b6c76102aa16cc9a047618306190425386e105f21d842bd885b0c8e20ba3b0c76d0db61ac41f383c70766065c90590eb044241443b084a70dc21b241ef91cb081e0e147958ab88edb1b6c1e383e70d62482c87583b3032e088482887612396103c1c285b3094e1b8436483df1e562a423b0c6af0d522c8c09d85890ae1190625386db0d620064526876115361a7c32047618db616cc54047518032129a390c01914a11c4600c8a3e8e17006452446f98d5e1aa42b646ef92d2445c4a846e5853a1fe236cc3d713b11b462df8a92894f129c36d8aa48d3f0f1c34f44a78d960be43578acd157619a48028a77085e2a4c96087c10fe2129a365cad10b662a4a353c10509e51a8e23f828f0c711a861b2824b20050ebe1d78bab22d20914814469f87ce4762323cf9d2065140e1e383b28127024c2d042f98db22b0c36d8a9d0c8e1b6456285030db2264c56288bd11761ac435483e7078e438487190eb23ee0ecc90589ff0cb60ad44de8ab7032e0f7c2d78aad15824bc417c8abe8c8f071452a46458d061a144f54643838a23f231ec095208d184604a81a48bdb141c2d185988bc31b5c30345df805200b40d6427784ee49e22e4c08501890b4e16982828b27168c97185d90b1f05e47ed458b867e0ee22c0c0bb201e0ad41db455b804e01d409c454f88e21602298c67f0c21024e04980ba8a4f3ee43fc4525892a203a290c6c325c1146e0de91a28a3319d495a451581ce1482280c0e70a6113fe0348a8c89f706d454444f9879a4c5a27bc7052651129e3688fb6892308b4400434f87260d3a1e2c3210d3d0e8e03b8638873f4be407c820c871b0a8483191dc86ff0f544a9435187aa0f4c4a9434f851e0b6218cc3bd138d0b2603e839e838b071400c82c909ee2ad2164c2c9038a006455a857b06320d445678a7b0b96171c1a78be286a300645f685d1159e29ec5f3834f89ca2a5a18cc703066600640e286e515690b2618c85a5038a145c00c86e7059215ec1a885db17da174446788d1127a2b1480291f9069e19d435786c50a2a28dc7ae81450992092489c852686a30b2436686e706661c0c8b742c9838a006455a41c5871e0c64286870500323bec25384f909f6178c16481c51342233c468835107aa0e3451b86d9078a4cb489543518de614342b6846108be014c2b885e30cd61c1428b8019066626844678a9707aa06241c686830922139451b86d9078a47d489591af2246271c7e58151011e0a741e080a500ea3ca42798aec838b0b2427d84f906323bec1c786cd0a2e006437384ff06a207144d0878f06fd0d460c489a0838b006428b84ff0d9a26840e283d5071a14020e2cacb038a271a164c4fb0632006416483510bc61c1436c83c522560cec28688cf11a24cac8ac42c9871e0b241a784fb094e13e418c8efb0a2e006437383a30a03140451b43a38d9a2b2c2ee867f0df2271c41b91bf152d0b2627d83190a1a00642bc82c90de615b402983a306a3129c27c866b071e006454b8a370d060d443c287fb25550e8e36c88cf22b10b2627d84a709f20c6477d838f0a2e006427f82c90746177433f866b00321b9c1998703152e28dc272838b23a64ce21d1c01915950b2600c8517071e0c6477d84fb09fe129c27c866b0d9a1c0c36c85011596177433f89c7053a07140c38fa10ca2123c24f864923d21dc416441c586661c0c14e80a507461e4c3cb911d0ea2146c0e24501879a448227fc3bb07820efc4e39121146d13ee25384f900322b1400c88ac89f30c6477d801914f5129e00c8ace892f403c05d84a11f410f1638286d9067244aa1cfc07509e50e3e00c893c871b1dfc1a843198632006455e437f86660f5487e434f8d9a1b9c1c583510f021bf2196c3d313a10c6618c83d30dce00641998acf127a28243818643146e063427c86cd152e1a0c24b921b0fce1f943f587fd20de14643cc8645158a1a8c1d189c707764c5a18cc0190dce0ccc424893c85430ccc8444215883211120c9c5b3122906463408696817319ac4d8402587d2035a00fc1630fad006610a82b7003e006428b83d7069e48a442380250dce0ccc05c885910aa0a840c98191065a23d418c89311f524c5c48488e90cd612548bf89f3078a177c2f0871086330f5c91488450fe6211c3fe86e706661c0c2ed86cb1e3a3cac3c685ed10b641bc079838f071a11d427d871e85430adc1eb922910861e4442387fd004a0ccc00e839f074a23a431e82a1065a23d41e293170f3624c43b086cb1e3a153c2f742a38db615142a4843f0ddd02e61eb8025031a0ccc91488430f2202e400e83a50c8e0a8c150863d056e1f8c42387fd0dce164c34e85b313d24c5c5478f1d1e561e342f780f3071a3f342a742a38b66286a10ac01f07ae0d3c91488430f22211c34083330e060a8c472829d0cda20a441581930322236c1108215101e125c48a421591b6215442c834f07ae177c2f0821485470f5c91488430f224c3c2c886a0803f00641eb834f245221143f988470ff61ff434086e70632))) (q (q (ReplayFast.packedGroup 6 0x941e8839b0642100c46148eb977a490c1bc8a3e874b26bc2f18a57073617a412c83a5141d230e32a865f0d861ab4290836d10b60c2a43ecbbd06ee2e82045cb8d17260ddc0bf8b88804b0094201808a90d717942f4828504dd202640480510caa197c1f5905710131b0c46146db8db621fa27dcb3903ba2c021c4c38b14c10bee01f85e90bce025408980328423195432f83f1061d022e045802507e208420c7c18f13222372108c6550cbe0c2c0bf8bd48117022c50441f9940208dc4d2417f8bca17a4144826e804b022c0128bbf07362edc361817f03f20e2c8708a0683f30e6c0fc86c321c227420fcc6c30cbe0edc5db82fb0bca1ab436d836d06de27cc7e484fa82ff0e6c5db82fb0d6a1954360865f0d86179435683891682084436d836d06de3f243788111038e07fc0fc8203203e2d4c3f38b6d1616200c041816b01c60c3406289dd13f61cb40c6817e8423084451b48038d86178c2f486ad0db60db41b782d510f90e261cd8bb70bca17a41bd8388842317942f4821107132e641378289179908461cd8bb707120d0c2f185e906f62d04401821100f605c412b8b1a90070d0c1cd8bb702222c6c9258bcc842305440e381ff03f2080c5a98b6d1616038c920872d0ea6084409c927685f7013c02882fa804b009404586c31412438438aca370d1724f41df8a628bdf1b0c18c90e1134a23a41e189d08633298c18c8a36804b022c012893d0bde0f044e345ef94121b0c87089bb135d00962f286ad07361b0c1b68fc90caa197c32685ef05d22824186830b011a03d401245ef8642282227dc6f105f50e9611b8b8c87072edc5b581bf15c248b4590408b811617942f482ef04e623ac12f8b9b07f20fec1f88b6514c62e645ca865f0d860f9c1db83a507062b6c15f81c111cd0e0e5cc839b172e1b0c2f185e90d5a0e0c27d836f04b226ac15d8b8889f748b40338060874b1b0c32f83b717320e6c5cb864d05d20e0c1d281bf163a1bc49168b3d009a21ac0e88b04874b1b0c32f83b707361ab447b90fb10ba48b21c1c34324b24a0217dcb4106f62e62045c8eb053e0ccc1cc85e50bd20bbc139839b0d16097c1c18fa517422e5c5cd880310120fe41fd83f107da1e4438a8b9516ca2e640e383a505f603bc08784fb01161d4c3968743018e495422985ef173923ae2f28aca90ef0f4c52c825f13b90e6e36183ff0cbe0fdc1d88655081228a4185840b13b217945d08bcd17662e145ea887905e2277443b839b06fa2d845a58119203e023c94388ea8eff1dfc5534a3fa43a2d2a51ed16517e128c62f185e7248d28a62f285e92421230e4f9902a90f3230c12f887893ff2ddc58c49f3832e066c80f49ef82da41d2196c32d141d27662f285e30c611d86535876114f1273e4e389bb94c60f0449e48c7918e26d60de81b3162926ce14987e290b7178c2f4885a8c6b178c2f282950c6926c68f6844493272b945e084a9178918d6242863493172b645b482bd16c523f659a8afd03a22d32463ce2b163122fe13f8281171522f6212854a917312fc22244678bca179c2b28466913b14e444e48b58b521112456c3cd04a9228e5ed8bd709522baa450c289101517be2f285e70bdd2276241813c90fb0444856485b8516095242cc65d0d82178c32685e70d5a120424184d30a92112242ac119253d21265898bd505ea2eca421ca37127a04ac5534487846a3fa485741ab890e06aa3eac22125f1087e10f87d4908306a40d2850700521c4a417cf331f7a3f1a23ec04125cd047623e811d235120ae6298c272352315a00ac131002a08f234fc3370d3d209652d881f903e2b3c55788c5118e16f48fd8998903f2b3c998881e904719dc1238eb6903f266446283e71332231c813480f809e014c2bb47f98d7241fa2c9c507082a168c2f685830b2615242a386d70ff120062df8a468ffb0c8417345938b063bec90e8fdb0b2615bc03a8ff68ff3160c7ff8efb0a1a4b5403e84791fb61be42a44513a03e1c1411a86c70a26141c8f1803286ab0d548f747bb81ee140e216840e88af0cdc28140c980ca1c743dd872f0192115a3fbc1bd19011fc606a90c922311a6e3358685062e1a6c16347eb846a1c1432e84a125a51f9e38292d70b411f9625090688fc717942f186348faf0f5c4c5458d887a1b5c129902d0b1a194431b847f08450a1e11a836504d60a1c1b647c1851e0952159c33d05660ee23dfc49f08451e7609f925b22a51e6e0478032875f0f2c1d747978e0a4aea3c9c209012a083236dc235008200fc1b846d3846a0cdc7f491f0875f08d419b8fe9075d1a460e28a5a8c83071452745db809209da17cc5db05f2205475c43af875e45f211ac6db0c8208d455345ef88fe119217cc7030d2108d632082f9046a2684253c5ef152d0be636982f90c822b3c45f84a68d9316d454b45ef8b6a2af211ac641094e1dfc17c8641159e19a43cb8ab5046a20643c9423585f219a425386db0d921ac43f887f30bde08d437386fb070a0f1c1f3878d05b246841d947978c82129c17c881f106e1fec5678669038a298c3c9c793222e28223c9c6850d320f9c18b90eb138d1e3e1e383b6875f0ebc875478d8d5e1aa42c4814d0ae11e260e28a5c8eff0714531413383e604ca3b0c1c514791d464208c828c83190417c8761094e1d442df877f0fee2a423bfc3e10ea1) (ReplayFast.packedGroup 6 0x19340bc853f1f36134c39f828f080a0b9213bc5d7020504c61fd830a820707e45c28485136618d43bb81f9017e2c040818b85090a1f8c5b58b6905022dec0798b1902ce00dc2f385e32616145c2428445009a010c32e864d0bd20a241478b6516c648bc024827716fa1ca4269808d00660424098873d20823f841bd8467167109de0248b6901e62c6401b857908ee1b6c28882768207179c2f181028a23178c2f482b70f82262a27dc5e30bce121445a930a83eb17a42f3804d011a00cc36086c303ee07cc09140bf83f202fc27d81f48a0319a43fa44fb8bca07e41ba85d707a9114e5f584db17c110fe427801910a507d62f2837509be2de20b9c4710a2102fe48a81f903ea02fc0b98b810bc6179c39492710db62e120b9c5e30bce2b644638103970214fc9858b84817f07d40fc84530b9e02fc02185e506ea040c0368485090621648568109022201fc206924f24ca05cc5ae41038cba178c32685e7088a134c2e9813d0a2e17941ba86c1008a02fc02186ad0a92040c0358275215a0424088817316b62b545ab8b3508e200d407081dd82c6156438f4173808a2f7c5798bef169200d4070847103ba058c842882682071b0409e864d0cba178c2f3844509a6040c28085e506ea167c0218173087e02049288b5d17be2fbc5a4855909f622940c688848a03010c36085e30bce01f403d806900ea060409e85010889114e0fc85e506ea07d42294501854610fe36086ad087e15240bc92dd027113ee32f86c30f1d114e0fc84fb0a02178c2f38731113a49c45ae855d094a07e42f185e708a5157636086b50ada1cd45ed8bdd0aba1f1428a473597d2079421087350f9614545f747318b9e2d7459781b9080a2f222aec0e722d64b0c0e386871691140627d85e30bce14045ac8405178a06e4594927117d114062f2837509b62d5c2f185e70a0249c45ef4501964e06e42028bc289f7178c2f38481117107d60fc85e509f62024405808f070e0dd41ea86b510160c6436085e503f2023c1c383750aee1e6c02181f517be15745a441f5912a2cbc5f48b4903d61da44ba874903ea27cc3988bd3148214041ec8024901707e432e86c10bc619342f386ad0b9e216409e84450a92174c2694555901615542ab8b4290172f742ae8b46901307e435a86c10bca1ddc5bd837509ba2de45c0872916fa15b42aa8a868f37178c2f3808f098e441497e4319809e046418c477794622e0236dc6c10bc6179c356848513624c2a27dc1f9022617bc29f8b810bae044c2f7853f0bca0dd41ea84fa8bdf04f403e813a89f7227436086b50bca0dd42b681130086178c32685e717de2f7c2aa8895203e3d74229c445090a2fca1eac4dd09be2f6a1d2c04d224d0e6e088901e87133f3c2684351804e465217dc04d05f50c662f485e7007a1e6a053c28505fa202a043c08701d6029a12fc02702a1084616d873e816b023405a41f993b22f620bfc0e301de2c1a045c4fb0392072c57d40258bca17a404581f9063200941a8825f04de05fc038880904210d460fc82ef06a21ddc1dd85ee804b0c640fc835101161ddc01283d10736195432f86c304ba0df41bb8313074a2cfc0fe83b8863307e41a88777004a0f441cd86550cbe0e6418c838904ba0ddc1858403176d0e26045877706a20e641cd80250632097c435865503f2197c1e8830f079e0f442078bb703ee0de45a0425f83f200941e886550cbe114c18541f98bd21ddc2f1835104b200942f2827304be2e241c4839907a607e4196425f8bd21ddc2f1835104b200941cd8377171a1b6c2f28879011600941e8865f0d8621dc12f83b9118227ca1c4c5e50bd209cc3bb85e306a20964045802507a20e6c32f86c3172e2e241bc8b3d009e0e241dc921d13e62c741a5887e87130cb41c48237135d0d4601283d10d861e7c1a883d513222772229c40317310f56012835107a628221c4ca5707a628021a8c02507a2022c3bb839b0caa197c32685e50bd2179c4d289ab064244cc18582e701a609bc0bf803d006601fc23288eb01161ddc012839b0bca28bc50e8bbd17c20de42298b4b029e2892108c02507a21ddc4d2839b11d6283a045c5e3004a022c108877707a20e6c1c4895d12d60d444d28a3f004a0f443bb808b071225ac1a889a50caa197c326888087130094045877707a2195432f864d07aa0f744ee89a507122206190932105cd0e26012877701160f5450783890749084652b83d51329022e3bb802507a20e6c32f86c30bc617a41d883c904b2290c1ee808b042223ac515408b8bd21ddc2f18259004a0f441cd8a4701161b6e0fc89d08423009452183dd0cbe1b0c1e883b90eee0e6c32a8a4d06f2084436d888113a221f45a5886b10aa0c3a108c02506ee0de452183dd0cbe1b0c1e883b90bd21ddc2f183b1079209641c588cb119a281c4e2823716762e2442a886b042129361cd8bbc948f195432f817f21f1290e2f487770bc61b0c01283d10cbe0ec41e48259073625744ca8a3f929208dc5c6838b133d26ae32a865f009a014418949a58caa197c2f28fc922f20c2a4c8c02511870f4c531477793b20e6c01285e50bd21ddc139887c8eef00941e8839b0caa197c36185e50bd21ab417788c321420c2c187826f1f9205fc13a836d06e20f3417d873f080a00941cd8bb301162d8457b8b85010e0af40d987769187)) (q (ReplayFast.packedGroup 6 0x19d4349866709361152037c3990925010e11b889f11921b3446786e10dfe01bc01f803d008601c4249911710f60e5c22d83f318f2305c56f851d0a3e44f21f9c237113e2324249911708b601c4037839710f600fc021840707e600fc0218f57095217447ad4407846e227c4648493222e116c038806f072e21ec20384a9007e420c2e58d98880f00fc02183f3a106365a11bc3f3080e1e6c36b88bb046e08d439a8857014a01bc01e804100e20e5c22d8c5c8a9b0c3c8048238880f101c45b854d115616bc46747638f8a233a2a6c03f008614142c1854a880f00fc02185070b4615321f9c8cf0ec61ddc20388710b4621b41f985b910dd101e01e8041054a101c19082e70ca217b44678019110d1dde46787630b6621cc46784070eed1d8e46787f50b461d8c45947f587e6229c46785b9112d1cd601f803d00861cd446787f50b06223c46785b911151fd601f80430a8e168c44885b311151f1600c911711111e6e11a887a8eef006444147638b66225a39ac5a90a8e174426747318d52152a394cd6718ae1c960db8e208db709bc85544078792101a31ac1e1198517be734834d1d39174e70d914b1bad15ce6b492d11c4514ee76492bd1ad114b660c8d5d0366352227dc16b1b35134e710851f1a81124e0e2888888b721ec1c588c888ab22642d988b68893010402186750c6e1822203c321242d10062ea8e5e87e700fc02185830a8d0e96028804d0cca1964189436386c621842dc885e86c716f42df889486bb217c2d98862868703ec7fb42ff8926086210ac479042909b606c802b0052025c04c8fed04da119213bc0fb08f64ab423241f58bea462c483417f85e60c6a0bad009226609aa0a9d157046a0d8a098c52d0a761b1a096c0191271017626f84dd1efd007e02c805d1672007c00484250cba19342eb8b4501ce2bec0ba92e880bb01742eb812d081a0172096c12d00ba007c01e813103ea4602096c01f00ba04b40a980df004e193432e8009084a02dc0bac5cf0999054e0bc86c30bc617a43568115027204c416a840106d904b602e801f025a04542038131a5062c1c0738bac825b49b402e801f01be197c01383fd080e20d202ec01f00b204b409881151602039402e4131825a016400f802702962e02096c059003e2dec07380f316022da40538b65025a0df45b94115807a17a42f383a4816b1ad436081150ae5007e05a8059003e04c42e985c5170104c607680590baa2dea00fc6b50d8215c405a801f01d601642eb805d96d2054c5c2401f816a03ac07080ed00b20024212865d0c9a13445bd8b45161e2eb45f280a7003e2e7c0fd8276803f017406f801f20e62d6200fc5570012178c08781e1003e2614217896c822b11ec92840b5816a2bbc0798add00b2103456c40b580b22b642e68af280b303a408a805924ea054c57b4059822a03c406f85e30bd200f416a817f026202d45c8804d011a029c5e28b9f00b20d0c5ac82ff073605d45948bcf069a073441c43438bd2178c16a8b91245a2ca440d82b709d90bfe078817f168a045409880a7173e04b413bc37d179d04b617f872a80b303c40bf85e9022a178c16a8b910262029c5cf804d007a023480f8109016a01643b1873d025a2d141be837b179e0fcc5dc412d978a00f418c839b24ee2ca41a6812c82ff038c0bf811502a62c4a0fcc5e50bce0b020bfc115011a037c06c82ff014e054c5ea840910f905d610182ff01a9054e24489b2827b104c22a411581de03c40bf84d3175a02340a58bae8013276400441038bca17a413a826f24c900260fc80090e522fca05fc46f208100260fc855d09f6002202dc5e30bd2499416a9086801304f4081805f00b609d400480bf0bc617a45998115246209541a1835d056e2f340df8153233e2bda0a9c009020604542f185e905aa28a4932413d8206002493681159452421a081c10317e104360d8810c820707e42f28375017e07e42ae8a3117d603c40b68a3d0bc6179c5f0804b04ee2bdc01a85ef0e321c7483087570426071c081813d089201e425280a9022a020c06b8b12820702fc0b681f90aba28c413b8af70bde2fac0788a3d17c2012c01a871d0eae084c0e387190e72002428b853f0e3e2ccc2a88103102605d4084815284ef2f8402580bf03f215745188beb01e205b451e85e30bce49c42638b33089200dc28b8634801307e42ae8a31147a02fc2f185e704ee116c0048bf117d62bdc0789271098e2ccc2248445006e145c23c8be1009618d638f871902061ce418c905316c10436086928e88b709d42f285e9177a09ec1378ba0801302fc074827703f215745188a3d0bde116c28b853f00122cca22dc0bf01d200d40fc85e30e6e116c5f045ef817e07e40de81b316662d8429f81130bdd02b639280ac8b3f11c438f455d93b22fca1cdc04f0735144623b84eb20b615f2249c4930635134e07780e915b9119e0b6815f168d09de0b6818182d62eea098c0f12535040e5f892a117c102fe05f8bf30b9e040a05fc1f9017e040c0988485136618d458486550cbe0fec586830f11420ddc582413183f212144d985e30bce111408180430caa197432f864d009a03dc13b84670a221ca40c084d31f3607d4046828902620352288c1f9020609dc23385e30bce4c2c36086ad0b9e1522233c0f7009a12144d985e30bce1114985865d0cbe) (ReplayFast.packedGroup 6 0x2b760b5815f1a692b6e02680f501011e8e3d187951a1d2b5e65784df1b192b0e67181eb1ba12b0607480e317f52afe0728cec956f014c23c8080821f043c0f0925c955f08bc7e483728f5b0114666473d81ca03ac5fb41dd808e077226dc2f105ea32b2218c419006504360b29053021a1cf400687ad08611086326865d09a104f626d8421235a04f21adc23506b61b1a556c049008a3382554c04b00923a02552caa51e4609f47784aa584fe0a047754a9f953e2a9413c8f0a954b3c9454fc27b05023c0a096c12d12012a7602284db08de032217ec2fd050b0a141354a9ba23200ca2edc33f0bb52a4634a86669043078c0e08820895f02942574a8fa4160f9c772452d837206ec60741e3a11a14b20e8cdc91c36074466e41cb8396078c0e681df1985072e2e981cb0392332a546c1cf0c6b2a340f28634951b33540f58dc2951709e41408de6802711cc0094a89803224da53cc14d043929be318847f06ea41ea535c3cd21ad1efe0d687bf0065299e1528a5d8bc619dc3334a57a23e40ca2c2c5050b0a152a52ac113229906ae02681aa84570b3c1158252949b05a40b6816f1ab500560b3834b0029291e26391868217042c9664a4380f64c72520cd4b1c3606f461f4a3f9d7e36c40d88e52845f08bc1374a3d99da3a0c1798e9491df063c4b548d391a623dc2df88ee946306dc0d98d5e843b08740c24a2f81f20202515c793035901460288289010102a60b580a8943b0d5c36390dd035921c64388a1c85430c5c15049a58b5e16cc48647f78fee314475481c31abd1fde3fb81bf1349289603c807f0655287677a82bd190901061e08040941f00ec01c803518c127764ee83e112950dfe1eb837e93e73a7c736834b1abd272600d92dd03590c26103830901b1010614e8673008127161978a0e86030c0485386668fef1fdc6d049b381ba036c014807704d50e8614f83d9074126c624f87ea935f0cfc0cb83b2935711fc31b49a59abe070460d47018386313234dc70120210a6e14d869a870307541c04995851e0a541b8499186be4872196c32d07ae0f7c4e4498b85220a341714487878e121a4c2c4dd01952576145836c8c3b18747e44907862e3eaa292c7010a4923ae24c8422919f00d401d8c94919b00d401c803b006e35e460884c71ae5232e240810109e5232604781a4918b120427942c9859217622fec039007600dc6ba85fd1b691a3e03a868e896f0f9c4504445806208ac25b8444810f03ac13c9077010d0e6e138827300fe00c4232403d807a0e6a0d5c03d0355215601e8854918300f44f94513807a144a3f5c03d0fd522ee01e903c908300f4420482f807a20ba151c03d054522e601e92f0916f00f498f48b5807a45620a2c03d0289181601e8604916700f47de4713807a1c4a455c03d24c1229e01e92ca914b00f489144c9807a1322450c03d23ed227e01e8f2c913b00f47e54429807a10a21a9c03d06a5226601e8ba8889f00f42274897807a48ca449c03d2371224601e90e8911f00f48af450f807a143a445c03d2019222601e8baa910f00f47f24885807a4132441c03d1f31220601e90248a1700f4285487f807a407a319c03d0c6521ee01e8fdc90f300f47ea4033807a00ca040c03d010121de13c82811e1121d613c828119f921ce13c82811e0d21c615f82bb18c51fe617482ab0552069236cc3df0db11eee07c87ba802f06fc00b476b8d0a1daa05fc04b017d05ce0258172890f0cdc24345db8d8a1fe2192c0390bb5087e192821e90df1b34892413d88da04f2322c6810c89172607085c890db08d487d4311846a0c421b6c23506d90dce11a837286df08d41b746dd846a1b720f9c1f323f9218e15290e490c308d4803476b8cda1daa42cc2351fcd215e11a91c08dab1b548a4477d8dc23caa393c66b2581084e419906d04250b4e1b382d281530a0491c4013895213f439380a9000e004c22d40bf81e202fa0bfc2790efa05fa429cc591dae12a4764483d8232479c8644371846a0dc241cc1b1120d209e4138c9d08e2325a413c46f08ee32620a9c00915d212a45e7413182fa04c40a9481b895220f2109c1d90425204e01a80e10e1d052e1c3814b0a8d202e383833723dd202603c80770c6d1fd62dc85bf13051f168fc92e88f3711cc7c24777806e00d4607476385ea0bcc78a47359a22341c1788d1a8e2f0c8489982390e1a12aa37fc02b005e06b2352c679055602c4173469983fe431a347c08f22da461a323c163028d14761fb879e8927039c26d80ca88b700ec2548473219d1156325865b05d50b1e5fd81bd195d0a8614d83c1058e1c5c150444999e60bcc74444078cca134201ec03d119d0fce1a58e6685f306f40d88c3880bb19a417c404380ba347c26c8d1c80831c04352403f9b1631c40de8e8e807b2314021803f008200f4201840905b221ec46482378d9e37ca01ec8c5008600f418b8873242e0f244448237119100f602188c9007a191c40a403d807a2314021868f0d3100f6462866b0cda224c4399217007a08dc4444331846a3ec211bc6e10776010c8bf8331079a21ea039c5970359010e0218874807b00f402082a90792480a038c12b24d101be3408698808701bc021803d0082224c43982a50cf21ff2037c8c90ec621ec0218893046e227c03788890e0e0abc0388073119e19c445d85e30892))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e2455c235115522de37988b6916b08d445a4c61839e076c5aa4b31966231845c14cbf87c60f6c4ee4cbb83aa07646684cb9839e076466f4caf885a018264fc20d219a04640194a9d85ea2a7264ece8b02ce3562471c04b008a349a46fc72b04151fae07780f11e85158e471801911bd039602985630fd5032e17a80e501961cce399831a9933187c1cd4c978ace083264ac7072259323e17a80c499071c1c6414c8b8ea61cb40658d2e99070ea446086c6815702ac18b85c898f70bcc6334c79a146167247ec6b50d6623f47e74c7389b2137465c4b17962e399c13f8e8a98e3374474583791d1d298631c863100ee0a248d380d88db31b6463883d314c131c636c8a06975f2ebc6de49a58e3a02fc48fc0451a5110fe21f885c921f0b6c7e9807704a91dce4d2890f0b72247a037d0190ee601ba637c3f1243a0822636c64b0ca60c2a631c0f101de38e2630c1b116bd2d9e1268b6698bb363c6d792951b052f5e62e8bd71ad206d46a84bd798ba06fc5eb4c5d9b523acc0d88e4a97972f2c0da8b5e98b70d94139833906d908c696d834104620b92334c6690cda26f2629cfb321ce0ed2625cc4b039e07546e54c4b9c4607846ef4c47986a07846134ba9822606b2420cba910812f865f08f8c8c1b091c3064bdf97be3b7a620ccf309be3b4a5f6cbed24310d36272834c987b3da42548c8a987719ac4844c39837a317239ec1bd18d9038639e80e0983b3b4426f8cf097c3137c6954ad595aa06cc0d88c1697032e046a68be11c3d2e065c08be10366307a5c0cb811ac92f6e2728f949027002483a881308da2f6a60ac27f04f63b82608c19b181b0cf40194bf397e63aea47ec67905a2199a17cc2f91c25022e04588fc8e7b03bc39e4c07836e06e46444abf8cf20a9c17345d38ba62afa601cf2106f23cd25ecc4e512292d8e0da81b11b552ca673181b3194d15ce77b8b631b7d14b629685728ec7498c59447358ec61cd45ec8f3697f73b5c6df81bd193d2fce64781bd1b5d2f767988bdd1d312f9e5f98be7182a07046c44bf39d1a312c0e18d5897df0af47374bed83b207546694be99e66408a5f3c1bd037e31ba203c653080d2f8e1879227080d2efe19b858097772eec5df8c890366392a5dfc1b5177d08be7e4822f06e12f7e6e081bd194d2de65ef8e9895a72b4c5bc4bc3936a2f8c6a942f997860be40d98c1497c706f46234be1836206f46204b7796ee32fa5efcc75037a364254dd20b135e2a6a5eec1c118e92f6617b8f00963b1b0c3608b1c97af06e47114bd588520dba5e9d20b00652f3e1b782d90d860bb25e4c17d23411eb602387ac8907120c8a047a3953e1e8c38e4b5b9b3206f463d4b1598e606f46c74b07810a2d6a410cb15160e3c92296d0911aa206cc611445388a62c4a0f1c82103c614b497a8d4097870be46a24ad5987606f46a34ad3a2ea322c0de8daa936b06c40d98c24918f231c56c89b515a606c456a4bc18cee41ea0ebc29303ad2efe0e08c4497773acc62c81bb1c452ee661881bd1a7902b60568ffc83bf377c75f81df1c451d8e3b18734976f1c743bc831b05e20bd46704baf837a326a5d6c64d0cbe0baa5d5c64d0cbe0ba25d4c02103492e7e76f8ca703823dc25cecda50362391a5cdcedf1ee206fc6e04b978ca2443a5cac64b1f89146e5ca851b1ad12e568e381c1037e308a28dc51b18b12de675a8d6b0386316a56eced716f239720aecadd02b92e4615580d8971735ac62d81b71c492e2616690f6970306dc62a4b79836236fa5bbc1bd180d2dc614e8f2896cf1b5c8c6437d9bf23d241be8f0485db0b7c1764b658ca24b3a5adc0c505e60bd478945ef8096011468643478bde35546ad83471ab90d365ad834d1b4a0d2c77a4b6386963d6a5accb591ac90fce6ac83f31d152d7667684df1d992d6e1a68349068e35da05cc66d01712d66750834b1cdd0d367778d99069a3d2a5abc04b009201146814b41806e00ec01a8c1c961b487c3ae8b0c95832b045a04b498f363e3c2368f868f5b012c3d64161850209f46b7415d82ba34c40b08d5a968f09d41388a9e962b2c1c58a4b458bca18c45c24b438092011c6e74ac181de2b025a0cac101e603ac62a4b3f806e00e401a8c1096770c841cf4b35839e07546e64ae983aa2d02561cae915852cbe146839683d333cc6f081e91d811e6e237879a95db2bb47af41d183a23d44703837b1e2507460e88dfb06ee37ba0e8c37906fa3c220e5c1d103952cae01b803b1b6d2c9e14082791cf12c76091887e9637179c8454aef808e2bba579c1d91981204e01d80f110251e8e0238af28ba703bc3d141cb8ba6072c66a81e91b852afe55f87a295bb059456e4ae983b22ba258bc27d050239a255fc0f3157d030604a80c0960f09f41408b071de52c165828f44962b2c1c57d4b0d8bd21b1a583c27524422a7a582c4731e792bee13f8eec902711cc83a474b90261cb43a54af3809601246f64aef809201146624aed84fe3be22f7c5ef06920d2c7354aeb9b3e09fc6bd4ae983aa331a570c24906e513ee52684fa945f0214419415d82ce05940ae8dd283af013451741d1839607440eb81d319812b7e125839305b12b0656080e901e231ca560cc4b01da3a52070cac119c6038462540e381c62b7c07680e717ed2b7e62a80e119d9038e07480f101c6300a120c24106e1) (ReplayFast.packedGroup 6 0x13fe0a0813f22ae13fa4eed20b0bbd0e3650b8a191416272c1c68a148a93277c4f684e513c5141e283854893b706dc6d448d1943e071452c47338e66031231fcbb9077e18fc52f88d114b126de55189dd136d169e2d389da8d072a0c3418a0c95070f0c1df89ac94d7100c79b4a4f85ea2de22bdc0a5025615ec61049c59d3238ec0d98c7493733a949518d9c9353367475281bd18fd18a663b86291d39241e29683a72129234636790788f4f0e2c5584799946e0f0c4e3470b80ae1e6411083e7040a12dc3d3822107ce081425b870a915f288c1e189b8903b1a4c187479980ae067c3cc87a7a0ce2ad23ccc19f0e171c2c8328abc8e1716bc2d68a968a070ca428140ed81da44da381d0cb25890a6e272829a8c832ac43208a988d170f5c46146898416082459187c514611a0e1df83c11351192620185cb0a35169e00c8a04873b2a540e28a82862727ac00c89e680af015c55a839d00af0c4c4838acb152e2b3c34485ad157a2b443d388051032169c02b8aa68b4f2b3c2d3933514f50c4e1898ab5073b293c00c8ab086671c2c54943138626241c54b8a63159e19243bf89c506660fa450488d107a2169c2d185ed14f620bc328839d138e0f344574649920e298c18983e914120a7c56786450e062a5c1e88a370d1620743cc85ad157a2b443bf838b0b4e17b453d848f07e20fdc3358bb50c910c4e189890714c61dfc54b8683138b16b455e4683959e234454b84150b4617b42d3882f0ca2123c33286590d060eec1e089c7048a45a2341ca7b0cd6061c341833317a228241348a6b0616271c807840316e202945714313920e2a5c5318a3715a21dfc4e2868b071616b455e8acf11a22a5c2d185ed082a169c417848f0cca19640c38a7b17a228241348313061607f4204840306f92f463358683053e0f4c5e88f28920f4cbc00c85b915251f267e48b648a1347743e4890687b319e417684d087430f641d044398a1210e225dc3e71b19039e07384bb22d50e96250849f074a00ca6c6c19f041e22825fcc3e721d52b5656a8bf89b132ebc7684d859b0a06d40dc8d6a9b0b354c0df8e2496c739345b18eb4989b0f9c22b4c1ba4ee2db2520c267234d28c65208a3118a206c460d48978d821ad444b4bf99ab631340db8e1687434bec7d383a089b7136c0de8bf8912f1b0c44b87e68e9701143a540cfa012033a61ecc3d1edd098e13182389b0739146d081b71901360656f8ef304fa3c926bdc3b9079d126e38286510cb2126c8b94d799c3207846ea4d779a56386c0f68dc29aeb339c0f28e18917b1ab436088bd001135ce23f919b00a110860048425084135be7528d69069639ca6a5c037006a30625b3c21516ce2ada4a7c28d04a51fc68bd87f09297252c4a74d4994ce0a9491a487784fa0a0443b82831ddd351624091409a7b151c24091029a7712140284d3585e209e491b4d2b83c2079c6eb4ceb80960114675450b8a1610e40194d298e0e0f9419090e1081e0b8c5cb8b9514ce124268fc89d06dd2ea60478ba89083044c42047b78f6e1d62306c6770c193466521840e9a2310241b6498b881e262c1cb4bcb82c605bc6e94b8397962e0a056c0e90159240635b8544877b240447a83bd11c91e263c48acc91bb23a41ef88dc9a1f21947b14d09877e29225dcd109126929de0809186874701e41d149f1960a1c724eec31713e10dfe1bf89dc94033d7c78d837b1c2123761ee88dc8eff1dfc56849fd947626fe00c8a76871f24041c789389347268c52b89be93ab28044ea801913f918fe474863f13b52aae5dc899c93032aac04787b29107067c44147898f122a8a49dc99f12d607144c04241872609020efc1df1275341e00c81c51545253617c8b1705022b524a5c94d038a252a5dcc01912d1256632f86c311822562461c8c3141123fe47f8acc8cc3198426b92b295eb2e0c0d98af484830ce41204a899772377a47fca8911fd2dde5bb8cf099af31ac6c281bd1d0d31ee66b8bf998f60bc417a8bf898f731ec5ff4cd789b606dc179c2f305e20bd466b42f399ba0bcc71644db89b636041798cb483bf077c48e446d87ce08220efc1c512050736690846d1a5107260ef81cd03a6072472941cd9b9607347054d0388de11cc7c14c599a063a640758c589a0703bc0748c7499c72bb41418a9e8e432aec3908abc99bf355c1788d5e99a71e6c7ca4a218d9e1b345104ccd8cba225c7d04cc7841a0e9c10349e9949200744f442178052085a36ac32f0da9105e004842525262e145f58af716c2105c5a54227844e415224ec49d01b1318626e84d919d5315665d919296eb079467446618c9e1984268491389a2091c44048f9922e244c00c88f895e73c4c68c8f731eee11b40bf475b84321d6c2e040ab8ea61d54396906101552a360d88d988c6b2a3431a81d515e52d3e6308b4f03ce2dd25f7c1192299236662a8bef1d29172617a85c891ab236446e801911a9004e0768012842703c41094c5ba31246ca608d10718b52bee0cb8c1089f7059427d4a8d830e2a324e2c333138901ce04e8072930b039c4c249078cda241a3fac5b30fe92b7e1408afa8f4b0f3456f449989321e9241ec1fd107921560268854998b19ac75c46a18d0a46da128c2510d41229e01688a682ff01240bf458d8a1216323fec2a50ff9116e076845a9007013c40148b98de6)) (q (ReplayFast.packedGroup 6 0x15440e3856f00a600bc1678309044e0ffc1f882db041a1e4c10480f525d2193c0d686ff148e12e435486b30d6a23f4084811322ce1ec40ae872b08ca2084177919108d61454300860b01de300c6fa460b96b22032300c0f301e231c228ac5150092011c5a182ff1bc9145638792370e3a1d0c3ab814704323742184c3f901fe0c22167c56f00a61bcc6c384f4844f173c113840f07d20f44017870b0b8e15bc029844d024e182c37f85df1b0e08046d182730d661b7c35a81130c0205742e9856f18ea2b8c23b8aef1b2e1a541ba84650b56467423f84a5059e2a7c28a916720b1182e2e784f5005d089e017870b0b9e171c2b78053024e0fdc204842d0f2608248c38a470c9e1bfc2ef84cb0d521bcc11382a508ca29bc172807f243d089e38585cf0b8e0fdc113402f8e16173c2e3856f00a6049c017840307e21e4c104864f0dfe177c3798227054a365c1ba84650b56135c03f923a844f08243c9856f00a6193c37986ff21de1f52017c5c70e1615bc09385cf044e0fe41fb82e3172e00bc37f8201020e365c2d5925b0cf2134410e8d90805f089c1fb83f907d20f4438585cf0b8e15bc226812703c6081c1ec86b30dbe1bcc01786018e2a442431f9019108e201c3a78a2c805f078c385802f17a10f6681b84fe805f2f2c1718b97172a2b043d98551038e00bc2d5927f027e0f640848fa31d6a08643a98743028e3812017c551038e145c29f8601027200bc01390f308c9180603e8d5a844f1c2c2e785c70ade014c09387930412140c32786b3044e0c2619092f8844f140c5ca82e3172e352497c41278b8e173c3858551038e0f3c184814f243a1a0c0b481270e7e368c1058d3707d20fe41fb8795141a180423b82270b56129407382190eb21ee450584ea844f1cfc3ca85170b5202f405d80770052094c1358511044e286458b827f0502005c6b8460199fa3ac2113c037007235c2093c5cf079e0c2490e85c70d0605a4385814d029e013c0e381e303fe07f42ef81ad00e6038c0418b631a96369c20786290c16049c177821f11160c8c23582270b561294300845f143a09fc6b88e6b037a317a50eca1d04321d4c3ab872d02e6031468a4a1d9d5e339c67584dd226d18061e78d9509a20b2e7cd8ad2844f15440e385170a0a0b2c6cd41278b9e0f3c184921d0d062b9c0f185df03fe071c385814d03fa053c6d3840f0c1618a42e38551144a30b42f286f315a6180414985eb04d628742d584a50cea10d45588c150a22352c5b180e302d2049c10c875702e61c7423b8f6a824f038c6278a991cf63abc0938ce7044e39aa50ec5050dae2872573cae716de06f45924da7a43a36761cb829515a5366e59f8b630c5205a4616888b064611ac137857d0a221f6c38f875704fe09ec10c8e64985b2894550cf9f15a50c262e385cf0e1615bc02983090e7e081c03086ff1b0e01e42c6c6f308c90c2661683f707f2171c2e78309185a0fdc1fc83e90b8e1c2c2b783cf0b9e071c2d584a50b1a1bcc22f84ff03c608742ef8201020e272413a868302ba2f9c5608b631a96351c6cd8aa115c5366e3ee8ad28b1b2b04385856f079e071c341858d0bbe080492d82731a8e2f9c0ae8b631a9618a45718281154311dc89b9239154116360f18141027e01f4861430995821c2c2b783cf0aa2071c28b90370de61a0c6cd820103c614fc5e88bcb061218c42c64bcb82da2f2a6adcac100f6056c31b858c97a33ac45e88e488b1b3ad410c87570fb615f423b8d5a861336842c683090056009c6ce458d80f201dc2c684649b4300c40168d9d88ca01f409c4d9b8ade081c37f8d97a06e1bcc3ff846500fa3f6a616c5c70e1615bc02983cf0b9e08343c982090e7e193c0d686a90de6044c61685ab1b2a29bc5694d95879e19d46c9c63115a530b63ff870a949730b46ea439d873a292a5f1c4d717c5127624e84d09b231cdc1268ab69b1b38946b581b91d69361e047864e9b0b32f47514cefa08248dc3ac82191d2d32f60b3816b1acd30166028cbd19dd34962398f888f8f1f1c02580451a491f1e38e91370f8e4b6426e8d249aff11c423a8f7e9a2f0d94386901495172a2c6158d8704f635f2615c769185606f46e84a8b85022a2c13c87691afd145628a8d169ab711d47b24b6396c63ac2327c5df111e053c0d641f9943a15b432781f89a8f011c0228cc8997b06f465e40e799ce386426e80e682d3351c6ae81691d6133fe23b84731ecd1446024804519fd049e6738d5d1d621374093812b0a21353628f85109a8f05b40b28da69a6f2e747574cfda16a3922659d1870a06403a310c62106e9321e9448b6c95c73d2c5718dfe98fb1bcc34a47018e02356a63bc0330a1e108a616cd37037a30b263acf4d1c020dec7884bd18366321a5dccd47036a356a406cd651bb63b143b48ed5101a1d125dac1b91ab1203639c880c827b38646738eab027a3ab25b8c28f04a507e637f846508f60dd433081f908412d8e6d381bd190d2b8e1bd8f0e9563185c34a4aa3954606d40df8d4c9547387c0dc8d649543137467349ed9b0a2d8a348c6911541275e4eb81c513d9293e28d890716ee100c5274a9999ce3aa417b8e7a952b4874915857095070dd47fa4a1f9d46366c0de8c7c943311dc38f4a158092011467e4a0d9c7a364c0d88e9c941713744f1ccb30362336a4efc4d70b55) (ReplayFast.packedGroup 6 0x171c017804f0e16053c0a6921d001e368c06180c507e2080c2e983e907a20b3415b8551038e459c07385ab0a2e14142a586a90dae15b44f6847f19320e8c040827503f208641a08757046211cc67f8477036a3952118c7db0e3a15f402480451a0907e68b382cd068e10c455687190e3e1d7c74287b51ce1039e90e91670ba612ac2e382cd0e1605340a7804f056e071c25285a9099602c405982e5046221fc33182a70a1e00cc45c8273082223ac22e844d242a020436e82750bd6039c10c87550eae1d643d4877b01e20d0479d81f9063d0d065518b9c83f333fc273863f143503c638e84330092011468040e7859a1c2c2a881c7068e10c422a8a3301ce23448108714818b0b3415b870b0aa2071c105840f01ea0234974811505a24bf425284b9119a237c17782dd03f211fc6b98a6110f2469c2f5827508ca1044062834101de318c0788396868311540798e971ab20d0474844559daa3b146b283418a3e0d12062c2cd06820bfc10c87550eae1d6439c87a90ef6115479d80c518ba38e441c8ee888ab1c7421980491df90d06166843105d60d02218c4311daa11d4762443188ee11cc76342eb86361de43d592370866012473f41f99b020bac0fc8ed901de318c1cbc1b11b1d0bae17782cd056e0bac17f8219160a1d5c38e8049072e464471481b11af90e5e5a881b1163d0bae17782cd056e3fcc5c3919105d60d0673b8e6707e60c92175d23700923a2216ec2d1022a02347fa82dd046631da16ed2e9011a03d4182919111fa0baa14bc4eb04cf11dc69241f981e603c474d40c79daa3b347628e6f0f5e3592062ce41151a3a82061c3f707fe10b41cb820b051a023441a8073854a1caa007c02f243a1c2c0a6814f009e049c15b85c70b9e15440e380c307fe100c1f88ac104ce07f42ef81ad00e6041c1a08083059a003c16e819506ca031423e8a9f03f216ac28b8b67168210c41848297018d10c65a08b0509f50a5e1848aad08a907e621084a306ea13420cad1330e1a08e2062c365093a1a5406285ab0a0a22f42b686b30869031621084350d561acc35e81f8801f0b3404d8083020e177c56082b70e1615440e38b3f032a1a9417385ab0cee489c28b82970de615b422f8215139209d421880c51932003c06383091629031e5568ed51d8a11d4063400f801e3cec27dc0c70092011467d400f95820c2455684fb018e0ddc00744fb955a286474240c5967e2b0427d8bf31db208643a987570e5a34b4062804505ea27c227dcac109f62c1474d82190ea61d5c39687db106615f460244fb992613ec10c82ff0eae0bd43ed860b180913ee59f8ff308aa0114005852b180910c61668a1f0862011438f8a1908ea3d4a218cbfd196206f46724297967e0b340838ac10e1615440e382730c62360414b808108d6031c0248045155a33ec184c4db05fd0b3627d8a4d1b09031e560870f0e3a1c7c3968757180a33bc10c80c709ba28f2133d21d0e1605340a78143009e082c5188ad50a2a0c24379843105ba0b3496d8601043e034c8d391ab0d26099c1b588a50c4a18b40404601918e0d9424e8569094616ac30081af0d4617ec2a5460186ee1e5462444a38de6013c2d484a30c4e06bc48986a28947195c26b92150c061cda24ec6f30afe15b431581af0a0a277a218c6f305f228c456082b70aa2071c0ca856d08be10c42d58517093a087c15291a704ce020224ec44d1702127464c8377189208643ab87db0c1638bc0d98c68893b2e0433086008613487417c8281170228c410588c715821c2c0a6814f0286013c15b8551038e0c242b48725059a3f241ba8b41093a0bbc10f830b05fe0c6c23e84d71fe61de42d592370fb6145c024857d1d0912761ba82dd0d2a12742d5854b0d562e2420f84a28f6708fc040449d86ea1274268807921491c9622682f905022b0415b8551038e10c42d585170ffa1c9417782ff0c011c9617c8ac1056e1c943d947fd8c621b5c33b8a6e8f670a0430082ff05e21e564da8e328c032cfc1408b810c02002c22a443196ca19e43528abf08621342392c2f905022e0456082b7255e09cc1128abf0b56145c300866184321d5c3ed89b51cc2182e23b857c8c033fcc295882b0e4a359a295c57d0fbe39d46b587652361115650c8edc86130a0456082b708aa0b747e4830905de0bfc3bb8ff1155248da184cfc9056e154418481af0c6220242fd8bc1093a16142d54309861200dc01a8c2488ab0a0456082b70aa22d9459f81950ada1acc22a82ef0ffa0bfc18d86791fe21de42d592370fb6145c025857d1d9d115615b8695044e0c24318880917222972184c281061212942d5851708aa3fcc5548d350e3e3a1228aca4d19790c26140830908ab086417f875905e202fc78b43099fe62aa489b8d3509b23c5a113c27304e200a403b80d8832b14142d586a5157e143a061c02f243a1c2c0a6804f024e171c2e787b303c607fc0fe86ff0bbe06544c58327110e09ac06186f308be15b4315857f0d5e141432584550a5619842d540c3805e049c385814d0b9e48740f181ff13160c9c0a781ad0136140c0fe819500e6177c0618ab710f21a5411382d71f5a095a061c5cf024e1c2c017814d243a078c0ff898b029e06b404d81fd032a01cc3d985c70d2a089c06186b305d71af42b6422785d619dc6c9402f824e0adc2e385cf0e16))) (q (q (ReplayFast.packedGroup 6 0x42ec878832a802b173c003840303c61c2c00783e7219a2a3c0cd850f0b8e00547fa856d217643c43798c2c802b173c003840303c61c2c00783e7135e2a3c866819b0066229422e8aa0800f003c2e783e70e16171c2a881c71582005400b921d24b63f647ed83d90ade145c29f854100fa01ec0ad86f3141e18dc4108da104de001c5a18ff30e3e3b72003ca0f04321d5c3ed8007160a1c742be80471bed001e10c875520c2283c0034017801e00540cd85cf07ce433438585c7002e0ffc2168a8f010a083444786b921760362042c00f002a173c2e3801707fe1c2c0a68d9c802f066c0cb83e7219a25643858707038e103c1d583c90752005c2b78085083200cc119812f0ffe16aa135c477192607341bc8a1e825f131425a812e810b15bc2a88085015602cc133cea719260de46f0402f8fb61c740238ddd1a6200bc6ec40b3859a2cfc56082190ea61d5c3a1826704d602cc6158aea84d72b0413542b58a0a1cc481b426784ce2fcc0e683790ed23662135c71d008e073661981bd1a7d02ae6b9861f101102162b782cd167e2b042a88233111e143c01988a50d52152c2d584d7240a0c2c3188b47010a2d0c218870f0e8635ac3b48de0810b0b3459f8ac104321d4c3aa87570e8641840428b0518561c740238d32810b0b3459f8007800e48e413381d0800f012402380071bc630a46f7881b1bd5005e1668b3f15821c2c2a881c7029a07f40838085162e005c0558d3b1fe63a6c13585ab0a2e14f40e692150e5e33ac38f8c051d7a3b5417a80c684d7129426284b5020e34ec58b8b3f158204bc67580650f9609ac46c8b5916ba269a135cc4109d504be20c84791fda1192055c23304d6327c20d8667098a04bc2d54017962e07f41668b3f15821c2c2a881c7086202ac00b85ab0a2e14142a581cd0d521b5c397856d207e3b640638e9b04c733cc17a8c92818f2614679401783fa154425285a917c6005c11280c7242a32643d086dc818f10c458b82cd158233ac07388d9018e3a82055c43103fa15441198aad193e019420887e1002e16ac28b857d1d8e315c22d8ed4802f16a400b408583fa041c385814d059a2cfc5608551038e08643a987570e5a021405585ab0a2e14f490a9197025e34ec6c082cd15820734155882717e63d142e48d2c825f08cc1358c9f0cce10f433d40ab83fa041c0a684c5096a199c1358d3b01562b7c57580b30e7902ae0fe8107029a34ec1668ac1038e08643a9872d0eae2cfc05582c7008a1c741558b14815707f4083814d1a762b040e38b3f219a02ac097846b0102098c1328694855711dc6028a2f194904be310812e8157129416681c704321d643bd8b3f219a327c28784190ada1bcc13982ef05fe0c740978827057a02ac67c412f859a08643ac8757134a04ba135d0cd047208cc64f850f083231f42b64085859a2b040e382190eae07f43858b3f0aa202142d585170a0a152c35486d70ada19ec0b0903f1b020734582903f0aa2087a0e6c7db039a1c7210fc2190eae1f6c10f823b84ce3e1c23a8f92843f48e40e6c57d008a30120b0c2390466327c452841f152102161668ac1038e08643ac87b903fa041c0a690cd094a16a45f180170466021413a8063010209c422f80b3027b2c54062c4eb25b2137468640b384fa05841408c38810b0b3456082190eae041c59f808501662c1438e8045058d02ce6b9805108d617bc38e4085859a08643aa90610ea61cb459f80b3018a2fcc097846b010209941cd81cd104e0214647412f859a48e40228d2c818b08643aa906104ce48e402280071a4233e440d8c08816735cc028846b2472012c02280071a3a348c67b881b1801005e0fe90cd193e143c44088eb09a2485433a86dc802b173c560800f07ce433438585c70aa2071c10482b30416053c0a6921d167e078c5c08a3107fe0b3456a894d0186005c05980c50b56145c28286611fe61ca450c857d00161f7c3ec87650e7200541398a832055005617c86f30ada08542f580151aaa303c15e823a802b005473a4127824e30840d98d4e824f06f40d88c42818b25642d48881098a031200bc3e70412487451880c30e16053c15980170b5614142a586a90d6215b481583b904e60ad445240c381860ddc62440c58e0e02cc06282af060a199a062c26b04e601fc03b86f301b209b42b6802b0d5e04ba059c48500a2087c86940178e160f9c104814f05664334440921d14622e045608551038e101c26883b90cea3fd400b82190eae1f6c05987dd01870ddc0618c130366350a061c1bd036230da059c267136a398472c8d53005f147c2be401786ee312481f8b8a801f173c3858127005e053c0078da3002e0fe419088de802f1c2c017814f001e368c90e814d009e049c2e385cf0186031416d840f07d2080c1b280170b5602cc0d789ec81671c2c282854b0d521b5c2b686a313d9005e16d81f90ba60b343858551038e129426380b313da11f41478b57010211ac09e82190eb21ee4275804300760524155801715ad0aae05482791b5904f65ab81f90ba60b3409e82ab164e039e073803700763582155cbb51c2907e65518d3681cf1f1c89b8a191ac6147c02140c58e16173c093802f009e053c0a6800f1b46030c90e85c7018a0fc407384c70b5614144f681b50cee208c21e82e5055600ca0dac21523c218c2073c1270b9e) (ReplayFast.packedGroup 6 0x2fec29681c7029e46a40fe80c901962dda00ac70b0bb2160c8ab852d1352425400a81fd017f0de45444015a2ae146c1e78b7913520a048668ac117f614b43858551038e083483e8c970ac2320c36e8015175e05ac10c846f09b21eda00acac10eee3b7c00a85f910a5001e38580050bb2160c8ab8007017e100c5eb40bf8bb2161c2c484ed00e70fe48668886808703245f040159d4a005476b40078e1600142ec858322ae071c0038bd715ba44a41ff83f101e626e4104820b029e46a439f92e905b61294021816b04321d643dc92d91b7a06c472d4043894a44a44dc828115ba03cc05f80159ad23b440b3804b08de136489b40078e1600142ec858322ae15440e38015000e0fa41f383f703fe08046d1815d0ba6042402182190ea61d0c92a85531c05010e2ef8edf21a63a1c6ef837b1d49001e00a870b000a17642c48587081e32bc021800701ea2b6c146807325bd010e597812e802b1c2c00285d9213a16242c3858322ae0ffc1f880151b461bfc1e78007029e0adc16882db01ea4ba40218ada817f00dc01c8d54808709d42ec8587038e1f541778a4108ca057402188cd0fd6086417f87591e8602fc79f40439bbe3a941bc8ebe802b1c2c2af90cd0776023c0c380a10bb2161c2c19157038e065c46083c907561cfc8078061198e41f464b80770ac2325436e81450932089406286370ba6338c4718edf01ce08643ab80430466005446682710e3a0bbc64580c908a23e32021c75711c6338c14186030e6a334c645871d0076010a062c70b0bb2160c36e86750bd641f48ab81c7103a031429b85fb099a123c2e980c701e3459c4718aa501ce08643aa87570ebe1c746818573047a3bda073c16b02ca4a42064c4d909ba349a063cc1d16fe35bc4d389cb0ed6285a062c60f0e16176483e858322ae15fc68b801480c731845ae40158ba63b7c5768f7d119a37046978f951e8e3e440b28a9c800b172c002400f9d6a3a9c1a48d6a800f0834105814f1b4500162e7870b0b8e003c1f390cd000e00340a7814d000a100c07f8a8f18a60184047879f110e00cc22e8ff4800b171c0068005002900361f390cd041a1e4c39f83c90f3e2a3c35c888e800b0f9c86689590e0e15440a6921d000a0f243cf82df081e1ac45388490800b071c141873f041601848078077085a129426384b9099608ac12d82cd0cce17ac002800d006e00ec6dd400d84762a7c2e9800d04322ab474d871d0e5e3b6422480c6801b1d543d487570e3a003407840058bd60b342e988090c1e185c00280c9018a018c10c8b27027a3a42062c8771dfe09ec79040638eb21ee43aa87a900c613ac0218433082621cc06240c996ae0b342e980c91fe208643ac80e71afe3de478c83771eb1039e0a480bf08ee3e02002c0370076001459585fd21be36e2064cb570ba61c743ab821901ce33b47668a3d16ba032200ac3e70b8e04bc20783c90e7e083490e8014825f0ffc2168c5300c20aa496f401587ce43344ac87070aa2071c20782cd07921cfc2e9820b011e157c1d5900f00c2129426384b90b52132c466919d002a005c30486dd1b02485402a812f0e3a1d5c10c80e71db10156025891e802f186440440158416053c8668233193e143c0b08422800f003c2e783e7219a256438385c70e16001c00a840305162a3c1298fb30f3e0aa419082d715f63fd420f846115210056003800f07ce171c2e7870b0aa2071c5608147081e0f241418015243a0f6423686f324b63f6c28b853f00fa01ec0ad8637153e233c00b8b431fe61c7c7518e8506ee3af200bca9f04321d6402a8084802b003c00381470b8e173c00a8016828f0ffc1468a8f04ae22a4129401787ce1c2c5608551038e103c10e83c90506005c54f826700070b3410c87530e86000c042826b03a1021610c8757010a1c72001c037006a000c0a38c0a810b01240238df0802f0a0c166870b0ade2b042a881c7035e11f45b891cd056a202411285eb0b56183c252801700c62a2c3a287430f521d4c10c8b271ab23a4474b851f086d005e5a082cd1582005c5a1843120821c3c3a48767010a098406c82439856356206cc08519be0bc43b48dd6810b373c3b48d56802f08643ac801700ab074402a814908ee3d5470683791ee9005e3aa87a90eae1c740248047001a10cc6f54015800e003c1f3870b0b9e053400a840f151e262c4a74015801e0f9c00385cf0b8e00540fe8d17033643344ac8707038e0ffc1d583c90752005c04280d9043f2a7c5ab82cd158208643a987570e5a087c38e82ab104e3d145838d2c843f00dc01a800117ea20cc60f412f8f3635fc7c940858e1612741668ac10aa2071c0d791cd051e18dc2fd846b0b0a16ac2528085025e2c9c7488e95027b3a5c93e8e92825f08643a987590e5a1ee409e84db10e621d42498876810b2d045ab82cd15821c743ab821901ce2fcc75083771d05005e11c81070e1605340a790cd08fa485400b808501b3324c74483771d4d021606c8b41020e11f454f82cd01090366301853d0db9021656081c704321d5c083870b0aa2021404082430dba145c118821f160902163aa87a90eae01fc235825b0e3a17ac36b800d0b561294078401780660964452841f0bfe2a4200ac3e71f820acc518894f0506030c56a4007801e0f9c3858007080626bc00a921d07b204e435c807b00ea)) (q (ReplayFast.packedGroup 6 0x171c2e582211df607fc659800d0a06262c19382cb0442013c385814d03fe3bec659898b110e06740a784bb0a1a00448f286f90f7e1234379860d0c610046027870b029a08840ff8efb1966262c443921d08fe2b4a006c2210b961c2c0028efb0b8e000c0ff8cb3243a013c666814d0976164c28687050b221a0c00684090c52004497991e50de630b41918fa315a50046385814d03fa07fc659921d02d200345b180e3009e15440e3875108ea0044616888b15a611fc01782190ea61d5c3f687db0b8215f428f8c731b4900be07180631d5e35749728d4c802307fc659921d16c61d4423a870b029a07f40b4800d01c6013c2a881c70de615b422f888b15a60a4c31c8c990a22004410c87570eb21f6c01792a70afa09fc13d851f1ad900be86c85fb2429004654c8eaf1aba3aac28f8548801b48746ce840e8007001438585c70b9612ec1108efb0b26143420183ff07e20f3c15b800d0412083406485710ade496c97486f325e60884560870b0aa2071c00882ef00063f24055823b104202cc5a082cd005e1de418d803f1ba20de4745400385de2d0456082cd18da29bc54f823b00062d0c38792370e86090a008cb4104422b041668551038e1f541138809168e08ec0018b430e1e1d0c12180d9246d003690e870b029e001425d83cf07e20ffc20185c70b96088477d859300220a940068fa1041619641d287c5061609a43e4400d854a0bbc16682b7038e07f42e99227047220748998195001a461c03c8077002e4024018844308ca459c11d80551b0248dc38e92131d35004611083ff243a1c2c0a7800509760f3c1f890cd0806164c00886891f42082c3288665093e12843e282e700662b54123836b0185004690e80050e1608841f890cd199a12ec1e782b707fe100c1dd85c70b963bec2c987050b2215440e3859703fa04f434a8b8902ba004459f86f90296051c07a908f13e60e320a3c5d3059a0adc10c87530eae1fb40a3807f04ea110c22580310cee10ac5ab83090e3a209c2e081bd15ad051e7d18271043d03d62e982cd056e2c5c7f880f500fe110c22580310cee10ac0a340f59f4609c407a414ba43a2cfc0fe85d3000a0674166870b029e433415b850d038e1efc30686311b0208ec02a871d0eae086474d8263246d00460fe81070ba64874166870b029a071c979839b22ce004401f814b04ea0c242188ce902fe39f20a5c879192500460fe85d3243a0b34385814d038e058413a814b061208640ad82c70ea60044396920d10663bfa0a5d167029505868b381070ba60b3486681c7010221e4235845d168e03d4459822502b5057616882e10ccd04f620182210b9607f42e980050b2e06741ff85c7243a0b34385814d029e0fc48668ccd09760f3c15b8efb0b26143438281c70de64ccc2b688b325e6117c11282a7027a041c5a0808104ea099411f815b08622ab40a587191abe39b474f875f0be9056e5a08309043203fc79d8f3908ea3d020a5c5d3059a10c40a3c14507e60cb20a2caad176d04f62e982cd056e071c16d82e122ce3fb4333816115621ac4410823b01fe0864097c0f51d8103fe3aa87570ebe1c740248045142a33d42fa8cac81eb2ab45db8e9a81931aa43578570818f32244ed8e4a800b088400240b59b823e5c28f8f8a801b0a940ca82e6800b003400380050e1617440638bbb17ae48741ec80b50412081c2b786b30de61cfc974871b04ee0c1c3a340c7801a31bc002870b001a14b400385d10aa2071c20183ff07e244a41668a7913720824102820b029e1cfc04692e9022a3ecc16882db070e13bc44f84b308b2290416e856b0ad2119420880c716622c6a063c52d011a1164177838722ce4ba425984a502961cfc15b82810d561b748c885eb018e03bc76d8ec90a760d12063c2ff05d63b6c23a8ec8801b00347ed870b24b647fc90e80050f1a15bc8278d96801b1c2c00280c9000e146c53b84b32226174416180c707ce0032063c0c714ed0036866808f151e26bc006879f1fbe00cc0fe8ff508c21c5c34a40c987e2001c002870b0ba24334064921d07b2496c08987930ade1aa4379904f1b4200ca064c3f10e16433400385d101920ffc201800516f226a453c828101ea440407f82b70792177c37f812f18b204f407d81fd1fee15ba09ed095038e327c5bb808305ea1cca097c6ff09de227c097864f035a1bcc0a792ec825f19e404e86a5049a111a07fc70b000a001c2e880f50192100c1ff89a914f20fc486683cf0e0e0eac1d4819b118203fc2b781fd17be293c0028007091242541bb8cd700a2005c80a812f07162812097c9cd13a216cc4e540ff8e16433423d9215041a03ec22c808109e62904232851914c22f7a07ac70b000e0324002840307fe174453c83f1219a1aa435785710ada053c07a83c90dfe06b404d809d01fe34f4352889f051e2f7a07fc6ab0dba03fc52e40f5879e066c1d584030e16001c06486af0ba21aa42b686ad0d5600141f880f50a8e1b5c10a8419096212f433380ff8f622f7a07ac70b0dba2f7c35786a90ae207f40a7856d0d621ab435585fb015617cc0b040c994ee444c1e480c79b461bfc0a785d109de15bc1678464818b3afc0d98c90802b328c0d98eda800f001438585d90b06455c003851b0806001c38580050bb2160c8ab8b790a360ffc1f889a9212a0a0400a82b7017e) (ReplayFast.packedGroup 6 0x1ec12f400b80b2197c361837104d2015415b802f008a002c0d88b0915f22c0c0fa8afc805f0a0c14580090076019438e87cb0eae00bc10d8276805f002421287630362137414b400787fe05fc15a85a50bc617a4047890f04d21b0c1b880590516179431883f1004a0aec39f83c90352071c003802f02ca011c5a542bb8d821ad42b885e50bce083423485550fea2a1a15ac17f0d821ad42b888bd0bca179c2d5826708d21554320417f8d821ad445e86550cbe1b0c35687e702462c742d583f113b20454058879307720c3c0bf8bb285572ef413d8ba0815f2eac125926f010202bc43f4165801200ec0b242598bc617a416d836704b10596821816505550ace00484250d6a1b0435d85e30bd21ab44568b0c855705ac590410d8a3e043213bc6c306e222f413b923e84fb0aec5c94087801200ec5e38b5304fa2b945c78ba7173211d415e8049010d03ce00484250c9a17a4146853480b301645bd80f316d10a9e2aa88d68147002401d871920ea41845bd8b4d01462b6213ecb6d02da2f1a135cb8f064a2e62134c269117e09f45c6426588ce09920c0c26b03022df2145c00908e611d45f24283965a4a5a13bc009084a27fa0e0c1c116f909c6345907083632bf458081b115f109ae0b7816d16d509a645f8ba284cf19742f485e703460d4a118d26b001200ec02c82310e3e1cbc5f28833162109965be81631671098e02480471679070657881c1178d06e660d9277169a06e458c4261a512321c56c81bb1699096e08c88c884a70d84207424d804601a409d422d845a25da123ccab03862fda121c1a9231e3fe211ec3c112d108ee036806b0fc508ce55589a0845b257c00c897a84572d6c750422984f609fc7714227836631aa112c07d00f618da10fc21f06f20ddc6148dc50366373a10fc20506f6319c73e81b31c5908765ca82e3172e404c12b42059bae30bc0d98dc883d31b9c376899e83a7499c56c8b6d03862c620e8ced9038232820a4cc930292074c0f441cd93c6339a06ec0dd0ab6036a0dec9fd14f505fe1f881cb129605fc18b8160835f044c4644195a17e252a0bfc93f129200644a241679a920a0a0b0cacd133600644b2415b9536066c019414b8dc2473c37e4149839a378206fc2f505e2037a031c0631419051e90e925b22ae050403e80a881e303c41be8dfd06f63c320a2cda5190a06f4757413d8a0a0324888856e824f049c39440b7811e16ac05b87050b2e202430b815c825f2f0c5c540ff8626274a07ccd8b1e3e0d2c773407380e62a5207acbd3035903c61be837906ee37a2077d0451ec5039e1ff840b0a350386282856f019215c4418854481bf136c67040d98b4e2822065cf4f1c8606ec63f40c387e22eea059c0ef05fd017e314917100bd02a6286856f0ae21bcc41640738a0a13fa031cbb9037e460a02fc7011d3901561f88d7a807f15bc2c68570806f1c1c97b402f96722dac1bc8b72801b197424d40039a12286a000c70b000a3bec2c9850d0e0a088425d80011f763ffc32886590cba496c0068003005e161c2c48073006e146c5b283f1219a20bc123823f0c722f7a01bc2210e1600143828efb097600047dd86510cb219742c98fff24b600342868003005e161c974926f09360834417807707e2208c31c8b9a805f1764008c571256e15ba001c0050e0a1c2c77d8221097600047dd86510cb219742c98fff24b600340cc8f33009e05340fe81ff105e089400185870ba246a49128177110e00445b281070f6500463858fbb0cb21c1477d82210976194432e85931ffe496c00682b70332061c0e3849b196601dc21682db002217ac36e86390f2e2084911802f22ce174c01b8219169203fa01bc5d31d8604ba008c2b70e163ffc92d8187038e0044017c0e700be32740178d631956032c6af402f82ce3a92008c70b1ffe496c8b385d3030e16442a881c701e2174c7618ceb162e41043f780630b8100361e784d50a35000e002870b0002013c4178fff03fe07f42c9925b1f76197432c86650976088477d8705038e17646a28a770a36192484a8b4107fe0f3c5bc80e1061e26a416682b716ca0d94140822d048e08fc18486dd028a485423586391d950006002870b0b2614342e380010ae215bc379800324b6050403e882c80071c2c00285931df608842e385cb000214342b886b50de615bc979800d000600bc00883f91675004611085c70b96000c000870b000a3bec2c9856f25e6154428685710d6a1bcc006802f03c6165c22684bb0e0a0b8c5ca80111f921c5401b82010fee352431f832c806f08343b783d10c7e28cc81088d0805f1c2c002856f0a1a15c437984bb0aa21a0c008840907f229e41068c2d01f20c8c43c8ad280231d445b181691682078c5608be7002208042078ad308fe4302008c475038e08346a383f70c520a04054871f0a3e3572006c705038e4ba4103820d0b2e496c8c3900f07d20fe41fb807701be202415b8271168e003434a82ec801b2bbc11d82cd22ce021474d8449246d000600180050e16171c2e582211df6164c38281c7009e053c90e8ccd001a3e840fc81e30ca2199432c849f09421f1424d84d5239200cc03c80df065210b41238229045a111416683a30dba2a7c6c6823b242a08645ab87530eae1d64396871d029200dc0008cb7107636d2006c0050e16013c90e814d0006)))) (q (q (q (ReplayFast.packedGroup 6 0x124012801310aa00f4041921d0d86178c2f4800903020db43e0801e80130a2c009885501c6002401d8a2924d627645c28bf124ca27ba024d21d03820164204804880b31b0c2f185e906da1f0402c40499646145c90e81110d3228a4121870b13b215445c2926502da0122009d21d0d86004c012c85b1a21004e1308b230a2e487436185e30bd200940c0836d0a421f0400940258cbe1b0c1db826124da28a404389d91766009413e8562808b00f4041828b0bc617945d6863124da0604022885500aa007c02cd28717090156004842516da2f14572899309822c2a022cbad24da17942f18bab0c622c8c28b803d0cba197c130809f014e004e155800917d6004c57b402f8016001c21080050cba1b042f485e7117a074c14185ab0b42215408c80330106276400fcb8517d6084c589400b800e108400484250d6a1b042f185e50bce09942b8800b008a0bec2348555003e2414486892111460f54213842f1622153c587401f8bce179436086b50ae2002c0028007005e0114234855504ca007c14586c30382276402a885b08120e0c1b6886b0452496c28b804880ab179c2f286c10d6a15c417d84690012109424685550bd2044c019808304ca007c145803b0bc6015402c87090f462e1439780cc80b31b0c5e6836d115d015617d81070bd2179c089803301060a2c0bd91851fde2e1443d851704ea08c2022c42105161ad436086c30d5a1f9c2d589d90a2e2fc45b0810f169500be132801f0516002401d865f0bc619342f285e90bce2eb4318926d1fc6098c155870f0e5a00bc08982fb0066020c0668b84805f17942f186310cbe19342f48fe30556098c00f82610145002e0038421000a197436088bd03a616ac2d0826700162764022885b081200ba022c1d304ca00245e68b8517d62bdc5d98b4b057e12a40ea80ac801710843618bab130210241b74007800a002c9168007164600f490e85a9011a01142048802808b00f4046921d0d86178c2f4804506da015412a80770179015690e86c306da060402c8b230a2e04440b8828b001200ec21285e50bd2179c057824b13b21234137846917e249ac15585510e3d011608886b50d82197c32685e50bce49b417280bd00f211942b69306800f002c91680050516002401d86b50d82197c36186bb0bc619342f285e90d5a007c1328571008a015431882d508120db47f1826305561c3c00387430b52050409f807d02122e942aa8b85259a2d2a02ac005001648b4022865f0c9a0b9493689d916964a2c5de40458d821ad42b886c30d5a1f9c32f83b70bca179c39f808b040e11a42aa894311ae260c4b1823d031a2d4a005c0050d6a1b0436185e30bd21ab445e800b063206e43f385ab094a011416a837308124a7447a404586320a2c00484250d861ab402c805506de2764410804480ab016418c828b001228a44ec805b008b2fc45c28b33021a2d82005c283000a0a2c32f86c30bc619342f285e9003e0114005863105aa13b41b982b708124a747f1826b00ca23d2005c6c10d6a00140228571011e007c14188bd0516002401d84250d861aec2f185e50bd21ab44ec800b06de208402a825706d601fc1318ba50e3a29f459988130eae08640df8ae880ab002421286c306de1ab4410801f00761ad432f86bb0bca20d403c8ba5179a2e145999253037e204a005c005008a2764047801f05060a2c004803b0d86178c2f285e900aa0dcc07983f70f3e4844131805b0e3a1d5c00581a9038e08645a2400b8506007c131828b001200ec02d871d0eae1694974800b20ea086459981bf18b5015632f923100a901965c281bf166501562168834808b001435a86c10d8617942f381b9024604540458571040e11a4153402f8d860dcc94e88ed11e2071447940058bc61794002802f00aa2c8c4c8921d0a2e168c1b3806505f6038c0428631241e1544022886b210d03365f58833162501160c0828b001200ec5f88b13008a1c7a042c2fb01c60d9c4c881810516002401d826913b20f1c5c281a9038e08643ab871d008a2c4a032c40300c90126004803b0e3e01245d040658cbe00f432e809f243a0d9c0c08b230a2e0a2c004803b084a1aec326805904d20fc44ec8b850de2071c06980cd04321d5c38e84fd0096054c451826d10f9015601780050516002401d86550cbe17942f4801f04ca0ffc1f889d90806015417d830f168e09cc5c28bed010901560818416805f001421086b50cba1b042f285e70d5a22f42d588970b4200bc80e91e508ca01f47e8402f88060ffc1f889d9005e025432a865f0bca17a483990b900ee1b6a017c6c10d6a15c400f8283117a0a2c004803b084a195432f85e50bd2179c1878469168e09cc9298a7d20ea0524042400b8bc62d12002c005245a100c35a86c10bca179c0058b23007a48742d4808d07e20f3410580bd0d0e01e4232856c801709641ff826900b2001c2d483f113b208248c0865f0d860ee410486550c6a0c3c424894a800f1b0435a857104ca1b0c35687e70516002401d85e50bce4ba42d582070c6a145c23492530aaa1c7c4ba83d51621001620188bd0d6a1b0436186ad07fe001c18c87e70b5612944ec800b04220dc40179181000a490c426402f842209a4361837100b20a0c145800900761c743ab9181038e001410c827680170fc418c85e30bd2082c00582b3121e) (ReplayFast.packedGroup 6 0x1c2c01680a3000a08d438283c700c60cdc42b80550b2a46842cb86c70f9e1bd42fb8615111100b65918141027e496c03a802d004e18cc851863513422aac031c60507e222ea01ec03d1aee07546e440599aee07540ed8204802f16ac00b84b700b2018c046c12d03bd018e25b8001116a18c42868063069e023431b819d033211fc7fa8ae10f7d018e45a86310e46202428683bb07e20ffc2018a7900c6061c05381fd015608e43bf80cf159a1b844eb83a11049033e4fe80d913d20a6c4d140ab851208ba053c5710ade1ae44ca887880c73e841048651093e12840a7906880b316ac25b8057071d00de2dc8eb91209006e00d8818802f018c05580170b56018c01b850d019e03342cb814507a20fdc05383ad07ca043455888890bee016447b890b126e0d3448b40cf8c0a02aa01bc01700c60fc41ff8403006e02ae0ef88d50b7e23e201bc0050b5614341e483c71176165c1d4810d019a02ac23f80cf0c2e13dc2f98036819f202431b90ff051e23a446e88d300b203e449b831711cd03362b6856f0de608947e84063800a16ac00b850d0e0a018c05380cd069e051404680cf00fa0e5495c87cf0c6e0b641b781190bee3fd430b8fc2819f3f442b8856f0c36202443c408d800a08d4286889d03c6168427b808c819b029c1e383cd07fe100c0668187019e481c06d8ff5085202ac04a823901ca055e3488acc81cb1dfc55583e113fa27a42728bf281b708d44ca8371021a13dc2fb8637216201f486840cd800a08d42868705113a16844ca83710fce13dc32886650cb21874404830b09aa036c17c808518f60652053c3f707f20fc4436836f1a3e0d3c1f6833b1fea0694055847f0136025431b86170619018e2d580b70b56005c03180e5019a051438a893b0ec205a405387f703b64b920a2c50d0c0a3ed40d0920b0b2e055a066c0630efe16ac00b83f901ca018c286860503420eb41f28597019a2f9c086815d0f3226dc3a88b63028a147c60c84a914f5057633b87f8821b1b7427b863081cb018c1f883ff0efe16ac1e488bb201e2b444218a37138e29ec052838b182d018e00b80e5021a0574031816919660f843fb415383b607bc0a9416983c603ce974808480c716ac1fb83ed13fa1c14031859701e605a2031c1f900c613940b2415d8b5614343028fb50342165c0ae86050a1a0fdc1f280cd02d3017c2df816594360e2c549410d8aa216ac2c8810d12d2256c4bf8973077e04ac6d284e502d23574274875a821b16ac28686051f6a06842cb810d02bb482c0abc033084611fc4528115a1823e7c207410d83d20432072c5ab022a03945554123810a46041f08a30822b0ffc1f883c91176403c03280e58da20f843709019108a16fc3f9892f143501964ad899d00ca0e2c11540bb92e213944bb40558c0a16542cb80e4802f005c49a893d0dda236c02a83e120310156422801b8fe624e4337891a802f16ac00b801b017601542ca8597203a033c3fb80e5024608ca072c0051f6a0684188920b00661bd430d8422819f461c8078723074501560f188bb00aa08ca05dc017078e028e08a8232810f4ba405d80bd047200a4067401b8b561c141fb83f907e20b3443682d906de347c1a7920707da4074214859705de03cc0c2809516822b045f3805f020e0a0423e801b0f5a11ac91b823318b604444dd4017810e005c05180e5024d054e1238ce6824f407465987f7024707b40ed8dd51a62070c61340e5810e005c05185ab016e039408ac77f022316f432040f3a30e403c40483a30d26299a072c3e501ca16f42df80af142608dc54240cda30e033480740a7a5d2096c62d40a38b56165c2ca89991342028c086901d1966029c204818515561fdc7da81a1241600cc211847f111603ca053c40f17ce0a540538aaa821f0f5c4b340a79332482c10e8b71014e0194438410d87a2406442387fb12e619ac0328190819b3ed41d1882320260d4c5588422802f16ac04383ff08060fc41668017016f2b3404fcd071049005e086810f0efe00141e782b7203a16ac2cb8705019a4ba48c380b705b60b440ae85d31586202400b9167103a038c04f8af2821f04341e4900f01ca03361f080cd17e504364d08989020716e44bc40f387be2542038c8450fa2256c4c4899d00e225fa072ca970b762ad2071c3e3015d033604f9298815f16fc2de89e4815b16fc54240a7928616e44a040a38dc21bac4c340878b56021c0f181f90c0a01540328160813f16f453684e5150d0236404849a810f0ffc20183f1010d022e0ed8d76810f16ac45d83cf056e0b3404380551682049c5c08ad505f22b04518847705020f740f381db246e387461a84d309522232043caab1275021604281e703b607bc66a4085810a2dd470d4085839e076466e4083a2fa2efa02dcad1238a2a9a02cc05b00b247ca03fc5bf0b7a2432032c97909ca25ca02dc6810d1a244202cc90900b224d202ad2e900a9016633588470ff62f6434b40558c6a01260ab925702b101169928858807b073c695403b879234a2005c50d001500be19b8512804b327c105401f88e20772009cc6d10c5002e20f80e4800b15742e58005009a014c36086b5101e08ec02785c70aaa114c44a400987f60ec2002c5cb0b8e0012003c1f70de100162e7828b0d860014003800b005e2c8c90e85a3008a004c42a80e300aa)) (q (ReplayFast.packedGroup 6 0x295c86280750dde461c032405d8076003c02e82330b461c2c390852f0a7e02f40c1801901e502f60de8001084a298c567818d0cd603344e380bd1f721d0406c83e909f2004c10a81b523a102f656784250f7a02f2066c18d137612bc14e85270f790176007853f0b4600ec02e80cd00021c2c19b917d21d60f2c1b98197033607fc122813d006501762d1803b00ba0004066c9a1017302dc4c7405d801e14fc2d1803b017201741e3807307ce065c54783310726010421e8254817302e4405805d201e0cdc1e380a915a502e600b89a0815326547d140a7805600c424f8632814b07b4525408382a61fda02ec3c70106078a01dc05d001e02e497985ab01a614342b78b230efe16ac0e380a50b42048c8a08485007502960e380a5014d017600780b925e616ac0e380630b2a068402e80d30ade0334862815100e601d48c380a915a228dc421838b1b3d034e212833501a501762d581a3038e2c8c02c91a1078e445c03a885701aa0172069cacf14f62b445538ab510de1f4c3e180bd8e4e2a5a05cc5a3094e16dc16240a7838e481c221807900fa12148c39073014e3f440a440a5a40e468403e844280e70f1c436405d8a522fb2020d20b02b5003e020800f0b46017406d892880bb010456680a5001e168c000870b157229d456784950032296c1f3880b222e438c8758ac714060a644e083df0ce618ba020c005014a003c2d18041127224f43b98505025a1c1c1f3805d11ea01cc367838b0f3e239433889310dae425c363921d0de615bc499844d01790176875880b222e2394499850911d10106052800f0b4600043858235026a141484b813701e602e40de87210e16000402e83e9008203d4379856d08be222c15688a50562034c40e40418bba19fc37180f9008200643358a97138e3ae41e690d70642206463688052165017606c80f900320a8454b89c700ba1c8c56240f982aa298a07ac783159502e600280f30a0a000411a83e706220cdc875880b08ae445c87183c701c61b7c05c8581030e0a64329866508461174537907b0ad619141cf9099081e0e1407c8c3d01ea12b40e840f994f629cc52b89e081eb149424a88370d361a7437d40f38d962aea072c7fb1989038e1f38c4d078e066c07a40db8c4624da067c92d127a16dc46d40bd8e061b8c29840a5801e168c0528771157901c6038898e814b02944d080b78b6625e2052c5b70d9101ce35886b900e6425a051c5b312ed027e0c588ee810f00143838311216d01c62db863a802f263c2d78988801f005c49a800f002e24f2007c0170b56003c25d812c80b7006447d400f801e2c8c00b86810b564d0c28685710ade1b7c379844d11b60f8480b8847100e1d3c4994017802e2b3404f85aa80b32c8c0a0813f24b601d401380d70c69005e2d580a300be028c00b800f164616ac02c8147010e268202cc0a3002e003c59189a100b2016c08991a124b6029403a8070814b46d40ec81d5199d028e0078b230b56028c25b80010e1622d42b7844d13fa19ac052801914b21d3c40288191d722922052cac914be0f5c81040a3802e003c59185ab213e14340a385710de6028c043c0590226021c8d040a3933a265c00c8a570ddd016631a918100b20fc459a8e251d6a06ec623408780ea2fb4038c095234900de00c8960805b261c2dc8976801f00b4007801700e200dc0ef4071801e00b400b8037025900b600785ab005a207c47f402d801e24f42d5800f127200b425b812c805b288446d88f507160f843be400f8b5602dc2d5800f005a017e25b877e80930fdc1f88129115500b60078017005a00dc3bf402d80922684067805f1342324c421802c80bf32cc80783c901b501262d580a7009214344d080a30077018c01d83ec80934ba40248bed134100b60ed8d6a803707640e6400f8b56005c007801b096e000445a802d07d2004c24b8c9313fa0f5c4d68a49014a1394650401386420f343d28aaf002500b62d588b5005a125c0538271192500b62d5802d0b2e061c382869500be09c44fe87e913d1017e1e683f7179e029a016c50d005a0f344f6401b8b56003c286801b00be038c01d80bd042e0c840728071010d039605180a6807700ec1f889ec81c70fb40678cbf1926036e974825b17d9033e079812e80bf006c2d5806300be02f680780a9810e029e1f88ad280bf00dc1e485bf0146021c1fb816500bd028e974918700ea3f445f6401b80362aaa049c2350a1a2274097802d0b4200ec27b92e90f4a0a94190865907ee08bc1864071a5d2461c11c807702e900ee097802d0b424ba419086592265006e00d85ab222e018c0c3803b12b626744bf8973128e0e2c09583c3014a1e1c36a401b955600dc4ad899d046e2542007c5ab0e16006c007811100c60f9401d8071010f0f84649400f822216ac0318037001e0fc41e4900f01c6324a007c6ed024e0f441fb85bd2032288c3d38845065e003c3c5838080e302f48ad8077010d00ee1f29117079232cc01d401b955616ac031801b006f0f1c19b833106de0a341fb851d21c6482c3298534803701c401b900f003500de376901907a20f246598ad2805b024c097401b928e26744c4895b12fe15ec4b940178b56005c051802d126a24f461d801b006e2452051cb230a1a15c42b786f308fe18dc054807b234101566bc81cf03aa371a016c0170b56) (ReplayFast.packedGroup 6 0x5f462282750356397426784a912e2255c1c881ba802b312c6e58e2302be397c2ab930d0c8d001e00380c307f6001e003840503be001c062921d06be0d641b382351646145c0788af5019607dc8bb803900c600540b9816f241e15440328ed10806012c2388c590e3d018e90e8b2300c6483a0b9c1b3018a077c57a86f1038e001c90e836703ee00e41af917701e2032c1ac8235002a100c0b58c5904321d5c0b98c9b165201947eb40cb819606ee1ff9176818b001c1ff8007080a07d48bb83790189032e13f828103ee0b4c4e2400783be2eec0dd8007019506ee2058bba81e303c420581df01e2001c0f480cb819607c40ee81bb06f23d8a0f4c40501e303c40ef8bbb03f20d7c8bb8377018903c60ef921d01e22eec1ff821f22ed03c60ef921d000203dc0bc81e902721014206840b004e035463691350d0603c20fcc2271d0d07de73981b318c907d661881b31bbd07c661881bb1c0507a607b817908ae04e4013833f228603520efc52d03be10140638c070376308a0efcd51188a049405081c3018e101429641dd986232441bc8c7e83a7007487040638ace018a0e8cb23243a150c1ac8065241d013e149804e839f34e40f58cb4839b37f40f58d128397072c0ea81d9185e460466541cb9bae31440f5918119d107160508d0e838307040f281e11995070666e81eb1b9106e62df85bb124d05d608f8ffe814f029c0ba4041935e0102017d035005d06d62e6800e83630f9c00090eb10c231320a8c5830a0a3bec20a85a301c205440b88fd0833b241c0cdc1ef16ed02c600c895480cf02c40334049927a0e3c02484bb2679065e321892a825f0f9488b83210e2e4604097411f8b96173c2e380f8803b007408f4013803a004a0cac01d090d03e600e80f8801f00740074041803a0102071c01d01c5064e00e8882831f00742854185803a2f52017c01d005d060e00e89b08303007445d417f803a20ba0bdc01d0da505d600e83ae82db00741514169803a22d20b2c01d0c09057600e906882ab00743894103803a1322040c01d085101b600e835280d7007444c4069803a113a033c01d1125014e00e8890809f00747cd404d803a222a019c01d1109008e00e80328043020400ec02102aa0074034806700d601b438580228043014c027856f02aa040c42f802100a601342e3804282070884026804f040e433400e8103049a014c000806900ce01ac03683e7139214342bb86b907ee0fc41b7415b87e2078a010c06700da00840b2815a804300840aa806900d6019c036835d10d1056e0aa806900d6019c036802100470d8c43440218042175c866402182ba00740338023004201b40ad83e7035a015c0b2cefb09e505761fd804d009e081c0adc86702ab014c027815b0ade071c0aa415b8b8e013c02685d518a905561b1889b0b7622c20a9c1d519d1007600e884b10ba16fc428401d803a0884866401d82a6061c00e885c82a710fc1f3820e803b0f9c1f4884f003a23a2081c5830205054664691010a8e15b436b8214823f047c60681a4829328ac1044013846a10a400941478cea41ea0a2ca3511e600043ba40ed895203b20a1c1e703c237f2038ccbf00e1050637881ca813f18d4378809e821b04342b3910a827b0cec1b741378d52240209ac359002504c600088e8825f0b8c5ca8b971a9104b608c81f121e904a61a89308824f0c5c35041238d260dd2088ca250d4d043e34183bc821b017c8004103809e426a07cc00f0bb103d6420850681b70ce406d409f813e32ac0f28d40813f07640e78ca88117063c481809f14a501c61bf83d307ba25aa01ec08b0079005e15c8071002e0ae2079c10f07b60f844b340db848a0db2069ca650b7e25c2056c5bd0159033680583070199029605287f6801f172c0074005800a0d6a066c005060102f60028434816f001409840a9800a229a053c0051e5d024e0028310811b00141ab4065800a4852031c0052275017e00291ae80bb00143334013800a1b1a007c00f0b4a004c02e892c80b7247402d891880bb004c0c9893c8027003c2d285a90026018c02f898f00ba1c8202fc05f001e1694162806380c6017c00785a900ca05542d98a93038a2a02032c05f0026003c2d285a900ba02da031c5b700bd017600083e7189a08d41e386d31ff243ac0cb89dd0336017202fc00f0b52004c3bf85a50b52018c0e3805f0001018e4d085a5094d017e1e3805f07ce1b4a02fc235066e0f1c4d08a8f189a0f9c0cb819b0f3e438c02ec0410a1e2184329849914de1322009c00f0e16169400980710e16005e2db801680271c2c15c400f80260174046800f00ba4bcc2d5801300be018c8f2856f0dbe1bcc25b8b23028624e448d88db12661b341f09031108a1e2c3f9913f11ea24e403983852589018e02f805d0b56004c007842500c622841f588e9206621143e88925127221bc48d406380be004c9a1405f802624f202ec0130b4624f4024c193125900ee03a80d68027003c02e85ab00761c2c00092f30ade053c03181bd00be2c8c7fa88b5084a0124054806501ea004c52b80d8802700040098093092e07f456983ff08060dc47e4823880cb2b3452f8a930fae20fc3934063833e15d420e80a70ca21f9201dc03b13422aac02e800f25e600ec2d589a1020626242b78b230df2176c27b89970732018c4cc81a11fa2))) (q (q (ReplayFast.packedGroup 6 0x9c06b87bb01f608d408680f8814f122408a40a38b56160c007407f837201fc48b401d97d2025400e81130046007c06090812172176415686f5016d02061f88bd680cb146c1f89094806703a401940378022064c02b402d933e00b4051898c805b267c005802c801310340044013897e232a008c00b103e00440a8800b02c21e245668d07100100462868011002601242b38001030600da009c011097608840058efb0a1a1c1400780cb01f223fc7ff8f3302fe194432c809d14ee000404481ff002605a42b580648023088428680810196004407c4081801612ec2c18156808707b4544400b8016194401bc11f1f75002e0ba8efb001648f406f850d023e17542eb933f019215bc07092f314de1cec01b8ca71f2a12a47c54037816a29a2005c17501be3bec2a8811f1f763ccc00f81091792174424180490016047c2c8803714f613941ce819f008625ea01bcbfb1c1e3b5c6df92e9021632ec2e1400b823e037c799810900923eec77d801f090617440ba8bc90af2027406980a7017602040218037001608b2021cc552302214c0ea8a88801713945fd8dbf25d216fc0958043001602c2040c6e10332000411a808102ba13dc31880d123aa00645ed8a4481a318c45ed87108177067c08f80e5017613944bc40bb97f63b5c6df900f037e0f247b640a781a6047c06f8f33021201242e88175003e2f242c485871f76196477d80d1033e029c53f85bf12f9029e0cf80a7017603961f08c552302025a053cbfb1b7e403c09580a702890346376811f01a2406442380e5066503461e886d901e60834000817f01a2090401040d382ea3bec08b80d3137e28e2069c19f01a5045e77d80df023e007c799810902ea2f242bc8117071606f41c280731421045e3408a690d9a00640a583e112e6067c51d41098a1a4cfc2b782c101f1037e06f811f021103fe0b283ef0301037e024811f1ffe07fc7dd865903fa04b4328817f22c23ccc0a78efb0a1a00040c186f302ee15ac07c8a7700cb045c5918b771b12137c84a824100ca039c11790bf16f2037c07f4117846a436c92288c5049220242f041099df63ffc096853305923f4207ac0f5082903c6245848901f103b680e86f102323f44347809681d708d409a4059a4be0162074c2f31c520bdc66c40dd872a0e4c01040cb801e3eea062c29112b9024e2c18bc8811b0004024406d838207b40f781e7198101760f781ed19a1014e0f58d1a80670bcc71b40098552014c00b80fd05524b7c019823f002e48f404780fd0552088402e9023003a002202ec00d00da4012019c01701fa0aa496f923d011e0fec90590eb21e21d7435886c5067e00cc80980230876126490f86171355014e1fd83b4802f0b8c02e80dd018a21b415480530d720ec41f388a90d6e2e5c00b811f0b31005e00b811f0de218c450040178de6005a043c11f18a9017615480530d720ec417182e907ce017408f86b9076e163c3ce91ff17d204dc1b480f880bb0aa402986b907620fec0654053811a01741548b9711520b8c3ce80531fb601ec10e85ed151d014e3ce9199076e014c12b86b100f6021a046c05d172e2e5445482e30e0e43ac8be8245012601b488b83e70de209443188235011a069c04a811f07f62e7c5f688da81bb445c1b2406d9f6a01b42ca8f3280bb032c1fd822122aa43c4025811f17d21b142ea805d0ae2005a065c0c5081e047c1e880970091031615488a905c612441fb83b08187069c04a8c548167013420740a9822606bc3fc409984e2230a04bc9070a3501c60e38070811307f431e407d8b8a06d2032c5d70c91018e01380a8809704b4025405da1e23ecc900801c80a30224629404b87660cfc87a4047839a073c0e18bff03d630ba01dc6f1027a43d201ac1431c8a07b46e3401583da07bc6644007800e4604003873f002a0f340004015806a001c00a80010f0a1cfc9748679257e2f5c39580398642094c1e24035a302001a014c3f117050056003918103f6080c27a400780522eec00a8001000e388c0ef835f1c860d9c713827f06b231140748235006a00e41f88e52807305ac5af83791b962c8c907806500c6145c2a88e5b1cbe012c2cf40298442005200fc58301c1005600a83fb000e077c00a80291c6200e471d8279188a03ac3788dcb006a00ec0158027012e465428b914f0616398c3d88e5b0baa007c72f403ba612005201cc40d002900a662284010de2372c07b81790bae39740b18e6300a234ec23f8e571cb612a42098559068a145c0944015800e077c3788dcb177600541af8e4300520de47298303136500a600381df177600541af8e430de2372c1bd8e30802b001c6228e2301d22eec0ef8035002a00ac0138099012e42f409c813f1c8601f40be85171cbe00e401486f11b96057c02380dd0076397450c801f0aa2118c72d403b808e2d7c00f8e5b262a11942a885230c2e1c7c02e84750e9a395a014c1df000e2eec00a8027217a390c01c8099005231147118b5f0de2372c0af82fd138a03741778303060a07240b38e27057a02ca01cc27b04fe0a047188e2705a638ea00ac1df002a00ec09c401583be045c0848007188a388c07486f11896166c00a800703be455c29c86f11b96388c0af80470072395c62280350b06174472e84cf08e612a4076896f0b5a25b201ccbbb03be001c8ab85391cae) (ReplayFast.packedGroup 6 0xabc87380af17fe0c5c0db88e70b6e2382013c029002a088c20287f0803702e4014801b004e01b4016c11f000d009e01680ce80370054014801b00061014025401b802a006c3788053046a0114014840d0baa02e48a890f5004e046c02f80630de600ec1fe803d06e24c147e48239006601c47288e371c5a38fc7278cdd187e05bc13c84df08e21d2a022c029002a0114001805b0077102c01d405b880a0052022c0d5055e00ba016c015080a00a40c080030022005411180b9008a01b42e78c788037006c014c3fb0029006e00d87070e0a02e4014808b031606243b64029802a02e45aa81ed03de2cdc0798afe80371c140674015802a1c1c1c780b9002a047c0148b4e802b006c007801500ce02e200dc0150172171c0334015817200543788084802b460403d801b000602e401680d1002900b60018011046a003c880852d127a016c2db81968037460400d807d0a5a01ec03e8fff019d006e03d808901f201742b2801b016e00b2044d181002b00540ad804880f702e403d8085823e312a03dc07b221603e203dc07b000602dc042808907ca2042044c07d189602e2042d147002901ee08f807b0bb24604296838f066e021400a80cd0ca61e3a042c11f230214b41c79117102101ee08f823501720434625405d8d620432029c3c701d100b61f883b68037176c05b83b8802f006c05d8ccb03b2375a004c03d001200b41f383f9002e014c8c080b9023e315480e801117dd014e01683e7007a0fe400b91810172002404f8165024a047c5eb80ce805b0024029812b017202bc08f83dd1f661e7c029833f007a482c3628155017204ac0168503219202ec70580ed019d014e016808c805f04b42c590f4805b0cdc28e83cb00a645f40d080db005e1adc016405397f20aa41e58ff907f20cdc8be851d10da2954097403d879a00f201fc3e9016500f61e48002806b034c0944015807a082405c4003806a0fec01a84050005003602e8052800700340248003001a00fc05c85bf0e29003601a800d007e02e4099807b002a073203dc00d025a00d601f8049001a00d403d80b9010a1c542df8002810b02e408b86110112460408980a480f700fc00680b900f6096c8c0808680f701ec01a803f001a01be037804880f70fe401a8049021200d401f800d042e02e490e8fdb18b601ec08792eb015101be3088113021500d601f8049001a00d403780b901030fc408f909500aa07b40448a8880df003401f8113034a027492d85ed035101560cd9094806b00fc006918104b602841f880b90396006e05d81db03de330a006c03f017200d404080d9006a00fc05c800d00aa4874040804900de460400d4081809200d4042803f006a487400680b9022a015201ac405001a00fc05c803503ca07bc1fd8e44806b00340408cdb007e460402480b907f600d408f921d018d02060068049007e02e40f383fb006a344c90e92bf1b05016668581e719b10036024803f0172003402c81210b6a000a006c223081a043c1dd8131026a00340404135972e0202098c715009200fc05c85b70243289c1df8a508103047c2ce4059882a00fc05c8059009202048c08085823e14b2040c03f017201640248085023e020206cd18107e20212037c049007e02e402a8d75243a46040f1403f80020e3a01bc20902921bfc090803e803302e41f383e90032273c09483f907e2047c798401987ce0fa41e880d3006e26b400c89c2806f19b401b86e100dd034e06980d9062e00644d64129938e0c5c5044021820a008205cc9a101722684008909e814f04c41f388e921d60cdc11a869f078e438c22b920b008226bc329865b0cca026c1438135116e088405381b10252024604885ab2162146c5e492c6814f0f9c474813504420f1c905845721c6026c0208235066e196c4d78287116e43ac2c180a301f210e42d880a6826b1c2c47440af815e04d43c0801113f104d60578953002227ec2da89ea815f04d40578950826b254c4fa85bb13d502d619e80b4825f0f1c00b412b8e0e04aa05dc1ed017500be1e5802e81c71a7c07140098792002201cc3cd0071027e0e3809e814f029c5cf411182221cd2094c103087604a2095c3c9025d01660e38058825319d40a3880909120e22093c127157217c456741278022049c4cc870b1269049e3e68ace822f045c75481ef19cd046604c8864822f076c37b411587e200f2085d1810213047c28d40f7a17202c2079d309004e43d206ac22101ee43d401380d481cb07f407240e990da0fd488d405380a6382a072c095205d03860ed8dde81bf004438540679972388c0f28cf0804719e47f58067004502b60808a7709de0372016c11f02a9002e06f802d15a216dc2de8abb001602b206fca050002034c5fc868500ae00445688a5f15760a7c0c6882881a7270c01bc939006e00b43688ad0806f00dc18b8a04806f037c0698a07023e00dc4fb85b313cd037e00083c70db20fc408f8a6a81af3c9c0e284ed1901034e5689033108e19b409340d1846a0432056c9230e16261c0568ab28197030462a402d805a2b32064ca3f2226025a027c04f1a7608e2051c5a30b521c2c11080a2817707ac0a940b7855e43b2039c1a90486044c039402f866e00ba05ac33f004502c604281c7230200f437881e30162412401381590022033a058c085038e00f45a7840f218a)) (q (ReplayFast.packedGroup 6 0x1c1c33186b30d7e2ea437f856d0016491400c8017156e04148de830f006a2f7200cc6630e0e047c201803d061e00d45d8400b8d7e198c38380f909c2047c11a90d5084a1414278816d0882005c201803d061e19145d8800b0a0226f418b89d4802f0314271400f800a00240498015025a03e408f921d046a2c8c86a86f10022044c0078439097a038c05e400f8012024c00a812d01f2047c90e82351646435424085050de207fc0088113002e006410a92450ada00c437f802900ae2fe400780a68033002400a86f1243a2c8c09681ff012603e408f823521aa29dc00281fd0022044c21e80e3035a02f404d874d0cee2e7c08f8403061e006200bc5050de60d5435380eb081d00160048093002a04b407c811f243a08d459190d509021bc40ff81fd02e2004432586570cb6001453b90e30dfe491400b801f0c0e00743d88ff523dd007e1b3824f0042103a00ec11f0c0e01a4404804f05ce006601a80991e6d005e11a836107260d548254005801200545918441012604b407c84f10cfa196c32b864b09c2047c90e823521aa120421285050de207fc0fe8171030e438c06e80051fea15b48f786df0d2a013401f803904720eec334825d002e2b440c88819102a20147ce86e920320f5c52c40178cd214044de86971032205c40287910c261b9452c40058012005437881ff243a196c871811f012608d459190d5025a03e425f84f10a0a05b432b856b03a2048c00284e324060c5408c809901ad005600b800d0012024c07c811f0029005e0068009012603e42b7847b0022044c08f8001002e007c09d801923d6015c01b4019838e0f9c37f8022802f00040e3800d023e03e42b7915d14ee0d0c10683f107ee0064854836d0d462e7a00ac0cb01710026004800d87f6088405c8017003900260128003002a00ac013811f0012003403080648057006c012c11f004a2f5c015852c804b00cc08f870b004a07f410080010006009c37f802f151242540738379135100be04a873f007a061405680dd0b0e03e2012c0030002009c01780330082023c03086ff0bbe009401e803a808300bc08f802b17ad00be08f851b0052000c08f852d0bbe1bfc28d8001080600f41f883ff16f2009404d8035047220740558bde804f047c03b802f0bae03ec08281010a5a146c0018b79004e010437f85df007a0fc4012809b0a9a00d2020c11f005e175c07d81010006009c014851a804f02e40138014805f088c017811f0a5a146c001840300ca0ffc08389a901ca02fa017c11f01fa00bc5eb802b003500be03c807700ea2b6c07e808f005e000400180330dfe177c01283f100770fdc0c24033823e00a41f3800d01dd00be03c807700ea2b6c07e80b91fa2021a011c01907f200f4011402b807a071c00c91d6804f067428d401d8036000c0d44017823e009c0e3801d0056005c378853301f2002400680c9009100ae01381c72172009c00e811f038e445c8c0800d005e4254024401d823e009c0e38be9003a02540f980b5080a438200ec0490446009c0968003038e0034202840b0012014402380730b1d00360068033003a00a61e3808c803b003405382210052000c1e8920b008226bc015804900021c2c11a845721c643ac00e8653001e00ec43088570122093c02281028077000411a870b0b06028c827856e801f00ac0248001182208d4110883d02ee053407c800f2226146c09d818f022100a61e8803b00520124000817b0e1500a605c83d1007600a4006840b0162010c8638016808702e41e880f680770ffc014c029078e00340248001003602e400183d1080a047c01d801717de487402a403b8092000400d928d007500a60068029044200ce01980b880530f44004811f241600342078a43144a012c02c86b9066e014c1da808d008600a202cc009001a2894521811f07a2482c1d983b100a61bcc97780290e160122014c0290171014e32d92090c4e01a40eb85d9023a0e7c00b80b880970f44006840f24160a12021d0c71a323f4201dc04901720394021802f80b23f6a006c11f001a00f4001802f00ae006c0258049017200ec04a80e5034e044c021403b801a00f4001802f00ae006c025804901720f4402986f100a900be202800d80ae02e415783d121c240e419f8003023e069c0478095007600bc006405980ea41ca02bd117011900be110802e80a7445c00080b907a2005a025d1170092000405c83d10e7e2fbc00b403b838e012400b86f1010500ce1f083dd141100761f381948007000c25d80030036068c0d0801d023e00cc79980b4803b0fec00e400380220074001838f00ae006c10b85d500761cec00e811f081610141b786c50676055201dc003046a168c07a4033803a047c202806b07610076008803b0066006c00e806f2172025408f801b1e66074a00ec0330076006c8c080b9003a0e3c30881130101007601980530066047c00d83a70076030407c91810172012c382801d012e07b4070401d803600745e4405380fe02e201dc03b0172047c0258c548077012c01d8206809700cc80e801a808b03c431b403b81be067c1c7403381be12ec1c740298986005a00ac1a90029009e0e3801b824e00541fd8027002a006c05c81e703c200a42e78e0a8053000c202803a804f00542068223003602e40f381e501fe00a47d9802700b201b4378802f196a) (q (ReplayFast.packedGroup 2 0x1c0068001000600241f88005028202e2002c00107e20034001820a8003003408f80031776002400d80010e1608d400282071646160c86a801301f1001601680038012047c08980050e16407405c800d0006030a002c0050012024c00a812d01f22c8c282811f243a08d486a86f103fe07f40b88011001e) (ReplayFast.packedGroup 0 0x124093811f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30456 : (runProg 6 (evenMask 217) (s30456,get4 s30456 0) p30456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h52 h62 h64 h78 h91 h96 h103 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s30456 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z745,(R Z5302 u127 127),Z745,Z745⟩,⟨(R u96 Z1646 96),Z6724,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2605,Z7252,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z174 68),(R Z4312 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5715 u62 62) u103 103) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),Z6839,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),Z7416,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4824 u62 62) u78 78) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1169,Z6042,Z1169,Z1169⟩,⟨(R u57 Z2100 57),Z6963,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7574 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z5020 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1364 27),(R Z6334 u46 46),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2268 u48 48),Z7098,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3564,Z7798,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z794 96) 112),(R (R Z5380 u62 62) u126 126),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u65 Z1700 65),Z6743,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7302,Z2658,Z2658⟩⟩,⟨⟨Z228,(R (R Z4583 u62 62) u126 126),Z228,Z228⟩,⟨(R u53 Z1041 53),(R (R (R Z5784 u62 62) u120 120) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),(R Z6872 u52 52),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2922 57),Z7438,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4870 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1210 96),Z6126,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2152,(R Z7014 u52 52),Z2152,Z2152⟩,⟨Z3357,Z7637,Z3357,Z3357⟩⟩,⟨⟨Z644,(R (R (R Z5056 u62 62) u126 126) u127 127),Z644,Z644⟩,⟨Z1471,(R Z6442 u52 52),Z1471,Z1471⟩,⟨(R Z2347 u111 111),Z7128,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z892,(R Z5533 u103 103),Z892,Z892⟩,⟨Z1755,Z6773,Z1755,Z1755⟩,⟨(R u53 Z2729 53),Z7347,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z290,(R Z4706 u127 127),Z290,Z290⟩,⟨Z1095,(R (R (R Z5858 u62 62) u120 120) u126 126),Z1095,Z1095⟩,⟨Z1965,Z6901,Z1965,Z1965⟩,⟨(R u121 Z2942 121),(R Z7459 u52 52),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4910 u103 103),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1282 u91 91),Z6194,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2181,Z7053,Z2181,Z2181⟩,⟨Z3420,Z7673,Z3420,Z3420⟩⟩,⟨⟨Z666,(R (R (R Z5188 u62 62) u120 120) u126 126),Z666,Z666⟩,⟨Z1508,Z6538,Z1508,Z1508⟩,⟨(R (R u47 Z2423 47) u48 48),(R (R Z7168 u46 46) u52 52),(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4088,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z940,(R (R Z5585 u124 124) u127 127),Z940,Z940⟩,⟨Z1805,Z6798,Z1805,Z1805⟩,⟨(R u117 Z2749 117),(R Z7390 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4760 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1122,Z5986,Z1122,Z1122⟩,⟨Z2030,Z6933,Z2030,Z2030⟩,⟨(R u57 Z3000 57),Z7491,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4969,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1328,(R Z6286 u52 52),Z1328,Z1328⟩,⟨Z2219,Z7074,Z2219,Z2219⟩,⟨Z3491,Z7735,Z3491,Z3491⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z5256 u62 62) u126 126),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u27 Z1572 27),(R Z6646 u52 52),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7200 u52 52),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3792,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z754 u111 111),(R (R (R Z5312 u62 62) u126 126) u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6729 u52 52),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2609,Z7260,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4414 u62 62) u126 126),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u68 Z1006 68),(R (R Z5724 u103 103) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),(R Z6844 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2818 53),(R Z7421 u52 52),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R (R (R Z4847 u62 62) u78 78) u126 126),Z387,Z387⟩,⟨Z1176,Z6058,Z1176,Z1176⟩,⟨(R u121 Z2117 121),Z6972,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),Z7582,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z602,(R (R Z5027 u62 62) u126 126),Z602,Z602⟩,⟨(R u27 Z1397 27),Z6350,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u112 Z2275 112),Z7108,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3572,(R Z7810 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R (R Z5406 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z6751,Z1723,Z1723⟩,⟨Z2663,Z7320,Z2663,Z2663⟩⟩,⟨⟨Z250,(R (R Z4613 u62 62) u126 126),Z250,Z250⟩,⟨(R u117 Z1058 117),(R (R Z5794 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6885,Z1937,Z1937⟩,⟨(R u121 Z2930 121),Z7444,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z453,(R (R Z4879 u78 78) u120 120),Z453,Z453⟩,⟨(R u96 Z1222 96),Z6146,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2163,(R Z7020 u52 52),Z2163,Z2163⟩,⟨Z3376,Z7644,Z3376,Z3376⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z5086 u62 62) u126 126),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1479,Z6455,Z1479,Z1479⟩,⟨(R u112 Z2385 112),(R Z7133 u46 46),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z899,(R (R (R Z5540 u62 62) u103 103) u126 126),Z899,Z899⟩,⟨Z1763,Z6780,Z1763,Z1763⟩,⟨(R u53 Z2736 53),Z7357,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z304,(R (R (R Z4722 u62 62) u124 124) u126 126),Z304,Z304⟩,⟨Z1101,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1101,Z1101⟩,⟨Z1969,Z6907,Z1969,Z1969⟩,⟨Z2946,(R Z7464 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z520,(R Z4920 u127 127),Z520,Z520⟩,⟨Z1300,(R Z6218 u46 46),Z1300,Z1300⟩,⟨Z2185,Z7058,Z2185,Z2185⟩,⟨Z3427,Z7688,Z3427,Z3427⟩⟩,⟨⟨Z706,Z5194,Z706,Z706⟩,⟨(R u96 Z1528 96),(R Z6554 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u112 Z2493 112),Z7179,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4118 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z956,(R (R Z5670 u62 62) u126 126),Z956,Z956⟩,⟨(R Z1817 u103 103),Z6813,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2754 53),Z7400,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4782 u62 62) u78 78) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1126,Z5994,Z1126,Z1126⟩,⟨Z2046,Z6937,Z2046,Z2046⟩,⟨(R u57 Z3010 57),Z7506,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4977 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1334,Z6302,Z1334,Z1334⟩,⟨Z2230,(R Z7078 u46 46),Z2230,Z2230⟩,⟨Z3505,(R Z7746 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z722,(R (R (R Z5266 u62 62) u103 103) u126 126),Z722,Z722⟩,⟨(R u96 Z1587 96),(R Z6658 u46 46),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7217,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R (R Z5361 u62 62) u126 126),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1659,Z6734,Z1659,Z1659⟩,⟨(R Z2634 u52 52),(R (R Z7288 u46 46) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z207 65),Z4482,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z5748 u62 62) u103 103) u120 120) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R Z6852 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),Z7426,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1180,Z6082,Z1180,Z1180⟩,⟨(R u121 Z2125 121),(R Z6978 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,Z7592,Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z5035 u127 127),Z618,Z618⟩,⟨Z1409,Z6378,Z1409,Z1409⟩,⟨Z2295,(R Z7114 u46 46),Z2295,Z2295⟩,⟨Z3591,(R (R Z7828 u46 46) u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5413 u62 62) u120 120) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R Z6760 u46 46),Z1734,Z1734⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7328 u46 46),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z264,(R Z4620 u127 127),Z264,Z264⟩,⟨(R u117 Z1065 117),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1951,Z6890,Z1951,Z1951⟩,⟨(R u121 Z2934 121),Z7448,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z464,(R (R (R Z4892 u62 62) u78 78) u126 126),Z464,Z464⟩,⟨(R u57 Z1242 57),(R Z6156 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2173,Z7038,Z2173,Z2173⟩,⟨Z3386,(R Z7648 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z653,(R (R Z5136 u62 62) u126 126),Z653,Z653⟩,⟨Z1495,(R Z6480 u46 46),Z1495,Z1495⟩,⟨(R u47 Z2414 47),(R Z7141 u46 46),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4008 u78 78) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z908,(R (R Z5564 u62 62) u126 126),Z908,Z908⟩,⟨Z1771,Z6784,Z1771,Z1771⟩,⟨(R u117 Z2740 117),Z7365,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z315,(R (R (R Z4732 u62 62) u126 126) u127 127),Z315,Z315⟩,⟨Z1110,(R (R (R (R Z5872 u62 62) u124 124) u126 126) u127 127),Z1110,Z1110⟩,⟨Z1973,(R Z6913 u46 46),Z1973,Z1973⟩,⟨(R u57 Z2954 57),(R Z7470 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4935 u62 62) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1311,Z6248,Z1311,Z1311⟩,⟨Z2189,(R Z7064 u46 46),Z2189,Z2189⟩,⟨Z3456,Z7699,Z3456,Z3456⟩⟩,⟨⟨Z710,(R Z5207 u127 127),Z710,Z710⟩,⟨Z1553,(R Z6585 u46 46),Z1553,Z1553⟩,⟨(R u128 (R u112 Z2497 112) 128),Z7190,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4158,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z968 u91 91),(R (R Z5696 u62 62) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1827 4),Z6820,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),Z7406,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4789 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1134,Z6010,Z1134,Z1134⟩,⟨(R u112 Z2071 112),(R Z6942 u46 46),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7518 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4999 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1338,Z6313,Z1338,Z1338⟩,⟨(R Z2238 u111 111),Z7085,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3534,(R (R Z7764 u46 46) u52 52),Z3534,Z3534⟩⟩,⟨⟨Z732,(R Z5276 u127 127),Z732,Z732⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z6682 u52 52),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2585,(R Z7225 u52 52),Z2585,Z2585⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R Z5370 u103 103) u124 124),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u65 Z1689 65),Z6738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,Z7297,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1023,(R (R Z5759 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z6864,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7430 u46 46),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4865 u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1189,Z6110,Z1189,Z1189⟩,⟨Z2138,Z7003,Z2138,Z2138⟩,⟨Z3351,Z7618,Z3351,Z3351⟩⟩,⟨⟨Z638,(R (R (R Z5052 u62 62) u120 120) u126 126),Z638,Z638⟩,⟨Z1447,Z6410,Z1447,Z1447⟩,⟨(R Z2342 u111 111),Z7122,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z885,(R Z5529 u124 124),Z885,Z885⟩,⟨Z1743,Z6767,Z1743,Z1743⟩,⟨(R (R Z2718 u120 120) u124 124),Z7337,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z277,(R (R Z4643 u62 62) u126 126),Z277,Z277⟩,⟨Z1082,(R (R (R Z5833 u62 62) u120 120) u126 126),Z1082,Z1082⟩,⟨Z1959,Z6894,Z1959,Z1959⟩,⟨(R u121 Z2938 121),Z7454,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R (R Z4901 u62 62) u78 78) u124 124) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1270 121),Z6174,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z7044,Z2177,Z2177⟩,⟨Z3413,Z7661,Z3413,Z3413⟩⟩,⟨⟨Z658,(R (R Z5163 u62 62) u126 126),Z658,Z658⟩,⟨Z1499,Z6510,Z1499,Z1499⟩,⟨(R u47 Z2418 47),Z7147,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4043 u62 62) u78 78) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z915,(R (R Z5579 u62 62) u126 126),Z915,Z915⟩,⟨Z1789,(R Z6789 u46 46),Z1789,Z1789⟩,⟨(R u117 Z2744 117),(R Z7375 u52 52),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4748 u78 78) u124 124),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1116,Z5970,Z1116,Z1116⟩,⟨(R u47 Z1982 47),Z6920,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2981 121),(R Z7477 u52 52),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4949 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1320,Z6270,Z1320,Z1320⟩,⟨Z2198,Z7070,Z2198,Z2198⟩,⟨Z3472,Z7718,Z3472,Z3472⟩⟩,⟨⟨(R u47 Z714 47),(R Z5232 u124 124),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1568,(R Z6622 u52 52),Z1568,Z1568⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7194,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4252 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z976 4),(R (R Z5706 u124 124) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z6831,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),Z7412,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4815 u78 78) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1151,Z6030,Z1151,Z1151⟩,⟨(R u57 Z2089 57),(R Z6957 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3073 u52 52) u64 64),(R (R Z7562 u46 46) u52 52),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5010 u62 62) u103 103) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u27 Z1347 27),Z6322,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2242,(R Z7091 u46 46),Z2242,Z2242⟩,⟨Z3547,Z7782,Z3547,Z3547⟩⟩,⟨⟨Z737,(R (R Z5290 u62 62) u126 126),Z737,Z737⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6718,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2600,Z7238,Z2600,Z2600⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z748,(R (R (R Z5308 u62 62) u120 120) u126 126),Z748,Z748⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6725,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2606,(R Z7253 u46 46),Z2606,Z2606⟩⟩,⟨⟨Z175,(R Z4378 u103 103),Z175,Z175⟩,⟨(R u68 Z999 68),(R (R Z5716 u103 103) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z6840,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),Z7417,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4825 u78 78) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1172,Z6046,Z1172,Z1172⟩,⟨(R u57 Z2102 57),Z6964,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7576 u52 52),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z5021,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1367 27),(R Z6336 u46 46),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u112 Z2269 112),Z7101,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3566,(R Z7799 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z804 96) 112),(R (R Z5388 u62 62) u126 126),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1706,(R Z6744 u46 46),Z1706,Z1706⟩,⟨Z2659,(R Z7303 u46 46),Z2659,Z2659⟩⟩,⟨⟨Z242,(R (R Z4584 u62 62) u126 126),Z242,Z242⟩,⟨(R u53 Z1043 53),(R (R Z5785 u120 120) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1919 u103 103),(R Z6874 u46 46),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2927 57),Z7439,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z436,(R (R Z4873 u78 78) u124 124),Z436,Z436⟩,⟨(R u96 Z1213 96),Z6130,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2157 u46 46),Z7016,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3359,(R Z7639 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z645,(R (R Z5071 u62 62) u126 126),Z645,Z645⟩,⟨Z1472,Z6450,Z1472,Z1472⟩,⟨(R u112 Z2375 112),Z7129,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z894,(R Z5534 u103 103),Z894,Z894⟩,⟨Z1760,Z6774,Z1760,Z1760⟩,⟨(R u53 Z2731 53),(R Z7349 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z301,(R Z4708 u127 127),Z301,Z301⟩,⟨Z1098,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1098,Z1098⟩,⟨Z1966,Z6902,Z1966,Z1966⟩,⟨(R u121 Z2943 121),Z7461,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,Z4912,Z493,Z493⟩,⟨Z1288,Z6206,Z1288,Z1288⟩,⟨Z2182,Z7055,Z2182,Z2182⟩,⟨Z3422,(R Z7674 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z669,(R (R (R Z5190 u62 62) u124 124) u126 126),Z669,Z669⟩,⟨Z1517,Z6542,Z1517,Z1517⟩,⟨(R (R u47 Z2424 47) u48 48),Z7173,(R (R u47 Z2424 47) u48 48),(R (R u47 Z2424 47) u48 48)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4092,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z944,(R (R (R Z5586 u62 62) u126 126) u127 127),Z944,Z944⟩,⟨(R Z1813 u103 103),Z6800,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2750 117),(R (R Z7393 u46 46) u52 52),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4765 u78 78) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1123,Z5989,Z1123,Z1123⟩,⟨Z2031,Z6934,Z2031,Z2031⟩,⟨(R u57 Z3001 57),(R Z7499 u52 52),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4970,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1329,Z6294,Z1329,Z1329⟩,⟨Z2223,Z7075,Z2223,Z2223⟩,⟨Z3493,(R Z7737 u46 46),Z3493,Z3493⟩⟩,⟨⟨Z719,(R Z5258 u103 103),Z719,Z719⟩,⟨Z1573,Z6653,Z1573,Z1573⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7202,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3801,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z755 u111 111),(R Z5329 u103 103),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6731,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2610,(R Z7261 u46 46),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z186 1),(R Z4470 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R Z6846 u52 52),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),Z7423,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4848 u78 78) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,Z6062,Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6973,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,(R Z7586 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z603,(R Z5028 u127 127),Z603,Z603⟩,⟨(R u27 Z1398 27),Z6354,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u112 Z2279 112),Z7109,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3575,(R (R Z7813 u46 46) u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z5407 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z6752,Z1724,Z1724⟩,⟨Z2665,Z7321,Z2665,Z2665⟩⟩,⟨⟨Z251,(R (R Z4614 u62 62) u126 126),Z251,Z251⟩,⟨(R u117 Z1059 117),(R Z5795 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z6886,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2931 121),Z7445,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z459,(R (R Z4880 u78 78) u124 124),Z459,Z459⟩,⟨(R Z1231 u120 120),Z6149,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2164,(R Z7023 u46 46),Z2164,Z2164⟩,⟨Z3378,Z7645,Z3378,Z3378⟩⟩,⟨⟨(R Z649 u78 78),(R Z5087 u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1481,Z6456,Z1481,Z1481⟩,⟨(R (R Z2399 u78 78) u126 126),(R Z7135 u52 52),(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3976 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z901,(R (R Z5541 u103 103) u127 127),Z901,Z901⟩,⟨Z1764,Z6781,Z1764,Z1764⟩,⟨(R u117 Z2737 117),(R Z7358 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z306,(R (R Z4726 u124 124) u127 127),Z306,Z306⟩,⟨Z1103,(R (R (R Z5868 u62 62) u126 126) u127 127),Z1103,Z1103⟩,⟨Z1970,Z6908,Z1970,Z1970⟩,⟨(R u57 Z2948 57),(R Z7466 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z523,Z4923,Z523,Z523⟩,⟨Z1302,(R Z6226 u52 52),Z1302,Z1302⟩,⟨Z2186,Z7059,Z2186,Z2186⟩,⟨Z3428,Z7691,Z3428,Z3428⟩⟩,⟨⟨Z707,(R Z5197 u103 103),Z707,Z707⟩,⟨Z1531,(R Z6556 u46 46),Z1531,Z1531⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z7184 u46 46),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4120 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z964 u91 91),(R Z5671 u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1818,(R Z6814 u46 46),Z1818,Z1818⟩,⟨(R u53 Z2756 53),Z7401,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4783 u78 78) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1127,Z6002,Z1127,Z1127⟩,⟨(R Z2052 u48 48),Z6939,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3011 57),(R Z7508 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4978 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1335,Z6306,Z1335,Z1335⟩,⟨Z2235,(R Z7080 u52 52),Z2235,Z2235⟩,⟨Z3527,Z7748,Z3527,Z3527⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z5267 u103 103) u127 127),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1593,(R Z6666 u52 52),Z1593,Z1593⟩,⟨Z2560,Z7219,Z2560,Z2560⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u48 48),(R Z5364 u103 103),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u1 Z1663 1),Z6735,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z7294,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4506 u62 62) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z5750 u62 62) u103 103) u124 124) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1877 53),(R Z6854 u52 52),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2845 117),Z7427,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1181,(R Z6094 u52 52),Z1181,Z1181⟩,⟨(R u121 Z2126 121),Z6992,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,Z7599,Z3337,Z3337⟩⟩,⟨⟨Z619,(R (R Z5045 u62 62) u126 126),Z619,Z619⟩,⟨(R u96 Z1431 96),(R Z6394 u52 52),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2320 u46 46),Z7118,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3593,(R Z7835 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R (R (R Z5415 u62 62) u124 124) u126 126),Z859,Z859⟩,⟨Z1735,(R Z6762 u52 52),Z1735,Z1735⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7330 u52 52),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z270,(R Z4638 u124 124),Z270,Z270⟩,⟨(R u117 Z1067 117),(R (R Z5815 u124 124) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z6891,Z1954,Z1954⟩,⟨(R u121 Z2935 121),(R Z7449 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z466,(R (R (R Z4896 u62 62) u78 78) u126 126),Z466,Z466⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6162 u52 52),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2174,Z7041,Z2174,Z2174⟩,⟨Z3388,(R Z7650 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z654,(R (R (R Z5146 u62 62) u103 103) u126 126),Z654,Z654⟩,⟨Z1496,(R Z6486 u52 52),Z1496,Z1496⟩,⟨(R u47 Z2415 47),(R Z7143 u52 52),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4040 u78 78) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z911,(R Z5565 u127 127),Z911,Z911⟩,⟨Z1782,Z6786,Z1782,Z1782⟩,⟨(R u117 Z2741 117),(R Z7366 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z321,(R Z4735 u78 78),Z321,Z321⟩,⟨Z1113,Z5958,Z1113,Z1113⟩,⟨Z1974,(R Z6915 u52 52),Z1974,Z1974⟩,⟨(R u57 Z2955 57),(R Z7472 u52 52),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z541,(R Z4936 u127 127),Z541,Z541⟩,⟨Z1316,Z6254,Z1316,Z1316⟩,⟨(R u47 Z2190 47),(R Z7066 u52 52),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z3469,Z7706,Z3469,Z3469⟩⟩,⟨⟨Z711,(R Z5224 u103 103),Z711,Z711⟩,⟨(R u27 Z1564 27),(R Z6586 u46 46),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u112 Z2498 112),Z7191,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4182 u62 62) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z969 u91 91),(R (R Z5700 u62 62) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),Z6823,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),(R Z7407 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4796 u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1135,(R Z6014 u46 46),Z1135,Z1135⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6944 u52 52),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z3039 121),(R Z7520 u52 52),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5000 u62 62) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1339,Z6314,Z1339,Z1339⟩,⟨Z2239,Z7087,Z2239,Z2239⟩,⟨Z3536,Z7770,Z3536,Z3536⟩⟩,⟨⟨Z733,(R (R Z5283 u62 62) u126 126),Z733,Z733⟩,⟨(R u96 Z1637 96),(R (R Z6694 u46 46) u52 52),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2597,Z7228,Z2597,Z2597⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R (R Z5371 u62 62) u103 103) u126 126),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u65 Z1692 65),Z6739,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z7298,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4552 u103 103) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1027 53),(R (R Z5766 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),(R Z6865 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2883 u64 64),(R Z7432 u52 52),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4866 u62 62) u78 78) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u32 32),Z6114,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2140,(R Z7005 u46 46),Z2140,Z2140⟩,⟨Z3352,(R (R Z7628 u46 46) u52 52),Z3352,Z3352⟩⟩,⟨⟨Z639,(R (R Z5053 u120 120) u127 127),Z639,Z639⟩,⟨Z1450,Z6414,Z1450,Z1450⟩,⟨(R Z2344 u111 111),Z7123,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z887,(R (R Z5530 u62 62) u126 126),Z887,Z887⟩,⟨Z1744,Z6768,Z1744,Z1744⟩,⟨(R u53 Z2721 53),(R Z7339 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4686 u62 62) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1087,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1087,Z1087⟩,⟨Z1961,Z6895,Z1961,Z1961⟩,⟨(R u121 Z2939 121),Z7455,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4902 u78 78) u124 124) u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1271 121),Z6178,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2178,Z7048,Z2178,Z2178⟩,⟨Z3415,Z7662,Z3415,Z3415⟩⟩,⟨⟨Z660,(R (R Z5170 u62 62) u126 126),Z660,Z660⟩,⟨Z1500,Z6514,Z1500,Z1500⟩,⟨(R u47 Z2419 47),(R Z7150 u52 52),(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4044 u62 62) u78 78) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z916,(R (R (R Z5582 u62 62) u120 120) u126 126),Z916,Z916⟩,⟨Z1790,(R Z6791 u52 52),Z1790,Z1790⟩,⟨(R u117 Z2745 117),(R Z7379 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z332 u103 103),(R (R (R Z4749 u62 62) u78 78) u126 126),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1119,Z5978,Z1119,Z1119⟩,⟨Z1984,Z6922,Z1984,Z1984⟩,⟨(R u121 Z2982 121),(R Z7479 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z546,(R (R Z4950 u62 62) u126 126),Z546,Z546⟩,⟨Z1322,Z6274,Z1322,Z1322⟩,⟨(R u47 Z2202 47),Z7071,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3475,(R Z7719 u46 46),Z3475,Z3475⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z5233 u62 62) u126 126),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1569,Z6630,Z1569,Z1569⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7196,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4306 u62 62) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z978 4),(R (R (R Z5707 u62 62) u126 126) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z6833,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2805 u120 120) u126 126),Z7413,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4816 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1155,Z6034,Z1155,Z1155⟩,⟨(R u57 Z2095 57),Z6959,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3074 u52 52) u64 64),Z7568,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5011 u103 103) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1349 27),Z6326,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2245,(R Z7093 u52 52),Z2245,Z2245⟩,⟨Z3548,(R Z7785 u52 52),Z3548,Z3548⟩⟩,⟨⟨Z739,(R Z5291 u127 127),Z739,Z739⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6719,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2601,Z7242,Z2601,Z2601⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z752,(R (R (R Z5310 u62 62) u124 124) u126 126),Z752,Z752⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6726,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2607,(R Z7255 u52 52),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z176 1),Z4388,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1002 68),(R (R Z5722 u103 103) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z6842,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),Z7418,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4840 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1174,Z6050,Z1174,Z1174⟩,⟨(R u121 Z2112 121),Z6966,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7578,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z595,Z5023,Z595,Z595⟩,⟨Z1394,(R Z6342 u52 52),Z1394,Z1394⟩,⟨Z2270,(R Z7103 u46 46),Z2270,Z2270⟩,⟨Z3568,(R Z7801 u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R Z5389 u127 127),Z811,Z811⟩,⟨Z1712,(R Z6746 u52 52),Z1712,Z1712⟩,⟨Z2660,(R Z7305 u52 52),Z2660,Z2660⟩⟩,⟨⟨Z248,Z4592,Z248,Z248⟩,⟨(R u117 Z1053 117),(R (R (R Z5786 u62 62) u124 124) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R Z6876 u52 52),Z1924,Z1924⟩,⟨(R u57 Z2928 57),(R Z7440 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,(R (R (R Z4874 u62 62) u78 78) u126 126),Z440,Z440⟩,⟨(R u96 Z1216 96),Z6132,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2159 u46 46),Z7017,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3373,(R Z7641 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z646 u78 78),(R Z5072 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1473,Z6453,Z1473,Z1473⟩,⟨(R u112 Z2376 112),Z7131,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3625⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z895,(R Z5536 u103 103),Z895,Z895⟩,⟨Z1761,(R Z6775 u46 46),Z1761,Z1761⟩,⟨(R u53 Z2732 53),Z7353,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,(R (R (R Z4714 u62 62) u120 120) u126 126),Z302,Z302⟩,⟨Z1099,(R (R (R Z5862 u62 62) u126 126) u127 127),Z1099,Z1099⟩,⟨Z1967,Z6904,Z1967,Z1967⟩,⟨(R u121 Z2944 121),Z7462,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4918 u124 124),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1296,Z6210,Z1296,Z1296⟩,⟨Z2183,Z7056,Z2183,Z2183⟩,⟨Z3424,(R Z7676 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z5191 u124 124) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1526 u32 32) u62 62),Z6546,(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩,⟨(R u112 Z2491 112),Z7175,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4114 u62 62) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z947,(R (R Z5660 u103 103) u124 124),Z947,Z947⟩,⟨(R Z1814 u103 103),(R Z6802 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2751 117),Z7398,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1124,Z5990,Z1124,Z1124⟩,⟨Z2033,Z6935,Z2033,Z2033⟩,⟨(R u57 Z3002 57),Z7502,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4975 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1330,Z6298,Z1330,Z1330⟩,⟨Z2224,Z7076,Z2224,Z2224⟩,⟨Z3495,Z7742,Z3495,Z3495⟩⟩,⟨⟨(R u47 Z720 47),(R Z5259 u103 103),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u96 Z1581 96),Z6654,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7215,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z756 u111 111),(R (R Z5338 u62 62) u126 126),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6732,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2611,Z7267,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z202 65),Z4475,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1010 68),(R (R Z5731 u103 103) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1865,Z6848,Z1865,Z1865⟩,⟨(R u53 Z2820 53),Z7424,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4850 u78 78) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1178,Z6066,Z1178,Z1178⟩,⟨(R u121 Z2121 121),Z6975,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,Z7588,Z3319,Z3319⟩⟩,⟨⟨Z609,(R Z5033 u124 124),Z609,Z609⟩,⟨(R u27 Z1403 27),Z6358,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u112 Z2281 112),Z7111,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3579,(R Z7819 u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R Z5410 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z6754,Z1726,Z1726⟩,⟨Z2695,Z7323,Z2695,Z2695⟩⟩,⟨⟨Z254,(R (R Z4615 u62 62) u126 126),Z254,Z254⟩,⟨(R u117 Z1062 117),(R (R Z5805 u62 62) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u46 46),Z6888,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2932 121),Z7446,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z461,(R (R (R Z4881 u62 62) u78 78) u126 126),Z461,Z461⟩,⟨Z1235,Z6150,Z1235,Z1235⟩,⟨Z2166,(R Z7025 u52 52),Z2166,Z2166⟩,⟨Z3382,Z7646,Z3382,Z3382⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5113 u62 62) u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1485,Z6470,Z1485,Z1485⟩,⟨(R u47 Z2412 47),Z7137,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3987 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z903,(R (R Z5549 u62 62) u126 126),Z903,Z903⟩,⟨Z1765,Z6782,Z1765,Z1765⟩,⟨(R u117 Z2738 117),(R Z7360 u52 52),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z309,(R (R Z4728 u124 124) u127 127),Z309,Z309⟩,⟨Z1107,(R (R (R (R Z5869 u62 62) u120 120) u124 124) u126 126),Z1107,Z1107⟩,⟨Z1971,Z6910,Z1971,Z1971⟩,⟨(R u57 Z2949 57),Z7468,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z526,Z4927,Z526,Z526⟩,⟨Z1305,Z6234,Z1305,Z1305⟩,⟨Z2187,Z7062,Z2187,Z2187⟩,⟨Z3430,Z7692,Z3430,Z3430⟩⟩,⟨⟨Z708,Z5200,Z708,Z708⟩,⟨(R u96 Z1537 96),(R Z6562 u52 52),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u112 Z2495 112),(R Z7186 u52 52),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4146 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z966,(R (R Z5678 u62 62) u126 126),Z966,Z966⟩,⟨(R u4 Z1822 4),Z6818,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2757 53),Z7402,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4785 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1128,Z6005,Z1128,Z1128⟩,⟨(R Z2056 u48 48),Z6940,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7510 u52 52),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4993,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1336,Z6310,Z1336,Z1336⟩,⟨(R Z2236 u111 111),Z7082,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3530,(R Z7755 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R u47 Z724 47),(R Z5273 u120 120),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6673 u46 46),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2581 u52 52),Z7220,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R Z5368 u103 103),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u1 Z1668 1),Z6736,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2644,Z7295,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z212 65),(R Z4520 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),(R Z6861 u52 52),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z7428,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4857 u62 62) u78 78) u103 103) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z6106,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6994,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,(R Z7601 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z624,(R Z5046 u127 127),Z624,Z624⟩,⟨(R u96 Z1432 96),Z6402,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2328,Z7119,Z2328,Z2328⟩,⟨Z3594,(R (R Z7838 u46 46) u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,(R (R Z5416 u124 124) u127 127),Z864,Z864⟩,⟨Z1736,Z6764,Z1736,Z1736⟩,⟨(R Z2716 u124 124),Z7333,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4641 u62 62) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1069 117),(R (R (R Z5816 u62 62) u126 126) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1955,Z6892,Z1955,Z1955⟩,⟨(R u121 Z2936 121),(R Z7451 u52 52),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z476,(R (R (R (R Z4899 u62 62) u78 78) u120 120) u126 126),Z476,Z476⟩,⟨(R u57 (R u27 Z1250 27) 57),Z6170,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2175,Z7042,Z2175,Z2175⟩,⟨Z3390,Z7654,Z3390,Z3390⟩⟩,⟨⟨Z655,(R (R Z5155 u62 62) u126 126),Z655,Z655⟩,⟨Z1497,Z6493,Z1497,Z1497⟩,⟨(R u47 Z2416 47),Z7145,(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4041 u62 62) u78 78) u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z913,(R (R Z5575 u62 62) u126 126),Z913,Z913⟩,⟨Z1787,Z6787,Z1787,Z1787⟩,⟨(R u117 Z2742 117),Z7372,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z328,(R Z4737 u78 78),Z328,Z328⟩,⟨Z1114,Z5966,Z1114,Z1114⟩,⟨Z1975,Z6917,Z1975,Z1975⟩,⟨(R u57 Z2956 57),Z7474,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4938,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1317,Z6260,Z1317,Z1317⟩,⟨(R u47 Z2194 47),Z7068,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3470,Z7707,Z3470,Z3470⟩⟩,⟨⟨(R u47 Z712 47),Z5229,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u27 Z1565 27),(R Z6594 u52 52),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7192,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4246 u62 62) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z970,(R (R (R Z5703 u62 62) u120 120) u126 126),Z970,Z970⟩,⟨(R u4 Z1833 4),(R Z6825 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2785 117),(R Z7409 u52 52),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4797 u62 62) u78 78) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1137,(R Z6016 u46 46),Z1137,Z1137⟩,⟨Z2083,Z6946,Z2083,Z2083⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7525,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5003 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1340,Z6316,Z1340,Z1340⟩,⟨(R Z2240 u111 111),Z7088,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3543,Z7771,Z3543,Z3543⟩⟩,⟨⟨Z734,(R Z5284 u127 127),Z734,Z734⟩,⟨(R u96 Z1638 96),Z6713,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2598,Z7232,Z2598,Z2598⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z790 96),(R (R Z5372 u103 103) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1694 65),Z6740,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z7299,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4581 u62 62) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u53 Z1032 53),(R (R Z5777 u62 62) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z6869,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2917 57),Z7434,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4867 u78 78) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u32 32),Z6118,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2145,Z7009,Z2145,Z2145⟩,⟨Z3353,Z7633,Z3353,Z3353⟩⟩,⟨⟨Z640,(R (R (R Z5054 u62 62) u124 124) u126 126),Z640,Z640⟩,⟨Z1469,Z6422,Z1469,Z1469⟩,⟨(R Z2345 u111 111),(R Z7124 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z888,(R Z5531 u127 127),Z888,Z888⟩,⟨Z1746,Z6769,Z1746,Z1746⟩,⟨(R u53 Z2725 53),Z7343,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4688 u62 62) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1088,(R (R (R Z5837 u62 62) u126 126) u127 127),Z1088,Z1088⟩,⟨Z1962,Z6896,Z1962,Z1962⟩,⟨(R u121 Z2940 121),Z7456,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z490,(R (R (R (R Z4903 u62 62) u78 78) u126 126) u127 127),Z490,Z490⟩,⟨(R u121 Z1279 121),Z6182,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2179,(R Z7049 u46 46),Z2179,Z2179⟩,⟨Z3417,(R Z7665 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z663,(R (R Z5181 u62 62) u126 126),Z663,Z663⟩,⟨Z1505,(R Z6526 u52 52),Z1505,Z1505⟩,⟨(R u47 Z2420 47),(R Z7154 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4048 u78 78) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z917,(R (R Z5583 u120 120) u127 127),Z917,Z917⟩,⟨Z1793,Z6795,Z1793,Z1793⟩,⟨(R u117 Z2747 117),(R Z7384 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4750 u78 78) u127 127),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1120,Z5982,Z1120,Z1120⟩,⟨(R u47 Z1986 47),Z6923,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7481 u52 52),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4951 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1325,(R Z6278 u46 46),Z1325,Z1325⟩,⟨(R u47 Z2207 47),Z7072,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3488,(R Z7723 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z716,(R Z5234 u127 127),Z716,Z716⟩,⟨(R u27 Z1570 27),Z6634,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7197,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4308 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z982 4),(R Z5708 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z6834,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,Z7414,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),(R Z4818 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1161,Z6038,Z1161,Z1161⟩,⟨(R u57 Z2097 57),Z6960,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3075 u64 64),Z7570,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5018 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1358 27),Z6330,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2264 u48 48),Z7095,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3550,(R (R Z7792 u46 46) u52 52),Z3550,Z3550⟩⟩,⟨⟨Z742,(R Z5300 u124 124),Z742,Z742⟩,⟨(R u96 Z1644 96),Z6720,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2602,Z7248,Z2602,Z2602⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z753 u111 111),(R (R Z5311 u124 124) u127 127),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u96 Z1649 96),(R Z6727 u46 46),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2608,Z7259,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z180 1),Z4390,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5723 u62 62) u103 103) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z6843,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R Z7419 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,(R Z4841 u78 78),Z384,Z384⟩,⟨Z1175,Z6054,Z1175,Z1175⟩,⟨(R u121 Z2115 121),(R Z6967 u46 46),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7581,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z599,(R Z5026 u124 124),Z599,Z599⟩,⟨(R u27 Z1396 27),(R Z6344 u52 52),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u112 Z2273 112),Z7107,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3569,(R Z7806 u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z5395 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,Z6749,Z1718,Z1718⟩,⟨Z2661,(R Z7316 u46 46),Z2661,Z2661⟩⟩,⟨⟨Z249,(R Z4610 u124 124),Z249,Z249⟩,⟨(R u117 Z1056 117),(R (R (R Z5788 u62 62) u126 126) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,(R (R Z6879 u46 46) u52 52),Z1925,Z1925⟩,⟨(R u57 Z2929 57),(R Z7442 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z452,(R (R Z4875 u78 78) u127 127),Z452,Z452⟩,⟨(R u96 Z1219 96),Z6142,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2160,(R Z7018 u46 46),Z2160,Z2160⟩,⟨Z3375,Z7643,Z3375,Z3375⟩⟩,⟨⟨(R Z647 u78 78),(R Z5077 u103 103),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1476,Z6454,Z1476,Z1476⟩,⟨Z2379,Z7132,Z2379,Z2379⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z897,(R (R Z5538 u103 103) u120 120),Z897,Z897⟩,⟨Z1762,(R Z6777 u52 52),Z1762,Z1762⟩,⟨(R u53 Z2735 53),Z7356,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z303,(R (R (R Z4716 u62 62) u120 120) u126 126),Z303,Z303⟩,⟨Z1100,(R (R (R Z5864 u62 62) u120 120) u126 126),Z1100,Z1100⟩,⟨Z1968,Z6905,Z1968,Z1968⟩,⟨(R u121 Z2945 121),Z7463,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z515,(R (R Z4919 u62 62) u126 126),Z515,Z515⟩,⟨Z1299,Z6214,Z1299,Z1299⟩,⟨Z2184,Z7057,Z2184,Z2184⟩,⟨Z3425,(R (R Z7683 u46 46) u52 52),Z3425,Z3425⟩⟩,⟨⟨Z705,(R (R (R Z5192 u62 62) u126 126) u127 127),Z705,Z705⟩,⟨(R u96 Z1527 96),Z6550,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z7178,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4116 u62 62) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z950,(R (R (R Z5661 u62 62) u103 103) u126 126),Z950,Z950⟩,⟨Z1815,Z6809,Z1815,Z1815⟩,⟨(R u117 Z2752 117),Z7399,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4767 u78 78) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1125,Z5992,Z1125,Z1125⟩,⟨Z2036,Z6936,Z2036,Z2036⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7503,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4976 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1331,Z6301,Z1331,Z1331⟩,⟨Z2225,Z7077,Z2225,Z2225⟩,⟨Z3498,Z7743,Z3498,Z3498⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z5265 u103 103) u124 124),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u96 Z1582 96),(R Z6657 u46 46),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7216,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z757 u111 111),(R Z5339 u127 127),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u96 Z1653 96),Z6733,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2613,(R Z7279 u46 46),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z206 65),Z4478,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5741 u62 62) u103 103) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z6850,Z1871,Z1871⟩,⟨(R u53 Z2821 53),Z7425,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4851 u78 78) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1179,Z6078,Z1179,Z1179⟩,⟨(R u121 Z2123 121),Z6976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,Z7591,Z3323,Z3323⟩⟩,⟨⟨Z615,(R (R Z5034 u62 62) u126 126),Z615,Z615⟩,⟨(R u27 Z1404 27),Z6362,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2292 u124 124),Z7112,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3589,(R Z7821 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z5411 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z6755,Z1729,Z1729⟩,⟨Z2696,Z7327,Z2696,Z2696⟩⟩,⟨⟨Z257,(R (R Z4616 u62 62) u126 126),Z257,Z257⟩,⟨(R u117 Z1064 117),(R (R (R Z5812 u62 62) u120 120) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1949 u46 46),Z6889,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2933 121),Z7447,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z462,(R (R Z4882 u78 78) u127 127),Z462,Z462⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6154 u46 46),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2167,(R (R Z7032 u46 46) u52 52),Z2167,Z2167⟩,⟨Z3385,Z7647,Z3385,Z3385⟩⟩,⟨⟨Z651,(R Z5114 u127 127),Z651,Z651⟩,⟨Z1487,(R Z6478 u46 46),Z1487,Z1487⟩,⟨(R u47 Z2413 47),Z7139,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3996 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z905,(R (R Z5557 u62 62) u126 126),Z905,Z905⟩,⟨Z1770,Z6783,Z1770,Z1770⟩,⟨(R u117 Z2739 117),Z7363,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z310,(R (R (R Z4730 u62 62) u126 126) u127 127),Z310,Z310⟩,⟨Z1108,(R (R (R (R Z5871 u62 62) u120 120) u126 126) u127 127),Z1108,Z1108⟩,⟨Z1972,Z6912,Z1972,Z1972⟩,⟨(R u57 Z2950 57),Z7469,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z532,(R Z4934 u124 124),Z532,Z532⟩,⟨Z1310,Z6236,Z1310,Z1310⟩,⟨Z2188,Z7063,Z2188,Z2188⟩,⟨Z3441,(R Z7693 u46 46),Z3441,Z3441⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z5206 u62 62) u126 126),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R (R Z1551 u78 78) u126 126),Z6578,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z7189,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4154,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z967 u91 91),(R (R Z5685 u62 62) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1825 4),Z6819,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),Z7405,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4788 u78 78) u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1129,Z6006,Z1129,Z1129⟩,⟨(R u112 Z2067 112),Z6941,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3013 57),Z7516,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4994,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1337,Z6312,Z1337,Z1337⟩,⟨(R Z2237 u111 111),Z7084,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3531,(R Z7757 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z5275 u62 62) u126 126),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u96 Z1635 96),(R Z6674 u46 46),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2582 u52 52),Z7221,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z782 u32 32) u48 48),(R (R Z5369 u103 103) u120 120),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1680,Z6737,Z1680,Z1680⟩,⟨Z2645,Z7296,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4542 u103 103) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1018,(R (R (R (R Z5752 u62 62) u103 103) u126 126) u127 127),Z1018,Z1018⟩,⟨(R u53 Z1885 53),Z6863,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7429,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1186,Z6109,Z1186,Z1186⟩,⟨Z2136,(R Z6999 u52 52),Z2136,Z2136⟩,⟨Z3341,(R Z7616 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z637,(R (R Z5049 u62 62) u126 126),Z637,Z637⟩,⟨(R (R Z1444 u91 91) u124 124),Z6406,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2330,Z7120,Z2330,Z2330⟩,⟨Z3595,(R (R Z7844 u46 46) u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3862,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z882,(R (R (R Z5417 u62 62) u126 126) u127 127),Z882,Z882⟩,⟨Z1738,Z6766,Z1738,Z1738⟩,⟨(R (R Z2717 u120 120) u124 124),Z7334,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4642 u62 62) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1076,(R (R Z5826 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1957,Z6893,Z1957,Z1957⟩,⟨(R u121 Z2937 121),Z7453,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z482,(R (R (R Z4900 u78 78) u120 120) u127 127),Z482,Z482⟩,⟨(R u121 Z1268 121),Z6172,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2176,Z7043,Z2176,Z2176⟩,⟨Z3412,(R Z7656 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z657,(R Z5156 u127 127),Z657,Z657⟩,⟨Z1498,Z6494,Z1498,Z1498⟩,⟨(R u47 Z2417 47),Z7146,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z4042 u62 62) u78 78) u126 126),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z914,(R Z5576 u127 127),Z914,Z914⟩,⟨Z1788,Z6788,Z1788,Z1788⟩,⟨(R u117 Z2743 117),(R Z7373 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4742 u78 78),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1115,Z5969,Z1115,Z1115⟩,⟨Z1976,Z6919,Z1976,Z1976⟩,⟨(R u121 Z2980 121),(R Z7475 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4940,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1319,Z6266,Z1319,Z1319⟩,⟨(R u47 Z2196 47),Z7069,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3471,(R Z7708 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z713,(R Z5231 u120 120),Z713,Z713⟩,⟨(R u27 Z1566 27),Z6602,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7193,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4250 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z973 4),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),Z6829,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2786 117),Z7411,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4798 u78 78) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1146,(R Z6022 u52 52),Z1146,Z1146⟩,⟨(R u57 Z2086 57),Z6952,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3062,(R Z7553 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5009 u103 103) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1346 27),Z6318,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2241 u111 111),Z7089,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3546,Z7776,Z3546,Z3546⟩⟩,⟨⟨Z736,(R Z5289 u124 124),Z736,Z736⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6716,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2599,Z7233,Z2599,Z2599⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z792 96),Z5377,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u65 Z1698 65),Z6742,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7301,Z2649,Z2649⟩⟩,⟨⟨Z225,(R (R Z4582 u62 62) u126 126),Z225,Z225⟩,⟨(R u53 Z1038 53),(R (R Z5781 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R Z6870 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2920 57),Z7435,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4868 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1208 u32 32),Z6124,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2151,Z7010,Z2151,Z2151⟩,⟨Z3355,Z7634,Z3355,Z3355⟩⟩,⟨⟨Z641,(R (R Z5055 u124 124) u127 127),Z641,Z641⟩,⟨Z1470,Z6426,Z1470,Z1470⟩,⟨Z2346,(R Z7126 u52 52),Z2346,Z2346⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z891,(R Z5532 u103 103),Z891,Z891⟩,⟨Z1749,Z6770,Z1749,Z1749⟩,⟨(R u53 Z2726 53),Z7344,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z281,(R (R Z4704 u62 62) u126 126),Z281,Z281⟩,⟨Z1090,(R (R Z5855 u62 62) u126 126),Z1090,Z1090⟩,⟨Z1963,(R Z6897 u46 46),Z1963,Z1963⟩,⟨(R u121 Z2941 121),(R Z7457 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4907,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1280 121),Z6190,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,(R Z7051 u52 52),Z2180,Z2180⟩,⟨Z3418,(R Z7669 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z664,(R (R Z5185 u62 62) u126 126),Z664,Z664⟩,⟨Z1506,Z6534,Z1506,Z1506⟩,⟨(R u47 Z2421 47),(R Z7159 u46 46),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4080 u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u27 Z935 27),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1799,Z6796,Z1799,Z1799⟩,⟨(R u117 Z2748 117),(R Z7388 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R Z4754 u78 78),Z334,Z334⟩,⟨Z1121,Z5985,Z1121,Z1121⟩,⟨(R u47 Z1995 47),(R Z6928 u46 46),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2999,(R (R Z7484 u46 46) u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),(R Z4968 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1326,(R Z6280 u46 46),Z1326,Z1326⟩,⟨Z2217,Z7073,Z2217,Z2217⟩,⟨Z3489,(R (R Z7728 u46 46) u52 52),Z3489,Z3489⟩⟩,⟨⟨Z717,Z5248,Z717,Z717⟩,⟨(R u27 Z1571 27),(R Z6638 u46 46),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7198 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4310 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z984 4),(R (R Z5714 u103 103) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R Z6835 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),Z7415,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4822 u78 78) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1163,Z6040,Z1163,Z1163⟩,⟨(R u57 Z2099 57),Z6961,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7572,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5019 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u27 Z1363 27),(R Z6333 u46 46),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2266,Z7096,Z2266,Z2266⟩,⟨Z3563,Z7797,Z3563,Z3563⟩⟩,⟨⟨Z743,(R (R Z5301 u62 62) u126 126),Z743,Z743⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6722,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2604,Z7251,Z2604,Z2604⟩,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30456 ok30456)
