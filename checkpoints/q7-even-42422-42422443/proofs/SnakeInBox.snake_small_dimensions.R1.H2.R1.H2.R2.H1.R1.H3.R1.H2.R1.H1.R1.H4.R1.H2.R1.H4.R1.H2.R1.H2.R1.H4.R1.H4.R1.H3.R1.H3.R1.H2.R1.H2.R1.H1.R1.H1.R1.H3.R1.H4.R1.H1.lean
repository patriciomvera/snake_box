import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s38089 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14093884496544902529086) (lf 6493974567954688507918) (lf 286725)) (node (lf 1351717) (lf 13690830855) (lf 1153040264479834172) (lf 1351717)) (node (lf 69823216705591) (lf 9371756731943835041836) (lf 69823216705591) (lf 69823216705591)) (node (lf 1712289) (lf 1035941172046774350) (lf 1712289) (lf 1712289))) (node (node (lf 1138699) (lf 3260709) (lf 8560226080294565445652) (lf 1138699)) (node (lf 12550758539) (lf 102263642062906) (lf 12550758539) (lf 12550758539)) (node (lf 4899528773) (lf 139650191573046) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 1022405085873045518) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10134659219) (lf 3490135) (lf 7305739403486046912544) (lf 10134659219)) (node (lf 33538661834773) (lf 1144039658738401380) (lf 33538661834773) (lf 33538661834773)) (node (lf 12322920481182758518798) (lf 8855274923874838855732) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 15906480301) (lf 1022420480512458788) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671579283) (lf 3539327) (lf 8560262118987189125158) (lf 10671579283)) (node (lf 3825655849) (lf 1135009371282964538) (lf 3825655849) (lf 3825655849)) (node (lf 12618104419007622332438) (lf 9372080996614564446262) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 1044959920871243838) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1204363) (lf 3227907) (lf 7969822180245194080270) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1089656) (lf 8560262135479863541828) (lf 6641602578041397330052)) (node (lf 4094107697) (lf 9371864818334892130348) (lf 4094107697) (lf 4094107697)) (node (lf 1876069) (lf 9372026971011221946454) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3473717) (lf 792716003963699222) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1144026463994478597) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012101) (lf 138552156323916) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 1022407285298987028) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12147957909) (lf 3457381) (lf 8560172043696106668064) (lf 12147957909)) (node (lf 103916265447573) (lf 139646433427463) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418129) (lf 8043744285419708792884) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722499121) (lf 1022418282294476848) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10805797005) (lf 102265185689658) (lf 1153024870511509552) (lf 10805797005)) (node (lf 101716906541208) (lf 113260301844558) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076770979996205891734) (lf 9371909862027747311674) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 124808529150032) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1105927) (lf 3260685) (lf 6493974571253223391252) (lf 1105927)) (node (lf 1035927981061849222) (lf 981883683873701940) (lf 140753058463836) (lf 1035927981061849222)) (node (lf 8338874188302428700867) (lf 9298140892434703007788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 9298240002412830916708) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1216014781417381894) (lf 3408193) (lf 1044917583902113814) (lf 1216014781417381894)) (node (lf 62125695672361) (lf 1144027564110495822) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698537163) (lf 125358956118106) (lf 14698537163) (lf 14698537163)) (node (lf 1941731) (lf 1022424877619511318) (lf 1941731) (lf 1941731))) (node (node (lf 7895918115861830975622) (lf 3408241) (lf 8560081973902582349860) (lf 7895918115861830975622)) (node (lf 34638441930775) (lf 1144008873956327468) (lf 34638441930775) (lf 34638441930775)) (node (lf 16174948553) (lf 1080962874669400116) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314385) (lf 855785090914435128) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88521357582479) (lf 11543814188) (lf 1153049059767681072) (lf 88521357582479)) (node (lf 105015911211163) (lf 125354929750116) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 8043744298613848326220) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577781975) (lf 1153002877862707212) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598057) (lf 3227927) (lf 1153018271562596372) (lf 598057)) (node (lf 11879653541) (lf 981884783385329718) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 119858847760436) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 1022395190134030348) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731956877) (lf 3457357) (lf 7305649331493499338784) (lf 9731956877)) (node (lf 3959857203) (lf 119854821228549) (lf 3959857203) (lf 3959857203)) (node (lf 112713566560397) (lf 138554572243056) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 1022413883174158368) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805780631) (lf 3539321) (lf 1153040262869221412) (lf 10805780631)) (node (lf 101717107859607) (lf 918833290633904180) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973368853) (lf 9298086854736732602422) (lf 5973368853) (lf 5973368853)) (node (lf 974931) (lf 1022425979681292348) (lf 974931) (lf 974931))) (node (node (lf 7010483411371519295630) (lf 1135001673158066220) (lf 1153030368606601272) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 119858310889516) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089167) (lf 1080976068808933452) (lf 2089167) (lf 2089167)) (node (lf 2056411) (lf 1153030365653811212) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 286731) (lf 17114783983) (lf 1153009475066789902) (lf 286731)) (node (lf 55528894341157) (lf 14362386518) (lf 1153030369009254462) (lf 55528894341157)) (node (lf 140200551833759) (lf 9297978762848117375020) (lf 140200551833759) (lf 140200551833759)) (node (lf 17248755873) (lf 1135020364117508174) (lf 17248755873) (lf 17248755873))) (node (node (lf 5033271307) (lf 3227943) (lf 140747421220884) (lf 5033271307)) (node (lf 24741897609229) (lf 1144016568994218042) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 119859250413626) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642281) (lf 1022418280012775438) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403111059) (lf 3359067) (lf 1153022670414479392) (lf 10403111059)) (node (lf 31339638464533) (lf 1144040757645852677) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858300559) (lf 8043699249423435006004) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 124805576359972) (lf 7584211023) (lf 7584211023))) (node (node (lf 12550627475) (lf 125353386082309) (lf 7674674293757002055728) (lf 12550627475)) (node (lf 3825639449) (lf 981896879556739148) (lf 3825639449) (lf 3825639449)) (node (lf 16577667287) (lf 918836586618650682) (lf 16577667287) (lf 16577667287)) (node (lf 8389599349) (lf 1022431477776384068) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1153024868229808142) (lf 1597587)) (node (lf 8412526040113757855876) (lf 16912449543) (lf 8560226107782356140102) (lf 8412526040113757855876)) (node (lf 1441185969646010416) (lf 8486430109994477797420) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731139018789) (lf 9298185953719744233562) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 3178809) (lf 7969822184643240591382) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 963883579015348302) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443769540) (lf 125358150811726) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1007725) (lf 1022420479438716948) (lf 1007725) (lf 1007725))) (node (node (lf 10256777027746147745798) (lf 3424615) (lf 1153035864554209312) (lf 10256777027746147745798)) (node (lf 134702322458773) (lf 1144052852877934716) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716465226540220432) (lf 8412697181293080428596) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13577312605488510795824) (lf 1022421580829409328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12684845197) (lf 119857371365381) (lf 8560145030894435418160) (lf 12684845197)) (node (lf 33539064422427) (lf 1035945572643422294) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901705) (lf 9298140900131284402234) (lf 8120901705) (lf 8120901705)) (node (lf 8121147495) (lf 1044959922616074328) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 581639) (lf 3211535) (lf 7969714097152671875092) (lf 581639)) (node (lf 3825541159) (lf 1080962875676033076) (lf 3825541159) (lf 3825541159)) (node (lf 6778626117) (lf 8855473077860397006892) (lf 6778626117) (lf 6778626117)) (node (lf 1892455) (lf 9372081021903331885156) (lf 1892455) (lf 1892455))) (node (node (lf 927828394321764486) (lf 3178821) (lf 6936768489915630878746) (lf 927828394321764486)) (node (lf 7583703057) (lf 1026938369496236039) (lf 7583703057) (lf 7583703057)) (node (lf 8043708269824413548682) (lf 138553095848026) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 1044959918186889238) (lf 1958091) (lf 1958091))) (node (node (lf 1253401) (lf 3359091) (lf 8560118002699601379364) (lf 1253401)) (node (lf 30239992635415) (lf 13691502668) (lf 30239992635415) (lf 30239992635415)) (node (lf 712787) (lf 9372080995515052818484) (lf 712787) (lf 712787)) (node (lf 9445818464107210014928) (lf 1022435875017654328) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805829775) (lf 837764097751072812) (lf 8560136028093227171896) (lf 10805829775)) (node (lf 9224218816401005428890) (lf 1135033560538775654) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869901) (lf 9371909871923351961676) (lf 6241869901) (lf 6241869901)) (node (lf 66528440295481) (lf 1153009474932572172) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1384583) (lf 3244315) (lf 828743701471100948) (lf 1384583)) (node (lf 15637815465) (lf 100064618807350) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768226848774) (lf 138550545711156) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 1022408384273760268) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715085) (lf 3178833) (lf 7969741125347505913888) (lf 10805715085)) (node (lf 12282405043) (lf 1144034160575987717) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 139654889193596) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 1022420480244023328) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393365) (lf 3391869) (lf 6936768496512700645414) (lf 12416393365)) (node (lf 105015642742935) (lf 1035926880945750068) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241853461) (lf 8855419040162426601526) (lf 6241853461) (lf 6241853461)) (node (lf 2023669) (lf 1022435875286089788) (lf 2023669) (lf 2023669))) (node (node (lf 1319071) (lf 1144008872412823596) (lf 1153040264211398712) (lf 1319071)) (node (lf 12685107373) (lf 138550008840236) (lf 12685107373) (lf 12685107373)) (node (lf 17114554583) (lf 9372081008709192351820) (lf 17114554583) (lf 17114554583)) (node (lf 14020088513050675347516) (lf 1153049057351761932) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002353) (lf 7674593210272011567118) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 15301910628) (lf 140750239793214) (lf 99517145063587)) (node (lf 139650796044446) (lf 837764096744439852) (lf 139650796044446) (lf 139650796044446)) (node (lf 827491) (lf 8855419057754612645974) (lf 827491) (lf 827491))) (node (node (lf 10403029131) (lf 3375405) (lf 7674566193072293806102) (lf 10403029131)) (node (lf 33538124849165) (lf 981896878013235276) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047094345) (lf 12483231802) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 1022431474152505358) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161240211) (lf 3490139) (lf 8560136014899087638560) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 1135039056553410672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448463) (lf 9298077846437966217268) (lf 14027448463) (lf 14027448463)) (node (lf 16175194343) (lf 846767996055027750) (lf 16175194343) (lf 16175194343))) (node (node (lf 14698373275) (lf 138547525812229) (lf 1153022671488221232) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 112160790216780) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415255) (lf 8412643141396086767674) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 140752723673156) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 106501) (lf 3211529) (lf 1153030365788028942) (lf 106501)) (node (lf 88859811120682653817520134) (lf 17046683655) (lf 1153049061244076102) (lf 88859811120682653817520134)) (node (lf 1441184869865881632) (lf 8412679162496524402732) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678058756990325784612) (lf 9372026973210245202010) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 13758472331) (lf 3359035) (lf 1153025968278323222) (lf 13758472331)) (node (lf 6936768500368374268044) (lf 1035941173053407310) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214723) (lf 138552290541646) (lf 5302214723) (lf 5302214723)) (node (lf 909387) (lf 1022435872601735188) (lf 909387) (lf 909387))) (node (node (lf 100615582834835) (lf 3309929) (lf 1044923081460252704) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 918828892587393068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178595533) (lf 9298140896832749518900) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074417) (lf 124806381666352) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12684796045) (lf 125354929872996) (lf 1153030368069730352) (lf 12684796045)) (node (lf 94905178124558541550665754) (lf 1144031963700510806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 9371972912422530613306) (lf 14564384921) (lf 14564384921)) (node (lf 8523800663) (lf 17180680284) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1630343) (lf 3178773) (lf 6789140490831622602772) (lf 1630343)) (node (lf 7046766629) (lf 1135006071204577332) (lf 7046766629) (lf 7046766629)) (node (lf 918844288368394372) (lf 1135001672419835948) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 1144040757646000230) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473615) (lf 3342661) (lf 1153022670011826202) (lf 3288473615)) (node (lf 97318323159184) (lf 117655797940229) (lf 97318323159184) (lf 97318323159184)) (node (lf 44535388872717) (lf 15301804132) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 846761398985261082) (lf 2056395) (lf 2056395))) (node (node (lf 5972893719) (lf 3506547) (lf 1153024869706203172) (lf 5972893719)) (node (lf 93696104730989123407855638) (lf 15302115428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107619411) (lf 9371783759039157452854) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464106941382832) (lf 140749837197368) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671579287) (lf 981879285827190828) (lf 7969849224932702535736) (lf 10671579287)) (node (lf 4094124077) (lf 139648580960376) (lf 4094124077) (lf 4094124077)) (node (lf 1567320846287716428) (lf 9371927886321861476428) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 13872496543863466033208) (lf 6936768482219049484300) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1384581) (lf 3244321) (lf 8560136008302017871892) (lf 1384581)) (node (lf 3959791659) (lf 1144014369836744758) (lf 3959791659) (lf 3959791659)) (node (lf 127008023044291) (lf 113261912113206) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1022420478901846028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027071633) (lf 3342673) (lf 7010555469509138186272) (lf 14027071633)) (node (lf 12550856883) (lf 1035953267681312868) (lf 12550856883) (lf 12550856883)) (node (lf 1062963875027697804) (lf 8043600170231632674868) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980517101) (lf 1022431475360464928) (lf 16980517101) (lf 16980517101))) (node (node (lf 14564139161) (lf 3506557) (lf 8560118003799113007142) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 918834390145531958) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711205956) (lf 9371972910223507357750) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2007219) (lf 1044959920737026108) (lf 2007219) (lf 2007219))) (node (node (lf 2617548835) (lf 12080701492) (lf 855787289467928636) (lf 2617548835)) (node (lf 139100905971885) (lf 7527082324569524437036) (lf 139100905971885) (lf 139100905971885)) (node (lf 14430101663) (lf 9371909873022863589454) (lf 14430101663) (lf 14430101663)) (node (lf 141304224653501) (lf 6124994650483552600078) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138823) (lf 141304291885296) (lf 1153018271159943182) (lf 1138823)) (node (lf 99517413531813) (lf 16107044869) (lf 7969930296323065118788) (lf 99517413531813)) (node (lf 4228358177) (lf 8043699245025388494892) (lf 4228358177) (lf 4228358177)) (node (lf 1876195) (lf 1026938370838528086) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 3309873) (lf 6789194535126662774806) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 112159112495180) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270279) (lf 119860458373196) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 140752723230734) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3556974613) (lf 3514795) (lf 7969849211738563002400) (lf 3556974613)) (node (lf 101716973740181) (lf 138546787581957) (lf 101716973740181) (lf 101716973740181)) (node (lf 13893165199) (lf 8412643138097551884340) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 1022435873809694758) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 1294343) (lf 7674692308155511570480) (lf 120409073868947)) (node (lf 101717040857256) (lf 981897979068366926) (lf 101717040857256) (lf 101717040857256)) (node (lf 16577650887) (lf 9371873833230728282170) (lf 16577650887) (lf 16577650887)) (node (lf 7852564533) (lf 1044959921408114758) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1155205) (lf 3326217) (lf 1153049057485979662) (lf 1155205)) (node (lf 819747502366670982) (lf 927840488345157684) (lf 140751447752784) (lf 819747502366670982)) (node (lf 14161584323) (lf 9371909854331165917228) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644005) (lf 8855473108646722584676) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7527046280383705464964) (lf 3506491) (lf 1153030366324899862) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 113258758340686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 131955757547606) (lf 13758980291) (lf 13758980291)) (node (lf 1007659) (lf 1022405086409916438) (lf 1007659) (lf 1007659))) (node (node (lf 100615985488019) (lf 3457387) (lf 6789194542823244169252) (lf 100615985488019)) (node (lf 34638441930803) (lf 1035922482899238956) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579145) (lf 1026919679140855860) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 140749300523056) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 103364831690892) (lf 10604306552) (lf 8560262124484747264048) (lf 103364831690892)) (node (lf 105016045559979) (lf 119857371611226) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398212635) (lf 9372080998813587701818) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 5903597691702104670220) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 335889) (lf 3293461) (lf 7674593213570546450452) (lf 335889)) (node (lf 11342766245) (lf 1144013270459334708) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878649892996) (lf 102266661453876) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288199) (lf 9372081028500401651824) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957261) (lf 3260743) (lf 1153030366593335322) (lf 5435957261)) (node (lf 131953274978448) (lf 1026940570734198874) (lf 131953274978448) (lf 131953274978448)) (node (lf 100344827885064449117683724) (lf 15436021862) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 124804905271322) (lf 1941613) (lf 1941613))) (node (node (lf 3825475609) (lf 3408249) (lf 8560181053094384680996) (lf 3825475609)) (node (lf 101717107957911) (lf 16912728188) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 918834387595395126) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 1022421581634715708) (lf 958547) (lf 958547))) (node (node (lf 105014031999119) (lf 1080958477629521964) (lf 7969876246530466807864) (lf 105014031999119)) (node (lf 68723570860077) (lf 102266124582956) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794207) (lf 9371972922318135263308) (lf 1794207) (lf 1794207)) (node (lf 1007707) (lf 1153022669072302092) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1384601) (lf 3424547) (lf 7674728321559367811092) (lf 1384601)) (node (lf 11611234467) (lf 963872583899070522) (lf 11611234467) (lf 11611234467)) (node (lf 8486466154191170060422) (lf 126456051843126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1022435872064864268) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 3490133) (lf 8560081971703559094304) (lf 1812111379)) (node (lf 12550824083) (lf 125353386246244) (lf 12550824083) (lf 12550824083)) (node (lf 44535523139599) (lf 7600896326860307644468) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676941) (lf 140752723378208) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738707979) (lf 3408255) (lf 1153025969352065062) (lf 50031738707979)) (node (lf 1515577) (lf 981886983952089146) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 9371981917422762115126) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 140754334220348) (lf 2023603) (lf 2023603))) (node (node (lf 12013838499) (lf 12214919222) (lf 1153029269363392572) (lf 12013838499)) (node (lf 1564735) (lf 8486313016404165951532) (lf 1564735) (lf 1564735)) (node (lf 1777873) (lf 9371927887421373104206) (lf 1777873) (lf 1777873)) (node (lf 1153060609606910140) (lf 7969669057857863204878) (lf 1153060609606910140) (lf 1153060609606910140)))))) (node (node (node (node (node (lf 548869) (lf 1720444884832141374) (lf 6789122473134578204686) (lf 548869)) (node (lf 29140078370853) (lf 13691314252) (lf 1044938474623041596) (lf 29140078370853)) (node (lf 105015911309471) (lf 6863008545114027376684) (lf 105015911309471) (lf 105015911309471)) (node (lf 2105505) (lf 9298194954321929224270) (lf 2105505) (lf 2105505))) (node (node (lf 1006739467) (lf 3309861) (lf 1153035863748902932) (lf 1006739467)) (node (lf 837764100167843978) (lf 1135009369739460666) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436416071) (lf 112162668904506) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 1022407284896333838) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 3227993) (lf 7674674284960909033504) (lf 10403094675)) (node (lf 29140480991253) (lf 1080990363466727526) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920480632667160590) (lf 9297996781644673400884) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 1022424878559035428) (lf 1957999) (lf 1957999))) (node (node (lf 10671579275) (lf 1089543) (lf 140748629180454) (lf 10671579275)) (node (lf 3825655833) (lf 1144016570537721914) (lf 3825655833) (lf 3825655833)) (node (lf 14564384979) (lf 8043699252721969889338) (lf 14564384979) (lf 14564384979)) (node (lf 1728691) (lf 140750239850558) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335435) (lf 3260675) (lf 828740402936217614) (lf 1335435)) (node (lf 8412490009117514285188) (lf 1106040) (lf 1153040265016705092) (lf 8412490009117514285188)) (node (lf 4094107681) (lf 7896134299634698403884) (lf 4094107681) (lf 4094107681)) (node (lf 59930430971973) (lf 9372081014206750490710) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1155085) (lf 3522869) (lf 1153018271696814102) (lf 1155085)) (node (lf 103915728511141) (lf 1144026464464650316) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564335817) (lf 139651667968076) (lf 14564335817) (lf 14564335817)) (node (lf 1080992018976014504) (lf 1022413882368851988) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 810731505810817156) (lf 3506533) (lf 1153029267484344352) (lf 810731505810817156)) (node (lf 101716973625493) (lf 139647037456504) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716465226540220488) (lf 963869284357554228) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129454063665) (lf 846773493613166640) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684894363) (lf 112160790339660) (lf 7674701315354766327856) (lf 12684894363)) (node (lf 1531963) (lf 1135020366399242318) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 8412697184591615311930) (lf 1777753) (lf 1777753)) (node (lf 138554908639412) (lf 1044959922079203408) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 122887) (lf 3293453) (lf 6789122476433113088020) (lf 122887)) (node (lf 1384489) (lf 1026919677798285317) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 9371927868729675431980) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 9372026978707803340900) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 711647915559436422) (lf 3440961) (lf 140747555438614) (lf 711647915559436422)) (node (lf 3288702993) (lf 981902375437156438) (lf 3288702993) (lf 3288702993)) (node (lf 13893197963) (lf 126458467762266) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 1022431474689376278) (lf 1941707) (lf 1941707))) (node (node (lf 7896026202252887867526) (lf 3441009) (lf 1153018272636338212) (lf 7896026202252887867526)) (node (lf 65425170178103) (lf 12080889908) (lf 65425170178103) (lf 65425170178103)) (node (lf 16174948497) (lf 9372026952319524274228) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314353) (lf 1022421581366280248) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 105014166282391) (lf 11543830572) (lf 7010609525898806263864) (lf 105014166282391)) (node (lf 9224227824150620029098) (lf 1144039660281905252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388194831515674) (lf 8412679180088710447180) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577781943) (lf 1153003977374351372) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 79791760605869320014184452) (lf 3277079) (lf 7231952420594004721684) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1026920779659116598) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 125356405981236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1022399588180606988) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715087) (lf 3490125) (lf 738678305993293856) (lf 10805715087)) (node (lf 3959873587) (lf 119855828107354) (lf 3959873587) (lf 3959873587)) (node (lf 130306155323589) (lf 139654083887216) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 828750299010629664) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393367) (lf 3187075) (lf 140748494962724) (lf 12416393367)) (node (lf 135802102669479) (lf 927840489888661556) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241804357) (lf 9371873831031705026614) (lf 6241804357) (lf 6241804357)) (node (lf 974899) (lf 936852083230507068) (lf 974899) (lf 974899))) (node (node (lf 1318945) (lf 1144008871808172037) (lf 7969930289725995352120) (lf 1318945)) (node (lf 103916399665325) (lf 125355869110316) (lf 103916399665325) (lf 103916399665325)) (node (lf 1695903) (lf 9372026965513663807564) (lf 1695903) (lf 1695903)) (node (lf 2056379) (lf 1153035863212032012) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548875) (lf 17114783935) (lf 8560027918612425900046) (lf 548875)) (node (lf 88253503491431971867082756) (lf 14362402902) (lf 1153035866567475262) (lf 88253503491431971867082756)) (node (lf 105015844192414) (lf 9371765739143089799212) (lf 105015844192414) (lf 105015844192414)) (node (lf 17248690337) (lf 1144027563506466894) (lf 17248690337) (lf 17248690337))) (node (node (lf 1812062219) (lf 3260711) (lf 1153049057888632852) (lf 1812062219)) (node (lf 33538393350181) (lf 927853682484691020) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286981) (lf 125356808634426) (lf 5973286981) (lf 5973286981)) (node (lf 108807456308923179341512744) (lf 846754801915494414) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013723795) (lf 3391835) (lf 7010609512704666730528) (lf 12013723795)) (node (lf 33538661720085) (lf 1144040758115811430) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448519) (lf 8412634130898297126964) (lf 14027448519) (lf 14027448519)) (node (lf 8523735143) (lf 1044959919126413348) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698111123) (lf 131950455947269) (lf 7969822198936891752496) (lf 14698111123)) (node (lf 8120639541) (lf 1026932875830526028) (lf 8120639541) (lf 8120639541)) (node (lf 14564384919) (lf 9298077849736501100602) (lf 14564384919) (lf 14564384919)) (node (lf 8121131109) (lf 1022435875822960708) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597603) (lf 3547567) (lf 7674701296663068655630) (lf 1597603)) (node (lf 1368103) (lf 16912539772) (lf 1153035867104346182) (lf 1368103)) (node (lf 1441185969646010400) (lf 927836089292013612) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076773038304280644) (lf 9298194960918998990938) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797121270128132100) (lf 3277113) (lf 8560117995003019984918) (lf 9887797121270128132100)) (node (lf 130304007577741) (lf 981897977390645326) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 126457662455886) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1022424877485293588) (lf 893003) (lf 893003))) (node (node (lf 84023517546404981246148614) (lf 3457383) (lf 972865486616985632) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 11544018988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716465226540187664) (lf 8486484157588052852788) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312604388730732592) (lf 1022424879364341808) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805747853) (lf 119857371717722) (lf 1153025970023153712) (lf 10805747853)) (node (lf 34638576115739) (lf 1080981568917209174) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901657) (lf 9371927876426256826426) (lf 8120901657) (lf 8120901657)) (node (lf 8121147479) (lf 140751984681048) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1171591) (lf 3244303) (lf 8560009907512451268628) (lf 1171591)) (node (lf 7046766631) (lf 98964099989509) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 1035922480349102124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427989127207) (lf 9298240003512342544486) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1187857) (lf 3195205) (lf 1153018271965249562) (lf 1187857)) (node (lf 11216124826914660876304) (lf 1026938371845161046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1679437) (lf 139652607492186) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 1022405086678351898) (lf 1958059) (lf 1958059))) (node (node (lf 1677910037) (lf 3391859) (lf 1153022670682914852) (lf 1677910037)) (node (lf 34638307581975) (lf 13825720398) (lf 34638307581975) (lf 34638307581975)) (node (lf 745555) (lf 7600896327959819272246) (lf 745555) (lf 745555)) (node (lf 9445818464107210014896) (lf 101161714286648) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12819112095) (lf 918828890909671468) (lf 1153024871048380472) (lf 12819112095)) (node (lf 9224227823600260169882) (lf 1144040759793533030) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369947) (lf 8412697194487219961932) (lf 8389369947) (lf 8389369947)) (node (lf 66527500640313) (lf 6493992581253686394892) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1646727) (lf 3277083) (lf 8560117993903508357140) (lf 1646727)) (node (lf 15637881001) (lf 1135007169977434117) (lf 15637881001) (lf 15637881001)) (node (lf 127008023060679) (lf 139650057355316) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 1022413881831981068) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3211601) (lf 1153012774809681952) (lf 11879456909)) (node (lf 12550840499) (lf 1144034161046044762) (lf 12550840499) (lf 12550840499)) (node (lf 1062963875027697860) (lf 6863008549512073887796) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389500973) (lf 1022421579755667488) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877013) (lf 3416479) (lf 7969786164642314584102) (lf 14563877013)) (node (lf 135801968320663) (lf 98966650683444) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973254165) (lf 981884782378696758) (lf 5973254165) (lf 5973254165)) (node (lf 2056437) (lf 103360737542204) (lf 2056437) (lf 2056437))) (node (node (lf 1319065) (lf 12080021509) (lf 1044936275599786040) (lf 1319065)) (node (lf 139100906021037) (lf 139649520484396) (lf 139100906021037) (lf 139100906021037)) (node (lf 14698602655) (lf 8412679181188222074958) (lf 14698602655) (lf 14698602655)) (node (lf 14020088513050675216444) (lf 5903624714399380570126) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138821) (lf 17249067261) (lf 1153012773601722382) (lf 1138821)) (node (lf 99517413499043) (lf 15435874309) (lf 7674737355146901635140) (lf 99517413499043)) (node (lf 139650796011678) (lf 9297996777246626889772) (lf 139650796011678) (lf 139650796011678)) (node (lf 843875) (lf 9298140915524447191126) (lf 843875) (lf 843875))) (node (node (lf 11476770955) (lf 3440941) (lf 7969714098252183502870) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 1026932871938015239) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047159881) (lf 138550948364346) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 1022435872199081998) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 1153024869437767712) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 1144046255204073477) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131405666967695) (lf 9371864822732938641460) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114734831) (lf 1022420480646676518) (lf 17114734831) (lf 17114734831))) (node (node (lf 102815008776339) (lf 94568604295212) (lf 7010609521500759752752) (lf 102815008776339)) (node (lf 101717107974313) (lf 1135019266887614540) (lf 101717107974313) (lf 101717107974313)) (node (lf 14430134471) (lf 8855364999165921312826) (lf 14430134471) (lf 14430134471)) (node (lf 1024117) (lf 1022431477910601798) (lf 1024117) (lf 1024117)))) (node (node (node (lf 172037) (lf 3227913) (lf 1153035863346249742) (lf 172037)) (node (lf 10847144912192706764806) (lf 17046757502) (lf 972891874896052304) (lf 10847144912192706764806)) (node (lf 4765294659) (lf 8855401020266358947884) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1135026961187274842) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11611021453) (lf 3391803) (lf 8560172038198548529174) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 1080977169192976462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 139651802185806) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 124804502618132) (lf 909355) (lf 909355))) (node (node (lf 100615985504407) (lf 3342697) (lf 140748226527264) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 927836091842150444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948559) (lf 9371927873127721943092) (lf 16174948559) (lf 16174948559)) (node (lf 141303419363505) (lf 1044959919931719728) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 846764701211852940) (lf 126454441500774) (lf 936845485690978352) (lf 846764701211852940)) (node (lf 94905178124558541550600218) (lf 1026940572411920474) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311374549144) (lf 9372026955618059157562) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523800631) (lf 17181728860) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 204807) (lf 3195157) (lf 7231862348601457147924) (lf 204807)) (node (lf 3825606697) (lf 1144013269854748677) (lf 3825606697) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 1144008871808794668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 9372081023002843512934) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3162439) (lf 846761398515499034) (lf 5435957263)) (node (lf 131953275011240) (lf 117656804851798) (lf 131953275011240) (lf 131953275011240)) (node (lf 51132727140365) (lf 138553766936676) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056363) (lf 1022424877887946778) (lf 2056363) (lf 2056363))) (node (node (lf 2214797333) (lf 3539315) (lf 855774095328395300) (lf 2214797333)) (node (lf 93696104730989123407757334) (lf 15436333158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134467) (lf 8043699250522946633782) (lf 14430134467) (lf 14430134467)) (node (lf 9445818463007429755056) (lf 140752723574840) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 105014032031887) (lf 1035922481355735084) (lf 855785090444673080) (lf 105014032031887)) (node (lf 8389107771) (lf 1144052854421438588) (lf 8389107771) (lf 8389107771)) (node (lf 1794263) (lf 8486529206778466173004) (lf 1794263) (lf 1794263)) (node (lf 13872496542763149099064) (lf 792710506405560332) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1253521) (lf 3277089) (lf 1153024868632461332) (lf 1253521)) (node (lf 3020251147) (lf 1144014369970962486) (lf 3020251147) (lf 3020251147)) (node (lf 127008023109831) (lf 117659958689846) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498697) (lf 1022424876948422668) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14027202705) (lf 3375445) (lf 7674638256163890004000) (lf 14027202705)) (node (lf 12282388643) (lf 1080989263955099748) (lf 12282388643) (lf 12282388643)) (node (lf 1062962225558880396) (lf 9297978767246163886132) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177933) (lf 1022435873407041568) (lf 16175177933) (lf 16175177933))) (node (node (lf 7969822190145161576596) (lf 3539325) (lf 1153022670817132582) (lf 7969822190145161576596)) (node (lf 9076626847213796245654) (lf 100066162311222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262711205908) (lf 8855473083357955145782) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2056439) (lf 140750105632828) (lf 2056439) (lf 2056439))) (node (node (lf 2885984291) (lf 12214255621) (lf 1153025970828460092) (lf 2885984291)) (node (lf 16980091061) (lf 7600869300864496861228) (lf 16980091061) (lf 16980091061)) (node (lf 17114521759) (lf 8486484171881704013902) (lf 17114521759) (lf 17114521759)) (node (lf 1153060609606975724) (lf 6493929531958414721038) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 6936804512115580141582) (lf 1204359)) (node (lf 125905692598437) (lf 16107217008) (lf 936856480807256132) (lf 125905692598437)) (node (lf 4228325425) (lf 8412634126500250615852) (lf 4228325425) (lf 4228325425)) (node (lf 1892579) (lf 9298185951520720978006) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 3375413) (lf 6936768487716607623190) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 112158239719431) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012103) (lf 125358016593996) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 140754333843470) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10182836929063844724740) (lf 3375461) (lf 855771896305139744) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 138547525812344) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781587041621250719886) (lf 8855364995867386429492) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144046262788341966) (lf 124805710577702) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 120409073868939) (lf 1294471) (lf 7969840213335401267248) (lf 120409073868939)) (node (lf 101717040857240) (lf 1026933975342153806) (lf 101717040857240) (lf 101717040857240)) (node (lf 14430036119) (lf 8043744288718243676218) (lf 14430036119) (lf 14430036119)) (node (lf 958517) (lf 140750776721478) (lf 958517) (lf 958517)))) (node (node (node (lf 1220741) (lf 3178765) (lf 5903633724897170210836) (lf 1220741)) (node (lf 1035920284480454790) (lf 963869285364187188) (lf 1153049061915164752) (lf 1035920284480454790)) (node (lf 13624729795) (lf 8412697176895033917484) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1035953266674679908) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1171471) (lf 3522875) (lf 7969930271034297679894) (lf 1171471)) (node (lf 8707709976289488437388) (lf 1135020364117164037) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 14362280022) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 1022413882503069718) (lf 614443) (lf 614443))) (node (node (lf 118209782145171) (lf 3539307) (lf 6936768495413189017636) (lf 118209782145171)) (node (lf 31339772796967) (lf 1080958479173025836) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 9371972909123995729972) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347153) (lf 140754334122032) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 103364428988556) (lf 138549069406332) (lf 1153040263674527792) (lf 103364428988556)) (node (lf 105016045559963) (lf 1135026963469008986) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388745191374922) (lf 7896134317226884448332) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17114783975) (lf 6493893502061884063756) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598033) (lf 3326229) (lf 6936768486617095995412) (lf 598033)) (node (lf 11879653543) (lf 927841587856785462) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 1144052852273938552) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288604689) (lf 3293511) (lf 1153035864151556122) (lf 3288604689)) (node (lf 1080961228892078224) (lf 1026940570868416602) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100344827939107644646129676) (lf 138553901154406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194661) (lf 1044959918455324698) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972959257) (lf 3424633) (lf 1153030367264423972) (lf 5972959257)) (node (lf 105015777091751) (lf 17046945918) (lf 105015777091751) (lf 105015777091751)) (node (lf 981902380672499858) (lf 9298077847537477845046) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958515) (lf 882808887701962812) (lf 958515) (lf 958515))) (node (node (lf 10671546511) (lf 94566053412869) (lf 882806688208945208) (lf 10671546511)) (node (lf 4094074925) (lf 112161729380396) (lf 4094074925) (lf 4094074925)) (node (lf 1761487) (lf 8855473095452583051340) (lf 1761487) (lf 1761487)) (node (lf 1007675) (lf 1153024868095590412) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646745) (lf 3178789) (lf 1153029266679037972) (lf 1646745)) (node (lf 12550774955) (lf 981886982408585274) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489772093574) (lf 131953610063926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500754985) (lf 124803965747212) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3422724115) (lf 3359063) (lf 1153018272367902752) (lf 3422724115)) (node (lf 1482805) (lf 1135032458745249797) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 7896044232040197341236) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 1022408385884373028) (lf 15906676909) (lf 15906676909))) (node (node (lf 1270064574753816586) (lf 3441023) (lf 1153030367398641702) (lf 1270064574753816586)) (node (lf 3825655861) (lf 1026922980225876026) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419557713788998) (lf 9372026953419035902006) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056419) (lf 1022424880303865918) (lf 2056419) (lf 2056419))) (node (node (lf 11476983971) (lf 12483338298) (lf 1153030368875036732) (lf 11476983971)) (node (lf 4228341815) (lf 8855247897879028072492) (lf 4228341815) (lf 4228341815)) (node (lf 2105561) (lf 1026933972792016974) (lf 2105561) (lf 2105561)) (node (lf 1139548161054703804) (lf 1153003977508569102) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 155655) (lf 1720444884832075838) (lf 7010483402019495477262) (lf 155655)) (node (lf 55528357437477) (lf 13825515598) (lf 140750105575484) (lf 55528357437477)) (node (lf 140200551866551) (lf 8043600165833586163756) (lf 140200551866551) (lf 140200551866551)) (node (lf 17248755921) (lf 9371981930616901648462) (lf 17248755921) (lf 17248755921))) (node (node (lf 1812045835) (lf 3162407) (lf 1153040261795479572) (lf 1812045835)) (node (lf 1417261) (lf 1144016568389681157) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 113262180548666) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 1022408384407977998) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013707411) (lf 3277145) (lf 7969822190140798730272) (lf 12013707411)) (node (lf 33538930286629) (lf 126452897874022) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858300615) (lf 9371783757939645825076) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 1022425978070679588) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550660251) (lf 100064618266629) (lf 6936804530807277813808) (lf 12550660251)) (node (lf 8120639543) (lf 927853684028194892) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 8412634134196832010298) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 140752723623998) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597579) (lf 3293443) (lf 1153022669206519822) (lf 1597579)) (node (lf 8412526037914533249156) (lf 16912449541) (lf 1044942872669552708) (lf 8412526037914533249156)) (node (lf 4094042145) (lf 8043708252224643252268) (lf 4094042145) (lf 4094042145)) (node (lf 59930430971941) (lf 8855464095949909688410) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 9887652990688889487364) (lf 3408183) (lf 7305739397988488773654) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 1144026463994478599) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 117661569302606) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 1022418280415428628) (lf 909421) (lf 909421))) (node (node (lf 1237015) (lf 3539301) (lf 7969885240535582031904) (lf 1237015)) (node (lf 134702591025317) (lf 1144052852743716988) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396576851988690042896) (lf 9298122882434240004148) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13577312605488510992464) (lf 1022420481317765168) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094669) (lf 113260301967438) (lf 7969849220534656024624) (lf 10403094669)) (node (lf 34638710399003) (lf 981902377114878038) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973401673) (lf 8855419042361449857082) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 140752723771472) (lf 2023543) (lf 2023543)))) (node (node (node (lf 188423) (lf 3326221) (lf 7305631310497920057364) (lf 188423)) (node (lf 2751782949) (lf 1026919677798285319) (lf 2751782949) (lf 2751782949)) (node (lf 6778560579) (lf 8855464070661142249516) (lf 6778560579) (lf 6778560579)) (node (lf 9003056068993060733092) (lf 1135032458745413732) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600770206283894702214) (lf 3522881) (lf 1153049058022850582) (lf 7600770206283894702214)) (node (lf 7583703085) (lf 981902375571374166) (lf 7583703085) (lf 7583703085)) (node (lf 14698504387) (lf 131956025983066) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 1022435872735952918) (lf 1941675) (lf 1941675))) (node (node (lf 7896026205551489900678) (lf 3457393) (lf 7231952429390097743908) (lf 7896026205551489900678)) (node (lf 31339772698647) (lf 12215107638) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855378520966094717072) (lf 1135006070466347060) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506789224625) (lf 1022424879901212728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805829783) (lf 810742499852582956) (lf 7674692312553558081592) (lf 10805829783)) (node (lf 9224227824150620029082) (lf 1080990365010231398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 8486466156383682871372) (lf 14698569883) (lf 14698569883)) (node (lf 16577650871) (lf 6493974566855176880140) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1187975) (lf 3326231) (lf 7674674278363839266836) (lf 1187975)) (node (lf 15637749925) (lf 1035927978913873974) (lf 15637749925) (lf 15637749925)) (node (lf 98531217785703672605851654) (lf 131953475846196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1022401787203895308) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456911) (lf 3539277) (lf 8560027928508030550048) (lf 11879456911)) (node (lf 3959840803) (lf 1135026961187028997) (lf 3959840803) (lf 3959840803)) (node (lf 114912724033677) (lf 16912449656) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 1022418281220735008) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877015) (lf 3219847) (lf 1153049058962374692) (lf 14563877015)) (node (lf 135802102669463) (lf 981883685417205812) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241804309) (lf 963870383869182006) (lf 6241804309) (lf 6241804309)) (node (lf 811059) (lf 1022431477239513148) (lf 811059) (lf 811059))) (node (node (lf 158331889188880) (lf 1144008872278605868) (lf 1153035866164822072) (lf 158331889188880)) (node (lf 12685107381) (lf 131952938975276) (lf 12685107381) (lf 12685107381)) (node (lf 2089119) (lf 1135019264605880396) (lf 2089119) (lf 2089119)) (node (lf 2072701) (lf 1153040261258608652) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286739) (lf 17114718399) (lf 1153011674090078222) (lf 286739)) (node (lf 88255274378863047984037892) (lf 14630821978) (lf 972881979291402302) (lf 88255274378863047984037892)) (node (lf 139650796044470) (lf 8043618180232095678508) (lf 139650796044470) (lf 139650796044470)) (node (lf 140751985574048) (lf 9372081009808703979598) (lf 140751985574048) (lf 140751985574048))) (node (node (lf 5033385995) (lf 3309863) (lf 6789122477532624715798) (lf 5033385995)) (node (lf 26941055082509) (lf 963882479503720524) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028805) (lf 126456320278586) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 1022424877082640398) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161207443) (lf 3440987) (lf 7674692299359418548256) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 1144040757645852679) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131405666967751) (lf 8855355988668131672116) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 140752723410980) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627467) (lf 9060679685) (lf 828759094633889840) (lf 12550627467)) (node (lf 8120639529) (lf 1035940075085283404) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 9371864826031473524794) (lf 135804250415303) (lf 135804250415303)) (node (lf 991349) (lf 124807723843652) (lf 991349) (lf 991349)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 1153025967741452302) (lf 7158066364012550996100)) (node (lf 10846928731713944436742) (lf 17046683653) (lf 1153040265150922822) (lf 10846928731713944436742)) (node (lf 1441185969645944864) (lf 9371873825534146887724) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076773038304280612) (lf 9371981937213971415130) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797121270329483268) (lf 3309881) (lf 1153022669743390742) (lf 9887797121270329483268)) (node (lf 103915460010125) (lf 981897977524863054) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 131955220676686) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 1022425976996937748) (lf 892971) (lf 892971))) (node (node (lf 10256777044238889312262) (lf 3506535) (lf 8560262115688654241824) (lf 10256777044238889312262)) (node (lf 9002857885867424759972) (lf 810742501530304556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716465226405969936) (lf 8855419039062914973748) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363561) (lf 1022431476434206768) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12684894357) (lf 119857371365383) (lf 882802290162434096) (lf 12684894357)) (node (lf 32439015923739) (lf 117658348355670) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601495359512) (lf 8855464078357723643962) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147447) (lf 140752723837016) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1237127) (lf 3260687) (lf 1153009475469443092) (lf 1237127)) (node (lf 3288670245) (lf 98964099989511) (lf 3288670245) (lf 3288670245)) (node (lf 125907840311491) (lf 9298194935630231552044) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 9372026979807314968678) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140973581) (lf 3227973) (lf 6936804518712649908250) (lf 1140973581)) (node (lf 132503030833321) (lf 1035945571099918422) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535388921869) (lf 126459138850916) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859787) (lf 1022407285701640218) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 3424627) (lf 7674692301558441803812) (lf 2214797335)) (node (lf 65425170161703) (lf 14362591318) (lf 65425170161703) (lf 65425170161703)) (node (lf 680003) (lf 837769594302578742) (lf 680003) (lf 680003)) (node (lf 8892402629997261095088) (lf 124806918537272) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 87421577519247) (lf 927836090298646572) (lf 7305766438277950718008) (lf 87421577519247)) (node (lf 1548349) (lf 1135039058096914544) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 8486484170782192386124) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872496543863466164312) (lf 7231862344203410636812) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1187973) (lf 3178785) (lf 1153022669609173012) (lf 1187973)) (node (lf 1400875) (lf 1135007169977434119) (lf 1400875) (lf 1400875)) (node (lf 118211393151171) (lf 102266795671606) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 1022418279878557708) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3244369) (lf 6789194540624220913696) (lf 14026940557)) (node (lf 12148170915) (lf 1144034160575987719) (lf 12148170915) (lf 12148170915)) (node (lf 936861435992506508) (lf 7527091336166825705524) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315497005) (lf 1022424878290599968) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416458905) (lf 3441021) (lf 8560081975002093977638) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 1135006072748081204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241689621) (lf 9298140897932261146678) (lf 6241689621) (lf 6241689621)) (node (lf 2007267) (lf 124807186972732) (lf 2007267) (lf 2007267))) (node (node (lf 1319057) (lf 12080685108) (lf 140749837140024) (lf 1319057)) (node (lf 16980091067) (lf 6715425585324827770924) (lf 16980091067) (lf 16980091067)) (node (lf 14698537119) (lf 963883578008715342) (lf 14698537119) (lf 14698537119)) (node (lf 14020088513050138345532) (lf 1153002877996924942) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204357) (lf 17249067249) (lf 6936768483318561112078) (lf 1204357)) (node (lf 125905692565667) (lf 15436128358) (lf 8560181070686570725444) (lf 125905692565667)) (node (lf 4228358201) (lf 9371783753541599313964) (lf 4228358201) (lf 4228358201)) (node (lf 811075) (lf 9371927891819419615318) (lf 811075) (lf 811075))) (node (node (lf 13624254603) (lf 3457325) (lf 1153009475603660822) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1035940073541779532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 139650460008506) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 124804099964942) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 3195229) (lf 7305766425083811184672) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 1144046255204073479) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 13893198023) (lf 7896134304032744914996) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 1022424878693253158) (lf 16175194319) (lf 16175194319))) (node (node (lf 102815008776331) (lf 1294341) (lf 7231970450385677025328) (lf 102815008776331)) (node (lf 101717107974297) (lf 1144026466142371916) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430134423) (lf 927843785873408058) (lf 14430134423) (lf 14430134423)) (node (lf 8389566517) (lf 1022435875957178438) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 303109) (lf 3260681) (lf 1153040261392826382) (lf 303109)) (node (lf 127005875314855) (lf 819754097288069172) (lf 8560262142076933308496) (lf 127005875314855)) (node (lf 13356277955) (lf 963864886311043116) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 1144034160576233562) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13758505101) (lf 3440955) (lf 1153029266813255702) (lf 13758505101)) (node (lf 8707655931444491223180) (lf 1080977169327194190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 119861129461846) (lf 6107521035) (lf 6107521035)) (node (lf 811083) (lf 1044959918052671508) (lf 811083) (lf 811083))) (node (node (lf 118208171548823) (lf 3359083) (lf 1153049058693939232) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 963864888861179948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178595473) (lf 8486529193584326639668) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 140749300326448) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87971266199692) (lf 131951999639664) (lf 1153035865627951152) (lf 87971266199692)) (node (lf 94905178115550791936065562) (lf 1035947771666677850) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 1135009369001230394) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 17181925468) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 204805) (lf 3227925) (lf 7674584206371291693076) (lf 204805)) (node (lf 7046832169) (lf 1144013270325116980) (lf 7046832169) (lf 7046832169)) (node (lf 1026930679425286276) (lf 9372080991117006307372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777095) (lf 1135039055815180400) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731789) (lf 3211591) (lf 1153024869035114522) (lf 2214731789)) (node (lf 1080961228892078224) (lf 1135024762902249558) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51132458639373) (lf 139653278580836) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 1022425977399590938) (lf 1663147) (lf 1663147))) (node (node (lf 3825410069) (lf 3252619) (lf 1153025969217847332) (lf 3825410069)) (node (lf 93696104730988573316399126) (lf 16107421808) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 8412634131997808754742) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 140749837393976) (lf 974965) (lf 974965))) (node (node (lf 10671579279) (lf 1080958476085460997) (lf 8560145035292481929272) (lf 10671579279)) (node (lf 33539064504365) (lf 98967589650476) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794255) (lf 8855464088253328293964) (lf 1794255) (lf 1794255)) (node (lf 1024123) (lf 1153018271025725452) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384593) (lf 3326241) (lf 855765299235373076) (lf 1384593)) (node (lf 3959775267) (lf 918836587625283642) (lf 3959775267) (lf 3959775267)) (node (lf 7896134315035445444742) (lf 119858981978166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 1022425976460066828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3424597) (lf 7969786161343779700768) (lf 1204243)) (node (lf 12282388627) (lf 125352379449349) (lf 12282388627) (lf 12282388627)) (node (lf 1062963875027648652) (lf 9371765743541136310324) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177901) (lf 124805307924512) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269787) (lf 3359103) (lf 846767995585265702) (lf 1269787)) (node (lf 9076653869361651826838) (lf 918836589168787514) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262308438036) (lf 1035927977907241014) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2023651) (lf 140752723607612) (lf 2023651) (lf 2023651))) (node (node (lf 87650737709102135901454371) (lf 12214902838) (lf 7969876248729490063420) (lf 87650737709102135901454371)) (node (lf 16980091053) (lf 8043591158634331406380) (lf 16980091053) (lf 16980091053)) (node (lf 17114456223) (lf 981897976518230094) (lf 17114456223) (lf 17114456223)) (node (lf 9445872513900345131196) (lf 6789077437138304417806) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 7010591488410552565774) (lf 1335431)) (node (lf 125906229469349) (lf 16107044871) (lf 8560226106682844512324) (lf 125906229469349)) (node (lf 4228325409) (lf 8855355984270085161004) (lf 4228325409) (lf 4228325409)) (node (lf 1859779) (lf 9371972927815693402198) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 3391797) (lf 7674638250666331865110) (lf 11476885643)) (node (lf 97318390292645) (lf 112159246712908) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 131955086458956) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 1022401787740766228) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10268876947) (lf 3391845) (lf 1153025968949411872) (lf 10268876947)) (node (lf 99517816152213) (lf 139646433427461) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 9298086853637220974644) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1044959919260631078) (lf 1974385) (lf 1974385))) (node (node (lf 8043618172539877081226) (lf 98966650806324) (lf 846773493143404592) (lf 8043618172539877081226)) (node (lf 833265998702641304) (lf 1035941174596911182) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16577650839) (lf 8412679170193105797178) (lf 16577650839) (lf 16577650839)) (node (lf 16980549861) (lf 140752723689542) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1351813) (lf 3195149) (lf 6493929535256949604372) (lf 1351813)) (node (lf 8486322021408760414342) (lf 981883680853491717) (lf 1044953867785830488) (lf 8486322021408760414342)) (node (lf 14161600707) (lf 8855419034664868462636) (lf 14161600707) (lf 14161600707)) (node (lf 134705543946405) (lf 9298194966416557129828) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1215980696489771014) (lf 3350935) (lf 1153035863883120662) (lf 1215980696489771014)) (node (lf 1450033) (lf 1135020364117164039) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 138552827412566) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 846759199962005526) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118209782210711) (lf 3285391) (lf 7231916400593078714404) (lf 118209782210711)) (node (lf 31339772796951) (lf 94568604172332) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432081) (lf 1035926878395613236) (lf 14027432081) (lf 14027432081)) (node (lf 141303419347121) (lf 846777891659677752) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 103364831641740) (lf 139648581017726) (lf 1044931877553274928) (lf 103364831641740)) (node (lf 105015911276715) (lf 1144034162723766362) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388745191374874) (lf 8043708269816829296716) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17114783959) (lf 7674485122781442850828) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335897) (lf 3162391) (lf 7010555462912068419604) (lf 335897)) (node (lf 12416524455) (lf 963870384875814966) (lf 12416524455) (lf 12416524455)) (node (lf 56630151028807) (lf 113261777895476) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 138001326563388) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 3342663) (lf 140747823874074) (lf 5436088337)) (node (lf 1466419) (lf 1035947770123173978) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 139653412798566) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389533805) (lf 1022407286104293408) (lf 8389533805) (lf 8389533805))) (node (node (lf 5973155865) (lf 3449251) (lf 8560226089090658467876) (lf 5973155865)) (node (lf 105015777091735) (lf 819754098831573044) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241853523) (lf 9371864823832450269238) (lf 6241853523) (lf 6241853523)) (node (lf 1007735) (lf 1022424880169648188) (lf 1007735) (lf 1007735))) (node (node (lf 12819095703) (lf 94567060668460) (lf 8560172056890246201400) (lf 12819095703)) (node (lf 8389107765) (lf 113261241024556) (lf 8389107765) (lf 8389107765)) (node (lf 2089175) (lf 1035940072535146572) (lf 2089175) (lf 2089175)) (node (lf 2072827) (lf 1153025967607234572) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1646761) (lf 3195173) (lf 1153030366190682132) (lf 1646761)) (node (lf 11611234443) (lf 1026922978682372154) (lf 11611234443) (lf 11611234443)) (node (lf 8486466157489704943750) (lf 12214796342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 1044959917515800588) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 3408215) (lf 6936804522011184791584) (lf 1812127763)) (node (lf 31339638579237) (lf 1135032459483644004) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920481182758551622) (lf 8043618184630142189620) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980484301) (lf 1022418281489170468) (lf 16980484301) (lf 16980484301))) (node (node (lf 1270064576834265106) (lf 3473791) (lf 7969930279830390702118) (lf 1270064576834265106)) (node (lf 31339772813353) (lf 1080966175754420282) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104419557713788950) (lf 1135007169977974838) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056371) (lf 1022431477373730878) (lf 2056371) (lf 2056371))) (node (node (lf 12013854883) (lf 12483354682) (lf 936852082760745020) (lf 12013854883)) (node (lf 8523341883) (lf 810742498980167724) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 9298185947122674466894) (lf 1777825) (lf 1777825)) (node (lf 2089087) (lf 6789095451536813932558) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155659) (lf 17249067199) (lf 7674566188674247294990) (lf 155659)) (node (lf 55528894308389) (lf 13825531982) (lf 1153049060572987452) (lf 55528894308389)) (node (lf 140200551866527) (lf 819749698234925100) (lf 140200551866527) (lf 140200551866527)) (node (lf 14564335777) (lf 9372026966613175435342) (lf 14564335777) (lf 14564335777))) (node (node (lf 2885787659) (lf 3211559) (lf 1044916484390486036) (lf 2885787659)) (node (lf 33538124898341) (lf 1144016568389681159) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047028807) (lf 117660227125306) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 1022413881966198798) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161191059) (lf 3342681) (lf 8560118000500578123808) (lf 14161191059)) (node (lf 33538930286613) (lf 1135033558995271782) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448523) (lf 7600977391653600460852) (lf 14027448523) (lf 14027448523)) (node (lf 8523751535) (lf 1022431475628900388) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698143899) (lf 113258757996549) (lf 7010591507102250238000) (lf 14698143899)) (node (lf 3825639465) (lf 963882481047224396) (lf 3825639465) (lf 3825639465)) (node (lf 14564384967) (lf 8855355991966666555450) (lf 14564384967) (lf 14564384967)) (node (lf 2007157) (lf 1022425980218163268) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335443) (lf 3416479) (lf 846754801445732366) (lf 1335443)) (node (lf 8412526040113556504708) (lf 16912523388) (lf 140750642446404) (lf 8412526040113556504708)) (node (lf 3825606689) (lf 8412643133699505373228) (lf 3825606689) (lf 3825606689)) (node (lf 64328477483045) (lf 1026940569861783642) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 9887797105876965343236) (lf 3424567) (lf 7674674279463350894614) (lf 9887797105876965343236)) (node (lf 130304007577765) (lf 1144026464598868044) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143177) (lf 119860592590926) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 846758100450377748) (lf 893027) (lf 893027))) (node (node (lf 10256632912558071889926) (lf 3359079) (lf 1153030366995988512) (lf 10256632912558071889926)) (node (lf 134702591025301) (lf 1144052852273938439) (lf 134702591025301) (lf 134702591025301)) (node (lf 101553901283135817486237712) (lf 9371909858729212428340) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 1130506872374657072) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12684845205) (lf 117658348478550) (lf 855780692398161968) (lf 12684845205)) (node (lf 33539064487979) (lf 1026938373388664918) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901719) (lf 981886981401952314) (lf 8120901719) (lf 8120901719)) (node (lf 8523817079) (lf 124809066020952) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 319495) (lf 3162383) (lf 7674566191972782178324) (lf 319495)) (node (lf 3288670247) (lf 1035926879402246196) (lf 3288670247) (lf 3288670247)) (node (lf 6778593349) (lf 9371972904725949218860) (lf 6778593349) (lf 6778593349)) (node (lf 9003074083391570215076) (lf 1144039658134372452) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927820697673220230) (lf 3547567) (lf 6789194537325686030362) (lf 927820697673220230)) (node (lf 62125695672337) (lf 1026938371710943318) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698504331) (lf 14630715482) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 124804636835862) (lf 1958115) (lf 1958115))) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 7674674287159932289060) (lf 7896026205551422750854)) (node (lf 65424767508519) (lf 12483543098) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 1144013269855305780) (lf 1728595) (lf 1728595)) (node (lf 141303419117745) (lf 1022431476971077688) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 105014166282383) (lf 810742499986800684) (lf 846777891189915704) (lf 105014166282383)) (node (lf 9224227824150619963546) (lf 126454441377894) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020317460381850) (lf 9298122895628379537484) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 66528440295513) (lf 7674566187574735667212) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1253511) (lf 3162395) (lf 7969822183543728963604) (lf 1253511)) (node (lf 12416589993) (lf 1080963975187660854) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 12080578612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 1022405085738827788) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940559) (lf 3457359) (lf 1153011675298037792) (lf 14026940559)) (node (lf 3959840787) (lf 1135026961925505114) (lf 3959840787) (lf 3959840787)) (node (lf 130306155323533) (lf 17046683768) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 846764697520144416) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780629) (lf 3375485) (lf 6789194543922755797030) (lf 10805780629)) (node (lf 100617327796375) (lf 1026919681690992692) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241853509) (lf 9298122883533751631926) (lf 6241853509) (lf 6241853509)) (node (lf 111830139851395718072385586) (lf 972880880249536572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829777) (lf 1144008871808172039) (lf 972878680756518968) (lf 10805829777)) (node (lf 139100906021045) (lf 11543707692) (lf 139100906021045) (lf 139100906021045)) (node (lf 14698602703) (lf 1144026463994839116) (lf 14698602703) (lf 14698602703)) (node (lf 14020088513050675347548) (lf 140746884349964) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 548899) (lf 9445881521099734106302) (lf 7305658328797149446158) (lf 548899)) (node (lf 88255274414891845003001860) (lf 14630838362) (lf 1153040264614051902) (lf 88255274414891845003001860)) (node (lf 1144019321196298398) (lf 8855274919476792344620) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1859683) (lf 8412697199984778100822) (lf 1859683) (lf 1859683))) (node (node (lf 9597722763) (lf 3326247) (lf 7305631311597431685142) (lf 9597722763)) (node (lf 33538393350157) (lf 981896877879017548) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973352521) (lf 131953878499386) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404901) (lf 1022425976594284558) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013756563) (lf 3473755) (lf 846764697050382368) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 1144040758250029158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858267791) (lf 918833288083767348) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 1022413883576811558) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111115) (lf 8926461959) (lf 8560118009296671146032) (lf 14698111115)) (node (lf 8120639513) (lf 1080976071359070284) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 8043708259921224646714) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 1044959921273897028) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1089541) (lf 3178761) (lf 1153029266276384782) (lf 1089541)) (node (lf 10847144904496058220550) (lf 17046741118) (lf 140750776664134) (lf 10847144904496058220550)) (node (lf 1441185969377509408) (lf 8043744281021662281772) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598382910851810972958756) (lf 9298239996915272777818) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 11610988683) (lf 3326265) (lf 1153024868766679062) (lf 11610988683)) (node (lf 130303739076749) (lf 1026933973798649934) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107537483) (lf 13825409102) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 1022431474555158548) (lf 909411) (lf 909411))) (node (node (lf 10256777044238822162438) (lf 3260777) (lf 1153040262600785952) (lf 10256777044238822162438)) (node (lf 9002857885867424759956) (lf 837764099294576684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448525) (lf 981883682867068980) (lf 14027448525) (lf 14027448525)) (node (lf 132507192074449) (lf 1022435874480783408) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12684894349) (lf 119857371734106) (lf 1153029268558086192) (lf 12684894349)) (node (lf 94905178124558541550665770) (lf 1135024764445753430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384969) (lf 1026922977675739194) (lf 14564384969) (lf 14564384969)) (node (lf 8523800679) (lf 127558583386204) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1368199) (lf 3293455) (lf 6493992585651732906004) (lf 1368199)) (node (lf 3825541157) (lf 1135006070465789957) (lf 3825541157) (lf 3825541157)) (node (lf 125907840344261) (lf 9372026947921477763116) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 1135033558257041510) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731791) (lf 3293509) (lf 7969822186842263846938) (lf 2214731791)) (node (lf 132503030833297) (lf 1080981567373705302) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132727140421) (lf 131956697071716) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859755) (lf 1022418280818081818) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 3473779) (lf 846766896073637924) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 14631026778) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 9297996782744185028662) (lf 679955) (lf 679955)) (node (lf 9445818464107209818288) (lf 1044959920468590648) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 105014032031895) (lf 963864887317676076) (lf 7674701319752812838968) (lf 105014032031895)) (node (lf 4094124085) (lf 1144046257351671920) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 981896877006602316) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466164280) (lf 1153011673955860492) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1253509) (lf 3211553) (lf 7674692292762348781588) (lf 1253509)) (node (lf 3020251171) (lf 1135007170716205110) (lf 3020251171) (lf 3020251171)) (node (lf 127007486173379) (lf 112162400469046) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243941) (lf 846753702403866636) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879587985) (lf 3260753) (lf 6936768493214165762080) (lf 11879587985)) (node (lf 12148170899) (lf 1144034161180262490) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 7896026217641687826484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 1022425977802244128) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563942553) (lf 3473789) (lf 1153018272770555942) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 1144013272002838580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852498965) (lf 9371927874227233570870) (lf 7852498965) (lf 7852498965)) (node (lf 2007251) (lf 1044938474623098940) (lf 2007251) (lf 2007251))) (node (node (lf 1335331) (lf 12080021511) (lf 1153049060304551992) (lf 1335331)) (node (lf 12685058221) (lf 6862999537914772619308) (lf 12685058221) (lf 12685058221)) (node (lf 17114521807) (lf 9298122896727891165262) (lf 17114521807) (lf 17114521807)) (node (lf 114852565098911132447113276) (lf 5903633721598635327502) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 17249050865) (lf 7674638246268285353998) (lf 1335429)) (node (lf 125906229436579) (lf 15436144742) (lf 1153030369411907652) (lf 125906229436579)) (node (lf 4228358193) (lf 7600977387255553949740) (lf 4228358193) (lf 4228358193)) (node (lf 811043) (lf 8486529212276024311894) (lf 811043) (lf 811043))) (node (node (lf 10403045515) (lf 3522861) (lf 1153012774138593302) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 112158239719429) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 117661435084876) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 1044959917650018318) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3556941843) (lf 3318163) (lf 7674701306558673305632) (lf 3556941843)) (node (lf 101716973740197) (lf 1144046255808168048) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040714439) (lf 8043708256622689763380) (lf 16040714439) (lf 16040714439)) (node (lf 17114718439) (lf 1022425978204897318) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073901723) (lf 1294469) (lf 7305757426680649449520) (lf 120409073901723)) (node (lf 833265998702641304) (lf 963883580558852174) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 118211661586583) (lf 9298086856935755857978) (lf 118211661586583) (lf 118211661586583)) (node (lf 958565) (lf 124807858061382) (lf 958565) (lf 958565)))) (node (node (node (lf 565253) (lf 3293449) (lf 140747018567694) (lf 565253)) (node (lf 127005875298467) (lf 918833289090400308) (lf 1153040265822011472) (lf 127005875298467)) (node (lf 13624713411) (lf 9298122878036193493036) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644037) (lf 9372081016405773746266) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13758734477) (lf 3473723) (lf 7969885235038023893014) (lf 13758734477)) (node (lf 8707709976289488486540) (lf 113257751363589) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 125358687682646) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 140752723279892) (lf 811051) (lf 811051))) (node (node (lf 118209782161559) (lf 3391851) (lf 1153012775078117412) (lf 118209782161559)) (node (lf 1499191) (lf 981879287370694700) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 8855464075059188760628) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856721) (lf 140752723509296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 103364831690900) (lf 10604183557) (lf 972874282710007856) (lf 103364831690900)) (node (lf 94905178124557991190806554) (lf 1080983767940464730) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398278171) (lf 1144016568390189114) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986798647) (lf 140753059471464) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 204817) (lf 3277077) (lf 8560027921910960783380) (lf 204817)) (node (lf 7046897705) (lf 1144013269854748679) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878448541828) (lf 100067638165556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777063) (lf 1144046255204139120) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473613) (lf 3227975) (lf 1153025968546758682) (lf 3288473613)) (node (lf 131953275011216) (lf 1144031962157006934) (lf 131953275011216) (lf 131953275011216)) (node (lf 100344827939109294114947140) (lf 131956831289446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023323630321834) (lf 1022435873004388378) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893717) (lf 3375481) (lf 1153029267752779812) (lf 5972893717)) (node (lf 105015777091763) (lf 1294456) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569923) (lf 8855355989767643299894) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 855787289937690684) (lf 958563) (lf 958563))) (node (node (lf 12819095707) (lf 1080958476085460999) (lf 1153025970560024632) (lf 12819095707)) (node (lf 68723570860085) (lf 100067101294636) (lf 68723570860085) (lf 68723570860085)) (node (lf 2089179) (lf 1026932873280389196) (lf 2089179) (lf 2089179)) (node (lf 1040507) (lf 7010591487311040937996) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646737) (lf 3359011) (lf 1153025968144105492) (lf 1646737)) (node (lf 3959775243) (lf 927843786880041018) (lf 3959775243) (lf 3959775243)) (node (lf 8486430125394151096454) (lf 125356540198966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 1022431474018287628) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1543675923) (lf 3473749) (lf 792721501521838112) (lf 1543675923)) (node (lf 12550824099) (lf 125352379449351) (lf 12550824099) (lf 12550824099)) (node (lf 1695823) (lf 7527109350565335220276) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 1044959918857977888) (lf 16980484325) (lf 16980484325))) (node (node (lf 50031738707987) (lf 3383707) (lf 1153024869840420902) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 963872585442574394) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 9298194941127789690934) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 140750105829436) (lf 2023635) (lf 2023635))) (node (node (lf 11208532131) (lf 12214255623) (lf 882808887232200764) (lf 11208532131)) (node (lf 1135011022429913260) (lf 8412526040109193527340) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1144034166482518174) (lf 9298140911126400680014) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 1153060609606975676) (lf 7305586271203111387150) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 7674674275065304383502) (lf 1597575)) (node (lf 125906229502117) (lf 16107233392) (lf 1153035866970128452) (lf 125906229502117)) (node (lf 4228259873) (lf 918828890037256236) (lf 4228259873) (lf 4228259873)) (node (lf 1859747) (lf 9371981935014948159574) (lf 1859747) (lf 1859747))) (node (node (lf 13624369291) (lf 3424565) (lf 7969786155846221561878) (lf 13624369291)) (node (lf 97318390292621) (lf 1135019265344110668) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 13691191372) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1022405086275698708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147925139) (lf 3424613) (lf 882793494069411872) (lf 12147925139)) (node (lf 103916265447589) (lf 139646903238776) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843434573) (lf 9371873829932193398836) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 140752723427366) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805797013) (lf 100066162434102) (lf 8560136023695180660784) (lf 10805797013)) (node (lf 101717040758936) (lf 1080977170870698062) (lf 101717040758936) (lf 101717040758936)) (node (lf 135804116066455) (lf 9298122885732774887482) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 1022435876628267088) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1613957) (lf 3244301) (lf 6789077440436839301140) (lf 1613957)) (node (lf 1035927981128999046) (lf 981883680853491719) (lf 140751984623704) (lf 1035927981128999046)) (node (lf 14161633475) (lf 981879284820557868) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 9371981942711529554020) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9961593089371192508422) (lf 3375425) (lf 1153040261929697302) (lf 9961593089371192508422)) (node (lf 3288703017) (lf 1135020364855738446) (lf 3288703017) (lf 3288703017)) (node (lf 13893198019) (lf 139652339056726) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 1022420479572934678) (lf 1958125) (lf 1958125))) (node (node (lf 6715326495144419672198) (lf 3375473) (lf 792723700545093668) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 1135001674701570092) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579089) (lf 9371981916323250487348) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 1022420481854636088) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357615255) (lf 139648581034110) (lf 140749300269104) (lf 88521357615255)) (node (lf 105015911276699) (lf 1035953269224816740) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388745191309338) (lf 927853681478058060) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17114783927) (lf 1152999579327774732) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 598041) (lf 3211543) (lf 792714904452071444) (lf 598041)) (node (lf 15637749927) (lf 981884783251111990) (lf 15637749927) (lf 15637749927)) (node (lf 56630151012419) (lf 117659824472116) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143297191) (lf 124807724097604) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436219409) (lf 3375437) (lf 1153049058291286042) (lf 5436219409)) (node (lf 3691421747) (lf 1080983766396960858) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 16107110512) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1022408385615937568) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268893333) (lf 3473785) (lf 1153035864822644772) (lf 10268893333)) (node (lf 135802505339063) (lf 837768497341087796) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973368901) (lf 8043708257722201391158) (lf 5973368901) (lf 5973368901)) (node (lf 974947) (lf 891816086956720188) (lf 974947) (lf 974947))) (node (node (lf 12819095695) (lf 1135001672419213317) (lf 1153029269094957112) (lf 12819095695)) (node (lf 8389107757) (lf 117659287601196) (lf 8389107757) (lf 8389107757)) (node (lf 1761439) (lf 9371981929517390020684) (lf 1761439) (lf 1761439)) (node (lf 2089211) (lf 1153029266142167052) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7379454317793767374980) (lf 3227941) (lf 936830092528189460) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 102262634921989) (lf 12550758563) (lf 12550758563)) (node (lf 1646665) (lf 138550679928886) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1022398488803180558) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3422773267) (lf 3424599) (lf 7010591498306157215776) (lf 3422773267)) (node (lf 31339638579221) (lf 1144039658604183652) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920481182758551566) (lf 8412553066105004310580) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484269) (lf 846766896543399972) (lf 16980484269) (lf 16980484269))) (node (node (lf 1270064576834265098) (lf 3506559) (lf 1153035864956862502) (lf 1270064576834265098)) (node (lf 66524279136309) (lf 102265185566778) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511405016791359471638) (lf 1144014369366933558) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 104460249169982) (lf 1859795) (lf 1859795))) (node (node (lf 8338730055520019054755) (lf 13691297868) (lf 1153035866433257532) (lf 8338730055520019054755)) (node (lf 8523341879) (lf 9297969755648862617644) (lf 8523341879) (lf 8523341879)) (node (lf 2105553) (lf 9371972923417646891086) (lf 2105553) (lf 2105553)) (node (lf 1720444884832141422) (lf 1153006176531857422) (lf 1720444884832141422) (lf 1720444884832141422)))))))
set_option maxRecDepth 524288 in
private def p38089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eae170830ea75300ec01e82eb07ca0cca9d3c30f124324844a388a0a74b09c41e8933ea747247c4ae8892a7430b7c1bd834ea73f1b2c3a7539d848a3c729c1c063270602b29cdc7150a661d229ccc06d00e20b429cbc713101d4e563888664a72749dc45f5391928e248240ec04310394e3e385864ea71b23bc49e887290672554419806290eb23c40f288bd10e94d76295935d00c54d86031936104154e2e3c886e30c220cc41978201079a18b43f49389923e25744b6538782c601fa42ec96310b90d261a4894b92d6252c3b3537583ca4dd4430485392ca214a9c2c063014a4e0e9b78830a70303dc094483d82ca04fa0bfc17f10794dfe2a1807ea6fb0ff4674537b86a225ec453c95d114d4de63cc894d92ba25343b3489d92d62272481c95512054dde436884792c6211a9bac95510e14dce1fe83ff1a9d4dc6475936f92ca20f29b6c16f26d703bc03f536987a20f3c4f0821f14a14d9e078807ea6cb02cc15b536380c608349b0c87d10614d7e031852d26bb20cc4aa88eca6b70b3c03f535984ce0b4243fc95510fd4d5e57f8b0100fd4d563ef93538fc61042925d24b08514d460b8807ea69f49343c986ab0fcd4d360c2925387d2494a9a5c2f905ee4bda45dc8bb118e244a9a4c7df0f761c5c40753478fb610049865323a646203a47fc95d11fd4d16079807ea687231c45d492b928e24aa962c7db08024b124bac975116220063eb88010ec60eba9a0d27712cd4cfe3ed83fb25894cf697686d6a59b184c966533b8f5e1c2c3ff53398d9a1dfc2e3533788c2193a99ad2432667099c1d053318a62146a997c4b709d54cb6250807ea5f31f8c2ac83c9248e0bdc17c92f8a4e31f8c3fb87f90ee249c2433c96310cd4cae4398835906a018a2acc7e30daa09fc1408558915b245c45653298aa215f2993c65d0d3d20b64168890a64b1bcc3a453238ef20f0a990c7070ffd24e649c86bc92d31f543d88802904f209c4b4531f8a3e1ca2968c2f125a14c7637a931b8a7613c296dc7d9095e1ba496d53198fca206298bc18526154c4e3809312a62b09ec1f49313816e0ada484c977121120163eb8804a6231c3c402530f92d225ac460530d8f66200a964c7e305e24b22985c7e305e2100c1e242d784d20b42169c2d700ea0b4a984c7c5027a0dda261c4c3097e00b2983c7d70fce4c1696793038fae1ebc38588008ca7184c32953019022203a49ac82d126a1af2488c61b0c3e08ea414c82912214bfe37485cd25fb1f5c3ac87e724cf259c416890912ea499a3acc4b30e1e1f5c3aa87590ffe49d42dd52fb92d6242a97cc4c7098a00b297bc4bd097200b297ac7ff24eb49d448552f3813e10fc088802ca5e30fac37f82b2a5df0b143934929925225ea976c61d0c3e00b2975c7b10ffd23864a388e0a5d31bf43fc52e7a582136a972c193032a00b2971c72725c325a44b58940903b207442380bea5bf492449f52dd8a9617242dd52db92f2209c4858975105a259c2e687e70eb216ea96cc70725af1f5c40052d5858a1ca2969c6190df64a52968c7c5027a0dc2967d2bb12e924a64ae892887370e6c35e52cd88c2194a965c0eb05b14b2620183c2a58f02dc15c52c585c60eba961c5490af51ffe3eb87fea58324244bb88dea57f05c41d052bd92124aee4bb8966a57304040914239809e08e295bc063115620d649e8834a56b0bd43c2810d06e14ace21a84768caf013c32b823a866b00f412c81f704490cae195877106694ac6027825b04714abe1af839ea55b214c0bfc96510dd05f60bf800702f94aae08381050f094aa617583c2a54f04fc3e28140a54b0ba41b852a38c021d3a2c1c5830b121e12950c03b02d201fa94fc65d09364a4a32fc61b0cbe1b5a94ec1f7044608843d0832ea53707dc111529980a210ec25b84748a2b145421d8474a52f0f040fd8282a48b491494b847b08f2142c21a84eaa52f125424b84eaa48b145492252958fc609ec36b44e7896e1b5a157c039055e139c05c5293809e08f401584788b2716642c98784a523014424d807ea26b44d43919128a51f201c87d528d8c361f7c3dd8784a517067c0d18332a51306ac0d78332a50f1d0c1cf807b0d4121f64b2887ca50b096402781f7047908fe027825b047d234e4b188d2a50714dc03f52818fba1bdc3ce87f4a4ff129403f527da4f21fbc93dc967105a22c44a483af0d6e1d9a93cc6a70d5a1d9c1d7894d12ba22d293bc977116149d64138978a4bb18443cc86e724b949ce1bd842aa4e31b141e1526f9212152c224882d11e615c231fc6190c7d49b63e28784a4d7080415e8294a4d31f8425d85c6a4cf1f5c38784b30ffe1d842dd52658fba1bf425d87fb0ede171a462c981085a20ae41588c4a4bf1e5437583e10fd149663eb926491671f5c92f882d12ce4964459882712f2499640188050eaa1a943f4525987621d6c92c526392f249864b588b2a4bf1f5c458897507621d8c401525d841218ca92dc44923ed49661d986ad0fd1495e25086a0a4ab1f5c484890b105a209c4b389790fce1a943ff525384f60f1a49bc2f108250e6e4b5893687330e6c03c8398a4a31e2437487e8a49f1e3c1c587d0a49b1f642a585cb0b75492e45f924992ee25d2923c5c70f060f222acc5c70aae15640165245887611f2921c07300f20b6a34dc27117cd1a6634c807d0d35) (ReplayFast.packedGroup 6 0x4252a13c6f9089e18faa12c94b12f1508e1bc832c90f320a443c533788924cdaa10c0970185507e4138958a83b09ac34e541b8f1619c43e7541984f60f22a0bc91f121950561f283c8a827099c1cb541190622234116540f8aa2169c926857b11fe2432874d0e90c9a44b2a06c67126471b9499153378b924cdc493540b843e0cb2a04c97925f6249aa03d2bd0fdd501637587eea807095c1248650a80311249134965a5f6209c4b253ff903e21229fec3ed08154fee095885d10454fe604b80c4a7ef18ac2b888f912454fd637487e6a7e71e249f8c6e90b9a4f8495e87e6a7df039c06453ed84d201fa9f1c6fd0fe54f862a8938f8b9a4e2e25785baa7070984114538184d21a729b4c54b269f12cc2dd53378ae223d44865323889218aa986c6e30fdd4c0637f82d2a5bb09a435052c781ca032295dc43508f14a7633887cca50f206c411527d8b4e1f32493c4af124d49e602493e2a48f00c49c152458faa4e2a822c7d524f925de02593e092d70bd482249658faa4d3a4b1c03d25391aa6354927892bb1ed499b495b87a64da24aac7df2645254e028924492a3099c943494f8fc6491a328c6130ca125263ef92ba928f01149c049458c264e3a49ec701258d24ee3ef9300925f1f5c98649278fb24b721d9c7db076518ae308862a823700cc08d464f8c26193a106c0350419083e01a820e841700d4105444b806e112a054c031015102ae01880aa814b00c405240a78062029a056c031015904ae022812a82530114094412f808a04ba096c0450259049e0228126817b010c05e40bf808602fa060c043018108be023822e8463011c118422d808e08b2119c04704651196024846488cf012423344638092118a234c04908d1200e3eb8802923b25ac48e483992ee20e241bc977106d24664bb892691f725dc47d4011927a0042445c93d1115220649e8880908324f442048ef927a24ba426c93d1099236649e88ee91af24f446c482192aa2082466c955119922264aa888890c32554430485592aa2152463c95511ad228e46388a2912f231c44b49019232240247cc91911f1238e48c88e29273251c49c4933928e25120fac95d03e9247e4ae895a913f257444f48f592ba23d2468c95d123d22f645e88d0926322f44994907917a241a478c8bd11e1237645e88dc922f245c4984899922e2262446c9171119220e48b8882903f259440f491592ca2452465c9651195206e4b1881a910b258c442476792a61d9a43cc9510ecd21de4a78766907325243b346bd92761af20fac87903e920de43b81f480c720e40314831906e018a417c83100c5208e41780628023208c0084825904a0042410c8210021207e40f8010a7d71124372879709b6028c15c93e9840218ca485c97912d6242c2e153118fae4c421d7c7db075d0ede3ed83b687631f6c1d843b58fb60ed23f3c7d50fcd1fbe3ea87ee8fdb1f543f652518faa49422dfc7d90b7d170e3ec85c28b771f642dd45bd8fb216f22e0c7d90b8118b6308862c8c631844318462f8c2218ba319c6110c6514160288504a78318749e0483d809a20f29cbc7df272d4e5630d9394a7771bcc9dd53158e024c529d9c6f32765494e3f19252a69b1f8c9a652a7809a4a9a32bc25b0cad4f9e12c8238a57300ec95c52b380a24aca978c27b25e14ba63ee92e8a5531c3c975529f8fc64aa228ac0510a294a6e12c929aa52f027494b480f84be4a7a157c0ed055d08ee027823a847b013c11e4241809e090223cc05108f111f6028847c88ef014423b447580a211d223dc05108f51f863ef880e844700f411143cb8fc60f2a2e3c7e10b8d1fde3ee87f683ff187c0ff44418c3a1102063c04b018d19ae30d866a828301340a04143809a050a0a3c04d028d051602681448193012c06440c38096030a062c04b018902e601c80b8824700ec091413f809a04fa320c6190c81191630c86448cd3186c33446678c36199a332c61b0cc9198e30d8662844300f41104229807a08a2112c03d0449089e01e822688a700fc2294451807e114222bc03f08ad115601f845488b300fc22c43c38fc60f0a1e2c7e307890f1e3f183c687931f8c1e4525f8faa497a321c6190c85191e30c86468ff71f743fd47f98fba1fe23fac7dd0fe91fce3ee87f2a78f012c9e353c38faa4f0a88ac03d22294ce63f093389223013c48853e5851e0a2c7e7481b903600429f1c0df09064d729f0c0c301324f7e04d86d6a7bb018c08d885310614f6e67082c517d14f6623c861d087a1e129ebc78502264f429eac6cf050209fc3c293d38aa6155401653d18d9e1b3405092eca79f45a48c2834521354f3688991cb084e46829e5c43f099200842ad53c9837a06dc04880b88ca31c2c32853c781ce14249e345058a0a10ec23b53c7813603129e2c6e704120a52984c2f108064c229e1c7d90fae38da871d11f0c52438a9e0c499093e11029dfc171072d41169de8027021208ec1bb4feba08e3fac27d9044a22b01a400e8224a00b445480284fb222d4ef6026804f06ed4eee38a85310e9d25d6924891a91631f544ba482d905a22c29dcc7910dc61fa63ea87e8a76f228444ac94711294ed68a890730612472a9d9c039007e14ec27a53b1896649323f5c7d50fd54ebe388874aa57710149cb49758fd24aec4ba48e7928e239a9d6c3fd13f54c163ea93050fd1)) (q (ReplayFast.packedGroup 6 0x13d436184ecab4b037443a8524ab470bdc13f83c8ab43058c12e83610739139e22a84510df2139aacfc85d024d18d601880d91045138e31a84e308a5196632c858d08f1567636286d509e1566e1918122ab33129c34f86470d422266377869e90cb237443242cb906222641655363808e00d40f89363045e221443d88230cfe0832acbc07d2a3d53c603c94f0ab2b049cac9c00d0459564641f80a6ab1f126c23d558d8d7e1b24278558b917e10aa9b1c0350cee19bc9b1481d81162072971c6dd25c556262438832ab0f01f416c5273a4e64c3cac2c6dd0f2a0f743f455838dfe0dd63cf87fa86db0dd43bc836cab0309aca69557f803e01faabec2f505de0e72a9dc0e12a7555ee2978474aaf3043c3c241f983f20892abbc265004e4aac19495758c720892421c05f00b60184105888310b2210cab9c11b000e0292ab1d563041555c61b38784aadf220c421556d8c76115204cc099018d55ae00380a6aad3083cab3c2312acb221443d556391062162ab0c34503e208c2aadc0832ab521269b78848a9eb53d4053550182365404094555f8612046c42b88411102029c004820eaab702fcaad884890d303f40bd812910c221a2aaec63708a9556e9b780a6aab3023c07080c49003492493b8800aaaf230445f926124922002aaac7810eea0dcaaa9c7db2aa224e445b897d100155463af87652a9f4b5caa6d263075d552e13d941907d20bac17b82b7057255261308224a5c74b8c3f354ff898653faaa3c32f066655161318222aa870b7c1bd830ea65b00fc996535d891e03749ae55418c761162a9fcd0307a22ffaa9ec3db079e304aa9dc08f017154e625b945caa33247c3e755178d4a4b5a9a9c83912ad411617190449f2b4e2431545298ec60eba1afcf950de614c438a85290e9a0d7c0ef952a86bf14c438a84b70a3614c438a86f30a521d3413388071f2a12dca8c835f26a60e7a1afc35f06b64e529a9c0732a2d14a625b86f30a621c549a9851b2a3214c425b871526a6146c24d846f0d1e14a2a9bc0fd024d54d606880cf21e554ce0b48321074154c604580beaa5b03740699000a0a700cc01b803520a514a629884b70de6115427545238a46016c294535383be201c7ca85310de612dc38a93529f2b12dc37985310c361864a9685310de61c543a68f9503be1c5429886f30c3612dca8c851aaa5f123c7d14f959f2a186ca8c54b582d20cca7cac267096e146c0729511100e1044a1094b49e333e5478c864d1f5154b6135869f094213aa9a9d35303be1b5c04c80c301c213c2a95c0e526aa25daa94c0b705a1549e0b1839eaa4b1bac3c987e8aa471e343cd8d46aa431ebc98189291289547e03d839ea577125495d551d8f5e4c0ca0d951b923e25eaa8cc5db12a5545e206929505a154560f8820aaa270a94111551181ca0b42a87c6e30dd630c25f7c3df07a60f745f7550da41e47a420d91baaa1709ec1e355098ee20f22a83c1610289541638c82370cd5540e08d950190a6217aa7fc7190dad53f636283c8a9f7094441a54f98f121faaa02c793280953de1e283c70ef21b2c3f054bd8dca52f2a7ac84110ad53ce17083cf076153c603982d8a9df10f42ad54ed895e136aa75c7a7100553a69b880a8a9cf1ba43f654e582120502a71c37b05be0d42a70c27b07d20f0aa6fc97f12e2201440186a50eaa1f9aa6ec7bf080a1f82a6dc2f10f0953663d394aca9af080431654d58e321f042398662a9a7129c35154d184121e6431654cf85be2532a66c6bb076d532e3c987eaa9931e7c3fa54c785e608eaa62c6ad0fdd530e3d08784a983035405654bf84120c3a2dec54b0b7952f62248632a977087c19954b987ca4a7aa5bc3e5292d49ce1ee9272a96b0fa413d8701252a1e041e454b384c20b62a58c3850fa152be26186d6a8171e84a0554ad8fce4b3c40154aba7aa0f22a54c6f9294f1e8431f54998f2a1baca4c54a5811e00b2a51c6eb0fcd52862d3857ca93f1ba4a03549d82be04faa4dc21f0c8152661f087eea92f0bac1e2549585020f1aa49c91f0fa1524641c8966a91f20cc425548d8daa0adaa45c2e3076152260b28144a67b228c3b3419b8cda19020ccc19b03320f0499e548782da0e7aa42c21f1279520e175832ea8330fa4a0c548182c204faa1ac549286951fe10f86fb0c8d51f61f387faa8f7064497c547989765172a3bc19124d151d637f947387ea1feaa38c3d104e20ecaa37c5490ae151b613d83c2a8d70bac3c242ff91ea247c4a6857305fe1f42a34c7a70f124952a33c979104e1f9aa32c6e30f221f9aa31c27b253d514e2a59452a8c310e4228545f81460a62a2ec701016e13c2a2dc6eb07be1fa2a2cc79b1299514e3c985cb24ab259492a85bb12f2514aa2bc6a50ffd515692485bb28a71ac43ff48fb88921b943cb85490ae223dc479939111f618ac2bd94518cda116c331544fa3c215e4856544da59e1fa2a25c1f90441512647c8970a88f10d423a542b8fd24d041d8540f8f121eaca0785a7249a116c486942b0cc551163c585510b4e4cdaa21c7170f761264a20c4a70cc550fe38b87bb0cd6198c12f86a2a87b07b4306543ba252449c27d9008a873097c11c5437a5f616eaa1ac5a70af550ce37b879d0fe550c63c5862aa85f25dc28d542d92ba1f3448cc91912ad50ae48f866d0f9950a689791270af2) (q (ReplayFast.packedGroup 6 0x10947905697884610647a15695812e4bb2b47c6cf2d1d5a4e026804f2aa93a967548efd1e7e0c2c7525691819e3a42b47c2b92cea0adab46c7231de151ce37f876d28e55a2e26880d901595a26183815502355a1e0a580f7024d59c63ba878106ee4ef409c93d09bc3186cb3884491bc237763378ddcace319f433884491bb54e76b388f8f09123e8a77dcefb273a3c2ab42c30b2a295a0e3a18698ad03056c0a98eb0acff0d8411e567d81c259ee04780c2acf300f401c82b8acef021405256758c32187caa44ea9acea3aa41828ea0aceb0c1c1848f00a96b0e64a5a839e9df709441258efaace700dc01a8f02ace312442468f88a6c307c49b0566f81aa037473b566d906620bc41f957390a655cab35c033006e3aaab34c0e505b1599e191965aaccb011c0218e84acc7023c0634f1d8e460b2a787cf0f1e66091c78e4f0f84aa092c7875661927222dc1da565f80ea01cc1d055b580f601f41d04d418db656d269ecd3d1a7219bc6a0417f82fe0792b2ec6190c3609ac34f807b0741596e30c861f2935596693b889aacaf143c23b5655829a04a2b29c1632ca31dd43bf861b0c3a16842858476ac9f3edc7d687cb1ea55936253869eac970e2c68556498c32187c1328224a7ef1b9422493f6ac8f3e442b58facac8b1444aac5643859e1d3ab20c6190c3a1152b1fcf0b1d6a0c247a7563d92f249841d8563b9e9e109c79956399dea3d342138f30ab432214411549b84c608929b5cef91ea6109c79b532784b608ea95ac3f5031f1e743fd418b831e062c0164e9b8e0e1e9c96b4ac98f42526a4c7c49b1d3507f602281fd1ff5198637d863e83fb011c8098049206207f43308361204a263c3d0859f206a4ad424d849520722b2481752b58f42011c8098049206229348178e9b20722b26564900d0ad60ca47f6498f809240c44c7859f2069263e95c8fed009240c42b5902f092a4ae47f681fd009240c421a8a4d0c6e263c81c4e9b84be4c9a564c7cb0c522bda526c43508a9198602490310b3601248188661206a293403d8495028640bc080856b1fd929363309035009240c40239013101e40e45268143028e057c7f6856b205e178ca234a4d83fa00a40808fed131e1e8422a856b205d263e0fe80472026568481287cb149a15ac184902f201a18f422a4661809240c40b2846a83fb012481881fd0b3f05942c7846b893216ca0fecac92012058481a804720260124818804d1d363a6495a81fd0cba198481c95ad028604fc23581c3205a58e4a43902508361f2c80c898f26d507f60239013009240c474d8e9903fa00a4013810b047a167c03e847883fb05840239013009240c474d8e99028604fc2cf81c303fa40b411e963984b6097480c841b20494ad6564900902c2011c809804920623a6c74c836906d60d9c1b092b50b3e07140a056378e2a0b62564c047202601248188e9b1d3258dc2cf8ac90cc256b43c2843d0ab658e41b48361205a10748125639809240c474c96371d36011c80986612b5a167c2ec81468b3f165c2cf8784ac6f011c809963706ce07f4b1c9527204958e621392b1203158de12d825d257740642139024a52721bc429811a959340d40239013009240c474d8e99257640bc9499285101e403432290390c522b242d38af6a5274a4c1b4836b06ce0d8495a8785028210f4ab8c5e308f94a4e03d807908f24a4c21e836b2ae158d612e823ca573057c95c563383ee0882b18c25b04d219a2b17c7950f22318ab16c2f704fe0f0aa1cc66b2872198ab15c64704ca18fab14c6f9089a191ab13c701057157163c595c4ac4b03ac07984eeac471cfc39a86d6ac4315442e1549387fe24bc1c2949312f5587e3d992d6ab7356e44ab561d84c608a2a4fc5c3105225fc95453e1a7c21734a4f561ba89a1ffa3a9c2092bc91d463a986bf0ea15866379853b0e912576309895cac2f05840a056158fce4af49a75613a8b64b849775611a83e1f329b1c2df0f7220e288bc25126c543ce87991170836440aa16c7090c2619d4a16560f82c60512b06d41f0fa1582e41387e88b8b171497c56098cfa1f32a6dc7e329b5581e4bd891f0f9958169a1898125ad571e373838b0412571ab01c3ff25ad5806337870525dd57fe13082d0abfb570c3e655fb8f9a246648c864eabf30bbc9558332abef4b5c35983aeabeb227c48f894d062215843e855f38f9e247c4a155f1858a0a529d5c38b275557be17883c2a5df1b8497743ad8d6e0eb44a555ed8e1e554aaf5c68f0e221d22af4c7cb0ae1579ea8d92d6abcb550c16f933cabc74e4448755e191c6248aaefc265045157762508458abb70b7c41c55d9902e4f8aaebc70707fa554aaeac3fd04e2553a9c9c38507f64e949c98428aba71f7c3df95d185d21e12ae7c2c50851573613883aeab771f0c3c255b58e0e1e9c33e95b525ad4cbe297932ea84725f44bd9391123e18b43e7820128452506add897c923b24744a055cbaa3225eaae4c67d2b8f18b4ae187ceab8b19f431555c3923a2562a6bd39129ad570692492d6ab7f0bbc08f832eab7b19bc31555bb92661c9aa42c27b290956e692487feab6f1e541eb87e8a7d3110c9f4549b8df6526aadad2df0e4956ce3c987e6aaf755ec22855b18612082aad7c1432b5b04340858784ab57038cad4c1c10185567eacf8822ab4f05942c7814089eb) (ReplayFast.packedGroup 6 0x40540ed80c48577416c00d85892986054c0ab90ef0576466aa61c5892986416c019813100360054b87919b094e0aec877957d00fe16cc06580e101da15dc80a919926ea251c84d81090b1e43248cb808b0906523cb6a571790da0792abec01b057605c42fd93ccaabf15e4b5291968b1316247e854f5839203122c4d05b0b125c148cd54c3808a5c5c84d4589a0b600a4253919d0ada4654aae845508a2188426584a7298644ec82d813101ea3c94793971b2136052c2c4816f02e243bc8c280d52abd162682d8f271e4a129cb8d909b0296132ca61913b0042006c00a80272dc216cc06593d30b121e14087957d2192461404294f505355c6e0b29719ab5a53a62c885b28577129ca7442b185621b1415d5717804e00a402480472e2e465c8b4813b0936197423c57178092011c8cb863d22d15c562c585b2ae2721bc0f2571182de03c4b7056e390ba55baabbc337024a006c00a8027019655dc03f55bb8aee16caabbc17104724f3aa61d05b29864a4e9499194aa4f17ec3a754c3805255b22aac7c30d3d04c6098918504ae467c127913b049245a41218f251e4e530c08395770ed21552a74c16f01d1530e0148131230a093c89d8257233e55b48ca905b252715b48ce4555804e08e411d82f52b750c9e31d869e826304c4121802925260bbc2aa832720b653a4199956d298553a6193905b0aaa4a4c098824300521e84b8494c3a32a15acb76919a864f155494982ef0262090c0138f251e4e041c19396e30f0a45a432d823ca52704c41cc463d8cba08f22aac1310486009c8cf824b2a4d0d8e94981e48263008400d8015004e00a47928f270aaa44ec122825122d2467c1b181310cba18f49e9898f298653a4afcc1712dc904c68cb8555227609148b4836304a2467c17a83370262426c030805d048603d4010801b002a009c0148f251e4e53a40b884a72e0e15dc9e9812b0f0a218caae88d7232a10cc23386490d3e530cb7254e9a336155489d824522d20d8c128919f2bf253a40148f251e4e128422a863725565c3eb82905aabf3155489d824522d20d8c128919f00523c9479395f90f420c9c82d856b232a5c2625084548aab00a42aa83630f8a45a4125919f2e0e466cb84832320b615acab69194ae13090c01382250c7653a68ca856b20b605a4b72463d893611e22aacf271e4a0bd4a7485550f0a090c19292bf2336009c12182250c7a4654b84856b20b55c2612181690741155619b81312136017412180f5004e1dbc083855520b6049c42f88532e0a466cb87970904421984112570f82e25c3624f85b2ae130bec08d57058ad24672a74d70529d15c1e0b89702ae0b3c94793957720b600a419283950aaa55b48ca856b23365c0e25385b2a9d33c94793957720b6090c01382250c764654a7481712e0d53a612183a08263090c7928f272e0a04c48c2836106ca45a41258245233e5c0c89d4131ae0a04c47928f270492093c12b91692276467c1b594e8ae0b090cb84918502c65c141cb570b8036005424e9366ae13090c01382492a4f08e48b454e9ad8656b2098c24302025c14195802702160cbc3d08223050a00a4a93919f2ada46548c2824922d2416c0988369232653a420e90eea9d309248b4898f232e090ca7484a72e0f15ac8cd54e98036005403f86a301d2038c078871d1fa240548cc84fb29d15c16a93919f2e0a090c7928f272e0e0d843e191692e06091489d570782c6090c1cf55278486092c12b9169230a0d84a9357058486009cb82919f0496095c8b4967f23095c16080905b04863c9479397052b5a1e8434f84a70942466c2b59194ae0b040408582430ed20cbc0b18365073d5c0e08680272b5a0c94aba5701847a45a2a61c2e929855bfe21a849508a15bdeb7b919cadfb036426880a6adf70364b7cc4d3014d5bde0d5819f1fa2432406c84d32deb021405356f3829a4dd409456f184d601faa72c1bf29c95bbe24f807eaddb05c41cf56eb893211d2b74c10103b20502b73c605234126fe1329290937b26fc4de807eadcb09ac1d056e3849209148c28323227556260249588adc3005400d807e8027004c00c807e864b0c9418b8784ada30744b685573a6de55cab6fc4d5014d5b7621b8452adb709ac34f56d982460c641938784812b1c6433240938126025436b56d18b165b42b6bc63b08a555b6250956cac670964b1956d589f602fab69c07500fa02e4012845083a7074ca1056438dea590ab68c16529c903a601c80e900fd53a624480d309a2020ca7485268a27142428986d6ad9f1e243f456cd87fa09c440056cb8f660ffc1bd924b25ad560e1f89582ad9310e422b56c78dde4e6ab62c1d129c955be2bc812889bf03b426f8095017102ae055956f2a290a6e07c8309023502a614680a885270a4c356829aad8718e419a56c182ca162c0a056bf808e121c3268831111a08c2b5ec07900fa11540148122ad7700ac013845500f6048ab5cc07700ea1154b5bc02b044953ee01a8151008a124ca7d56b5829a03f49ba8126ad6716540868140ad63042441e56af8a3211d2b56c24503e2083ab55c26b04c61902b54c07300ee16cab53c6f309e55a9624a8519288d49fe079927ead4700dc2458834ad43022c05e569f8f3e1e74112569dad2e10747ac4ec98af23b22b4dc41f08323c92b4cd6991e4a109c79f56998846)))) (q (q (ReplayFast.packedGroup 6 0x3a484d8049020e040482d80330262231c007846311a6208c06780d321de4664b8286072335231e024810701d2426c080905b0066042486480030262231c23484630c9a10cc8cf919504ca09ac89d91850612235441a88570535235608380e92136040482d800300ea04c407a802101a603348cc8fd109ca02e408d82852ac5231e074909b021243240458049020e040482d8033000601f409880f500522354469881f104610cc06980cd232a4664b888fd0820f03a484d810120b6000c03c807d02ae5c548cd40e9800601e403e80e90aee041c0a88516820f03a4001807d0aee01e408385178b66466a15dc475012a11e2087c1112af1041e0748577008a000c03e813101ea00a42bc919708ea145c23c82bb0a16466424781072192043c081905b006620d44318127118e0cdc12e826304d619943b4833307314a4e269865981061962463d18501d215e48cb8029000601f42bb84750a1646642478131008a0aec08390c90206416c019883510c6049407a8127279e0d0412c825f232644ec195919f03ae0c243e58b6a820f03a42bc91970052000c03e857708ea142c8cc848f2d5e405427b82bb008a049409880f52a62212c4308833024e00d489d826304b24f3a074c10701d25c7a32cc0cd014d041e07490ef23325b8c08342a18df21902083c10720b603a4b9490ee820f00cc0228003026200a408388810542041441a91950922467c12f826504d645a489d918503e20c2410786212e110a86069901501d243bc0e4800300ea0084061410790c6251a074c0e9202a041c8cc8511000601d401080c6823b07c4116410781ea0374b794105806e122441a40e9819e03d4b79400381d243bc1508003233605ac08e8107202a040484d80f52b76033cb794003823a03a48778107202a0a84080909b020643240019197019e053407a802903ca5bcc4368577108e11d427b9530800703a48778107202a033c00191990542040484d814d008a04c407a956f090a218c41a96a3006246547e880ed0209047607490ef020e4054067800323320a84080909b029a011409880f5092e128c24e919723364654ab796a310c5041e00191990542039c0829195020e5c948cd4107803600540b584a300fd041600191990542127408e96e0800703a487782a10202426c0838105026203d401480dd0cb253a47e89293006e465400180e1118e466cb7985772abd231e00d801502d65bba001d293000655f48cf802905420414083865901d243bc06e81012136053408190c901ea009c80a9727232e5b5427d884b118e21842329701024d5c9e9498037232a00a424a8451252600dc8ca849501ea0a84080909b01d243bc0148105020e196406e814d09965694b9396f2ae57126403f529382620a84080909b01d243bc0148105020e196494956f781ba55dab6ac08b2da955f601482a1020a041c32c80e921de0374080909b029a011409880f52dee208c42e957d0252465c2bb956f233605acb8156f7805200dc01a91952ada44eaabec49b01ea04c415081032192040484d80e921de00a408281070cb253a47e880dd029a006c013884710ba049c09483370aee18f423a93cf09ee4a84a9880e12029196623f84910906467c32c9196a9d300c4949c0dd029a55f232ccf251e4e122424791950cb2466a074c2a1020e041400d80291e4a3c9c0b394e923324a4cb7080e91fa25bdc2488489091e120c8cf91952336465c32cd55d0cb21e12b7bc0312ded5c9e27b857708e95bde080909b0196011409896f7107e20ccb71c1510bfa466a949d4e923320a84013847f2dc6466c2538499093e467c8cb91950866047c0d596f7233a3f4441f84d3119a4a4c22556e388fe53a48cc82a10202426c022813100520544b719197092a465401b972b0aee0aecb93882eae57040484d81512e5303d4094885f2e4f4dbcb7b56e38542040484d815129d2466407a96e310765bdaa74c2a102ce53a4b85919b232a5c962b3919cae030cdcb80572382fe029ab90c0dd019e03548cc90152e3a3f42b8fc60121dd5c760ed964485770aec24b919901ba036406990ef1fa2405428c81c92ab10a86150970f23355c6e24e971189ca1142b80c6490c9a5c02b73c4cb014d4a4e3108629044a44ea15dc4750a165abc8cc80d320290a8615d919f2dce466424885fd21de0374150919709324a4c82d8033026200a4b8d847509ee5c7484d810902ca4324b709711202a010ca479530ae3b00cc09880dd2af95c6e06e858f2afa426ab88c0e121de037482d8033026255f484d8109036555f60229577906a0abe43981e485434a4c15d919f20b600cc098957d2332128c150909b02ca5b84065958910e25c42150c02120b617f4877957d2332128c94980f5003600540138f251e4e5c6c06580d52aee033c03f8fd1024e40540b8885f230a214c08d82fb061244ec15782210542144cb31571ba0b60aec8cf848700924a4c01981312e3555f615d919f0bfa43bc949905b006604c406e958910e217f487780dd2af95c6e411885d01ea049c19b804902620aec8cf84872526416c019883510ae03d408d82fb06f64efc8c257118bfa43bcabed29303c9530e2658450a527416c0a4814b02ae055484d919b230a530c94954e989465c42a61c0291e4a3c9c24f94e92b5a11542d987a102760e722c4c4f709f6) (q (ReplayFast.packedGroup 6 0x50dc4bc54d78cfa1e2c36d89411d360af44be94d705655ebe37a874eaf5b45541488fdcaf5704040a057a9816e07a40dc57a78f66492493b92d70d664cfa0ccc4bb0de60662a15d3b912ce49dc92487910dc650ac1d987630d664b5abd2c6e30f2218b2bd1c67d2ebd5e863d38789118222fc41392492a2e1fa2bcfc6f50a7602dc49e84f104264bdabcec4bb016e1c04279575f8f5a5d7abcdc03d00e200ec037839f06555e66a5a832caf2f104c2069795830a5e4e1759418a7d314ec05b959d09ea4fa449e52838a7a4a0abc8c6db0cfa4e4449995c5099e1c92bc7c11f036d5e364a087a708425e1abc5c6f52f1309ec15957878cfa5e16ae58e9aaf07568ca0c8222acc31f6cb30578184d61a8a4a0c7070db63a6c33e8940aeff0f3c104886b2cb24eaa416c3cf0db65de4416886aaefb1c1c1ed82c52d955deea6e86cb2ec95de610482712be15dde1e987e912ce49dc1fe87b3267e1acca265775a89a5d5e4b386b32ead5dce13d95eeaee3126c23a55398a5e54e2bb7c7990cfa5da2aa4c7012c4e552415b576da9e20b6409181ed037957ceaf98726aed71b9c3cc867d2ed2570ca6855cdaa363a6aa26d44d25ad4dfe2a0937e90d70b841ea95cc82f70044435817aaed30dfc3d687ceae7f0bc4b9f54ff8c3653faa55c7e3295506663f18198a8cf1b74a3357618dba5d82abfc03f2afd02ae12280aaad7f092cb5f56d982d25b62a49c7a7292555ee24b957aab8f1e64ae3535d82b64d729eac7e327a94f6602893d8a58b1ecc962575587de5d52a37c79328dd1d7e36e875ead9b0f44b6656f381fa5bca46ac7a711a91ae60a681e4875b1ae41d6559984d65662aa8c6af2aa14cde3cb933692c709644b1561f8e0e587abadc6f12eb55c6624e9718a6cf01349b354e987ea53a214dc15505355b5606996d48153035c054556f82a255bab42c2452d095a761bc969caab70334aad55b1849e56c2a42c3e5290925962e58964a8371ea4a0d41f58c2e07d241bc617106d4ad637c92b4ae9f03acba7574782ca5d1a193c265064d5cde2889736ae5b126cb96572584ca5c92271c4a509c5143624d850c86eb0fcc1ba542d87ce50b2abac2652ae95ba60af96e8a77f09ac9df56d789425b5a31ec25f0c7954561229514ab8b1b6cae257678dee4ad2b47c6c12d1d566e0b4959a92bb1c344ae55eb8dde57aaa82c7c32a09544e1309512aa6b034ca9a552d81be54b2a01c7af280519463d78650928f052c4a349458f5e251249dc713127525263df89488133039404c41fd808607f2526c4951499598e0709662ac0b127cb20547f8f4251faa23c495288d141624b8504a7cf07dc9f352b3892a4aca94dc03d25354b16200960525895d9620295eea8cf519cb0f5763a5ee4d2c0c483c8aec35134b0f575f870a1f3a9d5c78f27555d763d5894caeb70fd440887f8aeb30fd43fc5757a4ee0ebaa13c695284d5d563d0821f127a58a413e8279005a0bbc08f8332a9930fc4a6448bb91760ed2aa7c6a50d5a553aba9c7c30cd54d461339350aea3114c01280b8ae9f098415282daae9b0984110574b894a1d14ba4c2690d455d1e2c88142ae8b11441508454ae87123c06f8822ae83128c2d9573fa8320b42b9ec6fd0ff55cee24b850b08f50c9e2508326ae731f04334573783b64fbab9ac07d00f608e40138142ae6701140a88832a94f0884a538222ae6301f403b82d0ae5f07c410653df81ca031c04c93deae5b197423b572981ce1444b93c1d527f155062509540ae4b18ec112557f8a76150cabf8450ae431bd43a6571f81ca5082a1fd43f0d315c6601f80ed09ca01fc00f8452ae23039c063413181da04c293fc26924fd195604f809d0dad143632a850d08ed5c3e27296feae0b03cc16a57018056088ab77c715096e1bcc36b56e38dd212bc2e684d6a6cf05849b355bd8f7a4e5aa35c7e328d555f61ee838b2772507ca0d539387a24e4aabcd419252a558e0c6818925d9557e0728976a8df173ca3752e1895a135a3afc2c528b64b84394475d892e11da273c4e708a11af63af875d0d79557620194b6972f17942ee85e1172d063e37b818ea9d3538437f87710ff550b694f879f279f1b143fd516993022012273d59d09cd13b627684f10df22932864d3910c65416e36d95bc9fa31ed42d3942c9e4f1bcc1348745265a13aa482c6dd2b6d23563c4961a918f492495448ad841244ea42cd2a72d661e122c4c59b0281145e0b1835d027d03a641a800f920a16b2001c00300fa01e4007857701d2145a234d36f2de9003e007919b01d303a484d81012e1d041e3778640801f003c08391968263139405c410781d2167c84d400f81d2426c001807900fa00a47928f27001e12142408487233646548cf955d2e31003e074909b0202416c01981310092041c00188c722d2096489d825d230a0424864829b10ae20d403a80212e4243bc00785890c024662007c0e92136040482d8033026201240838857106a5c8487781c510b222b4440885111a6000c463916904ba461412c913b0612097c8cf807900ea00842348463001e10cc10791950ce223541c89015066e03142ed8144918f000c03a8021118e405406180e921360704074909b021204040db48c781d2426c00180750042231c2c4919901d2426c02481070202416c01981310c0243bc0679576918f) (ReplayFast.packedGroup 6 0x112428f95c5123a1c9244ec6db0a961e3425784491cae57140ba892311c623e426d8575014604540dd40039c96000c64043ad9176469a001d7c91c960e14c188003079a60ac9c98c01118622d499f83ad0a96152462185d31871000ec188399070a5f24725871d10321e3400198170f3a5dac9c98c01188e0f3c898889d0aca471abb5cc151a0a5dac6d85831af92392c38e881900061e7c1f99817ae7a60c49c9818f1842605c6235831ae7a3634c0b818f1b615f267258c811c961c7440c83f5305660c4725800307f60e64be4840d23860f3c63558319c9660be38e9583103160b648991a6b057000c7258c94ac4f02dc8349626b053184c3d497bab04f220c41258258e2e1eec33255e58b4e15ca88bc1030245230e1fd83cf118610a416482e10f1a60921d6c3fb079e230c21482c9304e1eb417087db0f1a1adc1d687672bca22944ac88a3222d609e1e782e10f1a0fec461948b085222d41649825913e229c48f93ab222f0c4408c911692271f6c4868913129a4d0c35b83b691871eb41e782e107161f6c46188c12bea498435b933eabeb1e34afa51178f5a5d7c88b93a0b047127c22851a78b92469ac10c0af0371607e1f78701016e24f4b3c81b90376087c109860b023e517427a84b925ee47660358454a0d30fbc0f581212ed9418e8ec906320d1607625985c0ac4f1c04365958d2c4e59e410c9282b0371b0c36a82b8a7270b149c944ed89ea12542765819807a00e415858178f1a1124bd19815ab865712c09c19d020606f2898c6110fb60b8c8985811816a02c406144cd899a1ca2a50c7ab2941603e29b8454b01b14bcc05c4b709e16026014819cb00f043c0ce580597022cfe1e88b3eb0075174305976ca9771e84a5d52038b92480ac00c0eb05a1533e3d694ceafff1f049ca57fd80f201cc16840038006205440b8ce8aff703ac05c57f7834a0ae2bf8c6ed12715fa61f282eb102a104c88f818503d20f2436286cb05024d640db81b9024202e41cf853b04d61d32bdec2130571000e7258002af73042428b51d9a0d215a42b691d8a0c7418c2b39066aedb02dc0de55c987c6518aa91c4b30b854c7e384931ea4b7169c5d7511f80ea01cc1cf4e558cea1c9a727ce4f1a8a0dec6be4e4f870a5ee2725c8132fb5390672a8e410ce2392a274c67d1c9d138627084e90dad000e001911f1031480e3cb84492f7a469e2a591a6a23f447c13d83eb0dfe1fec3b883c9030a2f3a8f5d39111c24faa88fd583223d476e36d95c8a34f12bc2e05187a386461c21290fea2631eb49a997a2a23f09ec1f586ff031e1fec3b883c92fee53c4999819103120614bfc8bc3240601f41308269234e116415c81a12262548c6f3844923b6108c88f51318cfa5fc48f584232261480e965976ca34f01f41348459234e19f4a91925b1bcd469e8e492032fd217248d357f9927a5ae6130974f05b25ae407984f4afe71b6c33e97f32b895fde13d83eb0dfe1fec3b883c902ea063cb3c92f1222a4c54a3d8cd519ce328c6658e578b92395abf9c91d0e4d5fc665185c919955f8e41c891aaf7b578c319400380062062973c6bf23ef1b242754437886e115a001d7e305a6000a8c5c267073d44ee37e932e9caf1e5c36d867d0a961124257918b0c55000e001817507da06140c88beb1cae50b43cf973d0ff61b0436c97bd2276390c7188de30a9611242e484af23ee46b42e0828f25cd44ee1628bc3227638d46f384490b9246b2bdec2eb08ae5b2422c802b28d601ec03e8223255e0cb289dcbc3058a19f4665913b237a57748d684491729548e71a85c91bcd44ee2e48b949caf2faca918d431c86395c1ed838b04125f3c8c2961d2275548e5f5952307b62dbaa91cbeb1786548c33e8bd0aa470b148cf95df227608245b7518babc61702001c3ed2fe60fb400197bd07b6350c69d82c523164c2c5b7518b9a8e548c1cc97e119ea4634bd1895f272217ecae285672315000e1f695a3044e5ef40018d431c860824be7913a8007568c1628003233a44ecbf88d3b1a8e295452c867d25f2467c69985c91a26180c2ff86fd25ee13ac0db96bd09421a8abf8c2c50412391c1c5918507324c2c5e157bdaa46311c4f489e51802314c30892f918865fd460597f10f5a0b7cbde57f5a6162d02bf9c2eb0f3e4f3e9e783c8afe3311c6278c532f46302a44ec38b2f460b7c4ac889d06215f8ebf1818f10315fbe21b8450afdb104c1e257eb80c623c429257e99bce0e2c68951a79a660e2c71a505da34e41742b491a4afcf1eac2d387d0afcb19b41008640af9f5f3c5f557e387da2062bf0d7c91a8e0dec6bf57df82d6048a238c05108e200b2456c3db11595f7612e823aa88316cc2359440afb717945ac491992321f3abecc66f1ca55f5e36d866f2c022474a68542f8d961b3c36a942eafab05940a057d3858a2faabe8c26905b55f3e1628ce2af975f2c20d841d21e95f3633a8e3ea0d3479c834856b23b55f2e8c5841f22095f261c5838519e910fe21f855aaf8f0fb40c757c58d421902be1d62b00fa12841108640af831b8414b57bf89ea13c401f92f6af7b2564bddc7d90a96252abdcc38b19e5495e32092570c8d4b7637d82a30c82191c25092dc9fa31e347e857b7830a5ecab15c6472c560882bdad1b720be15ac8d657b385e2100c1e557b187fe587aa1bd2eb0aa2))) (q (ReplayFast.packedGroup 6 0xe140518427052e314abcbc0030f260eac40a986f100e1fac4b3890907ca0bacc2e97ec900f000c1d58815100e5e5ac38d2bd28c9201e00183df07562054c3787930dd21f9c4b38909100e5e4c4938c42900f05d48d38806b0df173c2e58dd0b01f13c493dd80f09e51aa61e987d507f60b8c3dc86a924f61fa2c36c49301d161ae1f797a8b0d31c64331540b87de502ac33c5ff28b91d9635b8765075d619640d883ab0c7180c8875861892255da2dfc5cb0b7d617ec1a80a6b0bb05d48d38bbca82b0baca0a585b892220cac2cc4bb30af1dbc2e352e188924b82c2ac3dd07be3002c29c1972f65614633684430c7d4c3e1bd930eb09f034c292881d903a23a2bfad4192fe95e5e1ee83df1a263084a31d7972b91392e2248e4a8757000c1d59318a23710a4216849104ae03740ac9576900f0f341ee83df1a66310cbcb94628757000c88d984f100e337c1e987930bca175c5db85cb07561faa403c80719bd56169a0945a900f179440385fb0bba175cac2920d0b4e2eaa99fc3d30f264cfc43486ad2d9d4cfe1e98793070a1eb4171933f10d222d4b67891f0d5215743e852b7a56e0e42baec37b06212e5e3e6855f2b890eae4b3890912da1e4c3ea85cb0a9616f49b485bb07562e5c35a975cb09f446c001984f0bca175c5a7584f8f260f4c36e87e912ce24242e585e10bca4da45a5584d809e0144335584b8daa0ad2445c22d1116218a72ac7051ca961261c287ad05c60fec61697c9085610a41a882c92de521a64b3927712da247c45383850f5a0b8c616933f2f921f441a882770b5621a2822c7ad2089446e88d9844b08f0e14be458458bca2d52c21c5cb0b7960762a5981cb0831eb416f95f4ab0b172c5db511b8006446cac2583f82d611aac1ec2c517cd60d69b88524ab0b175cac255cf87d251eaac2ccc70f261b742e587e712ce24242f285e126d22e8288dd11b2b0a60d42eb95ceb06707dc11d55cf86f20e2c1c295cf100e180c2fd85dd17c20b4c65a82c50b4e60caae7c5d72b9d60ee1f2947ab0675f2c8d255cf98c231d420295c8ab0b446c00198350f26179440385dd0bae561459b983328b54c3ea2d930f2b9d5616ae48ba516ca5f24a0f9584b0731bec3215837880a5382c1ac5e50bae2de2c19c96d123e5f245d25817817e5c8e9bb81e4a5c70534ad2512b810a0354b91511b80061e4c36e85cb0fce259c484854b302e201c30185fb0b761ac488d92e30f96483420e912aa237106c213911ab02f000c3c986dd0b961f9c4b3890912da247cbe49816b063540c093436381f2054c1b152ada55a0792c17c033006e15d2c15c8ed119a112ac14c6750f521f3ac0bd369172d600e37c8642aff30b145ea56bda9aa3232b5cc7e72d57259cb14c909124d573e1ef95ceabc3177c5a3558182b21244ad254ed911a2092a13c51f25c1392e2ba84e7022a028c0d9471f88921e5c30884af0b921b7c9c888e112724c8c38f84d68007392c0018ce6a66b1e84a1351b7826605ca8c6c6e72722225485082970886028c27a50a18dce18aa82fc3ef016e56749894c2d87f6522a395d5e109cd000e72580030e5628b640b8ce2913b184c38689388e57392c67444e78b9253b2101c3ef0f4251fc564821f2976502cb5584a1056202cc9504003985a60ac0018e4b2142080c44e42f585ea00b2227c78d20bd080e38e88190dfa0cdc3ee878d236e0b4c635838b05c20f3c5198a2d14622fac37082712262335430c879d2756080432386412c52113c33684e7266a080c8c644e78dc2224c4a1829725de1cac05187030e1214742738cb2a75709c41e78295276e4eaa8dbc6fd07ea5d9c05b95812d7253c4bfc981b2b3a600c279849d0a7a048cb5e96e0913b4284616982b1c961c7440c8c6b0716328c5178a33079e0b8438e878d113a2fac169913119aa2d6c3ce86f70bb2332c2e4918d2b6a597cb55807f02e246dc2d398158bbe32fa44ec3f52ece335433e88bb12c232cc44e85d519955f9e3e186688767170435d83b2af931e34bf350a19c961c7440c90a1057a30b4ac097cea66b1e3499a576b8f1a60a24b0c78d12c20c442b4856d302a1f4a4b0c78d12c1560637e83f52ece02dc98982b10daa09e427998032d7a0892461c70911854cd644f891f062215a43e9519b8d760ed24b0c8a111464e444b095c50ace1f4a8cac4492b894286725871d2142206287bc3cf2755428638e97cf19460fd4bb38cd5117632cc2ea8ccb0b922272616ce4b0e3a206493e8e4b000660ac87b982f0e3a20641f982e90f3e46541968201031e1c743c682d3185a42841e88cd50cfa5daa8cac79f031e1c741698c2d21420f4499a919f2bba56048ca856723354cd633e8cd4985b30b41e8919ca1ef392c38e881921ee49f637e8374a1ef0b14725982f0e3a43dc40c83f3185b30840c78c47117630b42ea889d188546ce2108427222143de162871d10321e7cac183f321431e34b9e818f1842311c2e4867d089222ec62195c5185a4e442f3895f1872417e3d5927c84071c74ada965f266a5aac950905f0742046408b81eb02c605c487b90a1236e169c2d4856b025646b443191b3106a1a2410191bd0c7644fa8d9c0dd01aa46cc2728fd2aed71b84316892511a2225c4a182950d661c9a898c6e1041219f48ed862d0ec64e9a461c51f0e4922ee384867d0db6) (q (ReplayFast.packedGroup 6 0x4d0cc3ec97b2bed554635b9550b0f71bac1ef944caabb0614aae587989425902c3bc181022561ce05b81b8b0ab096c168526587da0644932585192b25f22c18c191296d561e03b9586b05b1bf4c0f577b87ca5deac0fc3ed0ff115660c88558b0171efc3f044098f7e10249cb57f5816a0b42bf6c76512955fa6347874caf2f152c2e5885489631bcc298980a82f712c40bd57838a6212dc27752a5824a4a92af4c3ef05d609ecabc893d04265d8aaf2c49d08b14a961bc92a4abb703dc0a598309463169c518546d87d651b2622cc450ce23122a42d48521c552c61e88bf4a2630e2c89854a184f65d92a42c95728bf1eb4aed53538fb60b8c3d6935321c54ef61748121072a0cba99bc7170cc54a1e24f8458a4d7152cc1651d9807e00f4323513187b644c28c6c4072cd9443e203934ca1c71eb4a5850d38a964cda813c53b28f12bb62a495e4946311842bd4003800617648ec48078a925282320c2e928150eae29d86f306a712ec2784003875620540018cca840b1f342b3862a80070eac40a8ce700060d4c1d58815040a172c57643b389564932102c0030f260d4c2e583d30fd60eac403853b102a443c985879307a6172c3f5853b12da247c4b7889521a62fac13886eb16b607a41028cd50f420ecc336844f30290ece379926b0c825634100945e840b1e4c1e985cb0fd62d6c375827112da247c47a896f112a152c29d82050bbe32fc2d397c9089e15c420d86290529081651886eb04e21e4c2e5854b07a61fac4b688f5305e259c93b8909123e25bc9c886f309960ecc1d7817702f21d8c17290272f4a18ac8c687cf040a111422382c3071e4a1a813c62112de2254336867119ba1c443e18663272a409c3a68a4d25360e3c15e90e322560a5a869c7930b96434a985c0b72b3a607a964d323089257a2403c3ab102a201c6654aed8f260f4c57687eaa4d71bbc3a6926b0c8147f62d3844f30a215c2403c00307562054c3783531946000c3c983d3100d47661d5881516b5434e2a588551901411647a87930faa18449918449129a1f1c2b8502792e620ac4b6891f085261cc3e7485587a60fec822435386a60eac40a8cca86a70d4c1d5881519290d4e42a83529e971dd417884032f6606549de819325d9311e3e293d490ab152c00185cb07561bcc29d88150f26311c42a8f4b0fd625b44b3910f11ea24245ad97b30bbe1b5427584430ae2178c9d88e0b0b4e37c27a5c3cd07ba615413d92c916dd2156623854b0006172c1d586f30a76132c38e879305f60f947a587eb23fa25b447a910f282a434c98586d50502567427580b50886030c2b88575204e123c0ab80f901a614b408d885511d9443e4b3890902ea610a7a5cc4707ca0bc400183ab102a0f7cbfa83df030a06245a083e5276614ec13d80b728ba5214bcf84f509724762623c3ab0006172c40a8793188e5f847a587eb12da247c1d5881516b6339cbe498149e974ecc29d83cd07ba615452c827b2626517449e82cd26965d8c10a97832d725382623c3ab102a311ca5b818516b5311e00187930b960eac40a8f4b0fd625bc44a83e528c60bac9d986f30a765ae4a0a97ed188e09b4ace81e90dd65fa4051910f238e109c14b56b9830a104a7a5d46327661bcc29d83df188e06145a04c4793d20f94175854b0b961e4ca0a97ed2b461b5414081e909d606dc2218115023e15d401688f5089a25b4a328c4686a70eac40a835319453b8e0b1933286a7000c1d5881530de0d4c00183ab102a339c3c986e90fce2bb64b6891f15da0e2c6354aedaf9260545ad43538756205465183ab102a332c00183ab102a61bc1a98c950f261ba43f389671212469c0ba83e526162d6a574cac90e86080a1a9c3ab102a0d4cbf08399000661bc3c987d52d721fac4b68ae91bce35747a58d1295d3000c3c983ab102a61bc1a996b90fd625b448f889f12de2384bf083990faa1ba4bcb8e3515d22bb46b78d33177a1eb4baf984105be550c0f487d10d6a3b8c188825130ba15ac06a84dab0bb16a4c2e579780064cae3c98807ad561faa1a9c35300060eac40a986f100e5e5c9958ca2af2f0fe46d58bbd2cdb0614a5b532b80061e4c3f5896712120fe41d58815234e05d4a5b8c94900f0eac40a880719290d4e1d588152cda5f84001986f0f261f54b5c87eb12da259c4b988a7123e2424415842b0852036c1a98de71ba2357468987ad2f92610416f86b506a25bcc2df435387562054bf083991902000c3c987eb12da0eac40a87d506a638d46998f4b9e9661021a9c0030f261fac4b9882b085610a44b3890912da247c45388f5075620542a591a7305e339c06d87ad2f921f3c3e896f3092609542d5835303ca011c99556b9b0de1e4c1ee8d331a261ba4b5c566d80060eac40a986f0f265e5c6db8a87150a36ac6c68d510dd20e143d687e712de25b44b988e111ea247c415975f0fa2124c2d5966d07be10ac21480db30eb0954abb566d8cda1ba42a58a85150e0bec3c98c15159236c4224868509ce5b8c2ba80d92cd95e5e00183ab102a61bc3c988070fd625b44b9891f10565e5c6f38d5d15422a941c287ad2ebe10ac21487d10926036c12a985d8b5655dabcbc0030f260eac40a986f100e1fac4b7889507ca1ba4bcb81e9030a5e4ca5b94152fd23204136881530b961ce33682bd0e9961768e381b9221e) (ReplayFast.packedGroup 6 0x174cc248c312f1a30ca353cbfb2f462fda2aec6f1102e1fe21f8c2a72b060a9c37f827507e21e1c3fd43f1866e0e644bc84010ffa1eb417183a307e20e14c6d43f192f6247c45384010f5a0b8c1c2975f069e19b4115855d0d4e57d4be48d292f46506c1f88d2c8d4f0a9c13a818e8abf0f3c187455d92f6100417187ad070a247c871833707321ff43ed83a30abe17642078f410aba25322afc3a3081a474a153c2a707a6157a1dbc66d2ffd0a9e4bc926112f6247c1718e2f076e63e41c293a52f9225ec48f89790f5a30dc3c697bb2ebe184433682a68bcf498497d94cc876f38bc17187ad080225ec453835512f2498448f897d272215dc1c293a506a263e417d878d2f765d7c87186b70d4e185430b866d0b560edc0bc81770252217c40f80370bce277ac7cc40105c61eb41c28e2f12f21ff41d1833707321e34c6dd7bb081a3d02717c97b123e38bcc6d98471c25636e717897b123e0e142ec97c9175d38be4bc926112f6247c45384010f5a0b8c2e98385274a0d3c620822b0f1a57d4baf8d310cda2b2471497a32836636c71758e58e2a146ac6dd7ff1c555fc638797f0b1a753545d357e98e225fa2a8bc95912ae209c9249516a95f1c54a574355808e01141aa54cda99a170ac45c70f194d61fe2e48fb12f7560a636484f2aed31e7c3fb56098f160b8c1bf820910d60f54c7288b4a9931e3cbb452c58f1658228fbc91f30f930b6379853b094e127c8fb961895f7502496b4ae5b0fe609a55dc6ff2991293e249883293ab4d0c4c088b91052154496b86b10b85157e3d687890a99153e33a895c87e33484bff8d2a84eb0f3420087ad05c61e34c4583f1070a5e9c3b3987d31b6246c45f89570a96229c215842921c65d7c1a8834f029a091c06d85a90abe19b402282750a9e2b94c2e427585c61eb4200987d114e0d44022834f048e553cc4582850bce208c16588850e0e60a49628275045d179e01a8a4f0c662b2457d454f8f1a0f3420097a712ae438c17187ad070a61f44538351008a22fc215842901b60d3c12387670a92151c1f8988b2de6153c616934313024b5c3878abb30b90fc63c683cd08021eb417183f10ece636c2a583f318c10fc62ea98d30f1a0f3420087ad05c627543b398db0a96179c63083f117c12756c69878d079a10043d682e3070a5e9c3b3987d117e255c2a488a7085610a48718351069e053412380db0b52157402298f907e2179cc24934313023a6c4ea82cab093174cc248c328bcf4e4c13892c50e1e32b22b0c78d21c615742b085e706424222c7cc4010ffa0e8c19b839923a6176420758d387e6205c1e6833707321e3420087ad05c61d9cc3e891f0bcf1e341c290e30aba47b22a7c4c10bce153cc6958f78e1e346ac45c7ad0a99609e38792d68a9f09c461b454d85c61004c4542a79592386a14ec29d054e1b5a13bc6110f1a25f44bd8979272225349309323297a153c2a683b70d0a07cc1058277304d63d63878cb0b1e7040cbef58f18e22199a5cfc70f173d2d4e5a594d516a563b605884bd09e15dbe37c92f731da00b28cad1952b865dbac77c15f028563b622684eaa3fb1e348fe58eb84f60b42c74d54f28991abe2a586aeb1031e34c4058e38036638ac68c3af26821fbac5ec71131791abe2e586aeab83048c03c82248d5f634435386af2b821f9ac73c76f0d86171abb0c7072ec1639644f830e95db1e3457658e380ce048ac70c26725415246308949128c911b62368440b1bf013402581e0b1bb5dac4ac9828b1b70dfc20082e30f4e1f6cc3e95513081634e20082e30b8e05d4c69880292771da449d58d984e24b1210ec21d294d635e2e792cfa7ea4b3c95454c5a4c2209ca6283aeb1ab058c0a158bd8dde62f2afec67d2bfa5712bf8c4ad2fe150363c6940cb1a7498c1db58d18faa252c4a6897912da545ac67c7a72641633638392eab197186c34c8fb6b1934e8c9e258698f8661a28fec54923f95966170827104120ed4b2c8314b18f1c44c62c7c328a1630e33e86db0f4e1e344be897b172e4e4448f82fd8c5a0bf43e74b978cfa18443d387d70f1a25f44bd9391123e2e5c4a658c1a4ee246ac5fc79f07e61fd2c5ec68f0e9562ee36582b68c7f1bbc31f5517aa2e1f9ac5cc44d088157de92492772bed62de37a82b68ca71c2c329577585c2553cbba95b6b16b25b4a28c7ab0b4e152447f891f0af6514422758b387b25492be2c4b3281d5f0e11097c32f89031607180c4b1630644a0c58af8b9e4fd217ac0d12d410bce17982f4b15b4cfc3f548b387fa22ca8fac4490b4e47d2263c6d5098a131cb3c802cb1575b3444858a98de220443f958a788224842c52c70f30f5626e376989aa3a35f2c8e858a3807e00ec83158a1a4c21d941cd589f8daa171ac4ec03d00760ccac4dc70f095a554ac4cd27710d55eae0af97aaa8c71ff4a31447388e61f0438c9438b12f5024401589592e24fd297ad2f5124d624e74d897523296246ada8458b11f099ca43588da11248fc2b59226ad735ae4a0c47678fae1d9ac45d54f2eed61462a49850b1134cfc43487eaaf2f1e34bcb588787da4c5a96ac6e125a96146c2897ed8fb64984bf658858f864e52c41c7070dba5132c40c67d2b8a159c3e655c1ab82259ac3fd275269d57d61fe87a70fae0e2c17083cf2aa257d4c3ec8b530f91d9eaa88767129a))))) (q (q (q (ReplayFast.packedGroup 6 0x250c2b3891f25895d6e3fe80029c8b19d43378e4485130a2426d5759b186633ab78c7a73101458e8df938322c55afe49395e31f055ae624c8478a6cb1bd49b256378caa601ab04c0ef05b5580e1478fe6ab870e2c214559f8a7613d2acac4a52de156161c5878f0f9d552e38794368ac30b142b055018f4e1ffaa68c805299b25944bc54c58f66580aa5ec8270fd94d861229360a96321844449594a917020c05e40c981ca557cb1b80c8a90b127c01f804b01ca4d42a2fc1f12d7d508e3c7889f123e550cbf294c8a727107c8eb519581d60b6a7aac64d23c1368600193e29547368455182a707da32526d0c00315460f343c6833707320e141538ce90faa3d447aa91951a0a3684c20896d0fd6172c2e98daaa32b0e147a887d5079a1e341f49195308225b4a2d87eb1872172c2e98c42a32b0e1469385d323293d563ea878d070a169c2a497c9290a2564682882707d2516c6004aa39546000c3c6833707320e141538f5523963d449c982df07ba0f6c6dc8b251652315413d95cf1c6e152ca67948528be243444d89271bd224f48f682010ad20c4a9c9caa31a92296452a82a71a0a0cdc1cc8385000651ec8cacd330b9647b2551c33707320e141538aa3232a341452a8a590ab234cc2e4800323d9465655183370732000c9408385054e4e4c3fc86c50de2179c6d991951b614e4e001939317ee310c1ed91caa72717248f64aa38f1a0a9c3d6942300064e4c9408d8d15462a9c6ec947b17ee18446e88c210fb2152c3a9c3db0ea5508e9c98d12a74f12dc29884eaa727000c97445598ab2179a9a9c0b70e02552c0c483e904f64c4c49e82612f3e07e49a3d6b929c14cfe298871526494cde414989492c31bcc4b053238bb238da98fd585274949ae25789388d53154435451d98c32632a83dc6ef2fd13eae3d898269f071e5ca5e46538f5e194a7bfc793315d3d2e37997829e831b3c7a54f278f2e4c8a4a7c6e729a1179e1f6819107921dc42f3894e9c5f011cacf4e238f16508a17fc78f05fd372637394d104124e9a619c6e70ce25344618d5c328352fe665e8cdb08c232c25fbc6ff2eb12f263dd9336957714ec27884f52b1a12e4b84961893bf14ecbfe875092c314ec3a749138de61d24793874e9177147427848a596ca17245b0454780f6151a434c1fb0481215633a86711a6d20961f997688d6f204ca19457f809201142bf46b58dee4762353c56720f5179e36187fa8a8f01cc2a2440f922e20921f8c115036d0d460a5840e854f151c1a882e30f5a0e141fd86b707e21774153878d10d2179c2eb8e128bcf0d441fd878d3159151e1f885470bae0f441e983cf07e209d400185dd054e0e143c68d311882384c2a485a726a618447a88fab1c525c1c564454787a60fc413a80030bba0a9c1c2878d05c6152c2f28baf2f92169c4ac93532ed63d447d58bc902e2510c2d942a787e2175c2a3835105c61eb41c283fb0d6e0a9c1f888110de262fca19975b0bba3484617977f1c1d151e15383f10de220441e687f8881f03dca8043f187f61e341f883513112179c20782750006151a207c27500060a9c1fd838507460cdc37885e70fe61e7c2ec8399081e475a2f3c3f106a209d466543f184ea0f4c67480030d690a9e1f885d70bce0d441fd82a70f1a622466445e787e2175c1e982a70bce33241e9827500060fc4153838505c60e8c19b86a70bca2f2420593488d4f1e34c6e45e787a60fc415385e51799158636f931e87e30fc42da82a7103215842a3c3fb0f1a09d41d183370bb2174c2078e231f0615242d3935287e30a9c40c827507e2158471b43f1854e20641fd83850f1a09d43d682e32f2e152c1a883cd07a231545e985df1c465f244ac987f0bce37a40ba97a8854f0fc42eb82a70d4d0fc613a800307e20fec1c2878d0f5a0b8c35a86b710aa50cc45292612fda522c2a381750ba649a470e8e211be222ec6e448a58f1a25642ec85d312c22f0a42ac38504ea0a9c00186b5066e38c49c989df18860bec1cc83f523951ad61e683cf07a21fe43fb86ff0f3e3002153c38504ea0cdc15383518a960fec1c2878d0f5a0b8c3ed86b72fda22944608351085610a406d96f312260ec445a894d0d6a170a153c003079a0a9a1f8c5d515760fc41fd878d10aa0f4cc44485584ea178471b456187f60e143c682e3066e0f4c99f8855298a47b490289590ac20e6255dc5e12f2e09d41f885e317a5277e6218abb1a650fc62ea83f092c35e8c71046b78f1a61421f8c3f10d4f09d40018337070a1a9c1e6943307f60b8c1fa83f3073247b435b939318762fd433e89608d6f389461e96091a591a9e3fc87f70dfe1e7c1cc91cb079e52c21f8c54b04ea000c1fd83850f1a1eb41718337054e0f34bf688a5118225641a8842b08525f2487181e301b6168cb79860d24d617842ed852f1b910a9e97487f90fee1bfc3cf839923da472c2e483cf07a22fc213ad34712f6229c20082e30f5a0e141a7822b12f249849d283f1054e247c13a878d2bea5d7c336818f0d6e1da43cf8bf70d4e19c49ca8bf88d6f0a9c13a897b123e063c3c6897924c24e941f884010f5a0b8c1d183372e7a1fdc40b86b713be1844bd197bb1879277e3c687fd183630ecbdd85c9081a3dfa35bc2a712f6247c13a87f7102e063c1c297c90f1a25e493093a507e2260441588a70802) (ReplayFast.packedGroup 6 0x297c5308d692f3e516c60243399532330c29b87871586633c383867d172e2f34a3383392b952b0e13b82050bb2356c54c8275066e330c3d394530ffa1e843c383ff292653ac2d38979158a2b0c6cd8e11104e4d4ca2d8c2e998709dc2ef8a990f0e330ca4985a70f3e32f2661c79f18fe2a6429b879f0ed2330c1fe94eb12f6354c6ad8cbd0b4e5144c3f98509ab7177c13b4d538f3e336c54c8cc307fa53ac4bd891f04ee14dc3cf8671089e177c65e4cc38f3e330c6494c0d91fe4ca2604cd9704ea3582318c2751aed17b64849454840b08146068277153214dc3cf86311aa617b46048d672aba356a6b3c7a731ea1ffc4be87d70c2231fc658985304da5fc2604c1972f2655746044d539532081460687a70a6e1e7c6a98d5b1ada511497a8d670e1e176c6b04d53998618c61028277153214dc3cf8da50c62362c6d494450bbe367a318c79f040a2a646d283fd19421e9c318420584ee17641024cc3aaba09da102d05f1532303413b87a728a60814aae8d52840b2a643d394530f0e14dc10286e30b9e3dfca56896f12da259c1fc939124923c9c3ff866d0e1e31d41948cc3196a5354653505f8a6e2a646e387a728a632226e3c7a7311130366d28c0d04ee2a643d3879f0f0e0ffca4985a720be625c2ef8dc6a0bf177c7094da58bb209da606ca9904ee14dc3c385d90f4e514c3718c0d0b9e0ffca564c0d84ea360c1ff94eb12f20614413979328b630621d3d791286d09de13b83a6979b5bc4c6742058dc61e9c338933b12fa25ec4bc9391123e209c102946484ef2a643d3945304ee2d3a59fcd831b4a4fa460642778ede0ea413b8b4692d71c3c64243a98322627ca0a427795321e9c29b827730760e9e3cf8b5884ef0f4c3cf8b3f153214dc3cf878707a609dc1fe978d17990ca61d48a9884ef0ff454c83d30ffa1e7c13b832907461044c0385d30bf6496c906432995320f341fe832907a61e9c3cf83a70c63625c66443a78f3e2e4a194c6f50f4214ec05b8cb72b3a0ae4301832884ef0ff454c94eb12fa4e4437a83d3079a09d41d187fd0a6e1e843cf87870ed209dc29d80b7196e51e4c76905f08225674ac684f505724c2c166874308862934100819d0cc618c44b586711aed09de1fe8a9929d625f49c8897b07a614dc3cf82fb0ed22e4c2e4940d04ee2eec2ea83a68753169c2a492a4874f37dc701871128a2174c6f7427792fa4e447c180350dca0a143d387d70c221c3c2568939074e0ea45148276b1130f4cc1dd3b912ce4924c1d587f8f4e633ca8d92c4ab43568411958518e2233825a9cb53169960ee1fe8802ac2b0ff4294428991c212b414497f09bdb1aec1444a998a6e585454c8ded12f2209ca6fc5cb28c937b6c288c911bda2d5aa3bc5cb249a20a4a6f4ded9bda557463e4ded95b224be1ff892e9533331cc288a990bb22dfa54ccad9153258542e785372c2a51944b3924930620fe46f64a99a8ee2a6454e983ab0a3614429b96150dc61e1c1e9987f311238d42e5854b0fde259c4848bd10bc64d3c7055889ac2a0f4c29b83fd2772259c92492770a53201440186b30a5137b62ea85d312d24c446f6587fb0a261fc1fe8ce6b0ff58541e998510a6e4ee44b3924919ce17549888caeb0a317945ab5841890614b2bf9d3b10b96501abf2c53b0c195f1634f8750af3f02dc29d97a92b3a0604bcf579d8a9611242e48574aa0703dc0a595028e5711243958f82af2f19bc5e3542b87fa50aab13c7b128a558563cf8ce4aa1f1c1c4024ad995b22d5aa3bc76f28ed528e2a585cb2c29392e337895c9c1f05d42e14dc3ab0e306e079854495b317946734a318a96392a29bc5370f42334229ec7b30a9914de29b89672492370c3d387a110060ffc1fe97e48a6f5e5c7bf8a310f421da460d85d90a7a0fbc29b453d9836176456c87a116f65e5c3d098b317c514de5c594792f3a41a429b853d007e293422a801f2c4e01fc335825f0cc5306ebcb8dc30f4e514c3d08cc095b35e5c6e18f7f0f4e1e843b883e5183662c4a298ad915b6372c61dc7012fe5306e3c387a12f2e370c7bf87a728a6516c60d8c3a9bd7126c13286a29b871da451898410e2e6134bcb87a10f0e17742eb97c51b86173c2e58dcb1c1e368c56c945112da516c61d87012bd1370ebe298410bae17743b48a310e2e6134bcb87a10f0e370c7078da315b251444b68f7f29461f9c6e58c3b0db257a26e1d7c5308217842ee876914621c5cc2697970f421e1c2a5940f1b3a2b1c6f596150db21ba4a8795e91b85503e3c38769281e5144355896d0fcd5f16c2085e10bae17942ee8a310e2e5e5c3d0876930fe61445cd97c5174d61fec2085d70bba28c438b97970f421da42e785cb1b96383c2d3945112da62cc61d906907de510400183d3240161463c387691c1e51444b683d30fd561268d392bd1efd61063d08cd48e731ce436b58078bb2629abf9d6272bd1306e3b8876f316251dc60d57e9a83e3dfa65bc0b70e022aea518c7a1146233542f28b5086530ca4bb64a31af2e1e8466687a728a64cec660897b11fe174c2ea8cb71952152451857e598ee322caae8b50a54b1e1c3b488ff123e15f495287d0af471c3c3ff554b8966552abcbc7a10f3e334ab78c97d12f64e4448f96f0aed71b6c33e976a918f231c4ab55cb8f4e572cc6757838e3a2062bb5c7272fe6)) (q (ReplayFast.packedGroup 6 0x1ac2d945078e2a1b0c2838748937f00f44df53258f660ffc9d04ab3956a2acc0165323a7fe02fa985c083302d4b36212841f23e54b161a28230a54b0404a4e526980a25caa931c0eb01e6567292dd85927c5495637f87faa41b0ff4435505f896e14bc28d49d58f622752822c39923ad38b60c28e218dfe0fac13d95090ff538462e693f49c0f0dbc0e783728ca34c0c49486509bf30c546f9c89f30f937c624b84789bc70b843ca98d09bbf19b44ae4dd18eb61fa24d5c7b513551d9e2a487b10ecd373611b97529b8f21ac6e0d2631f5536f62a594588d7b1af4c134d678c36186434f4d5b9efe4e247c14ca58f225dda5cbc27107b20ff4458c8b1172e1d6caa64b97a5ae1d544584b85a69208ea5bcc6dd0fd12cde335866508765dc2584c26504450bde17b827f07952b0e12e94b4955703ec199832f04c6521a54cc28d1ccd26ae38692cc83371fc40cd872691f715443d892548f3f024401645e984e20f441d7457387fa14deaa798e92eae1fa219ec0fb007a00ec1984205830a5052101d29b0cd637ac33240ff8df6080a07dc7870a6e2a6410287ab0a92169c07f87d9194a1b8c2e594df292225bc4b68967272223d447f891f12122c242b885730fa21f349d8844501f60554338857b2652119419e8865024d03fe47d8d5b0f3e2eec3b480ff15861c5cc26864913562a6410285a70a6e1e1c3718b970bd21784555945112da1fa4a2d83cd166d2b0e4d580ff0f3e2b0c5bc85e11bed2de654c82050f561e1c2d385370ce21f344ac8827135603fc3718b970fd20f342f08aab155a36f4a2d8b3787a6309461d8d8e958717846f949ab8a6e2a6410285a70f0e1e846ad80ff0ed2175c5da8ac312da26aa561c71728a126ae3c38b85153214dc10286e30fd20f346ad80ff0b4e1e845cb8ac30bae26bc4d5945b07a62cdc61d8b78970b356c07f879f1709356e2f280fe8bd303fc2f48dcc9aa70a9c6444ca581fe1e7cbed4baf808e4d825c2c5d71775081607f85e50bba175c5d28537170a03fc2ee85e10f0e08146524b8581fe17742f2879f175d2c3640a93969613111c341862a95d71c4c9924ac3970a2e3247dc5d701fd1e863d584610e1a2b0a2f9c7112871081637194a281ff081407f8b5a86730ce479340ff81fe0814c0a40ff840a1e7c674879f0a6e2a6410287a101fe113c4ac88270be623ec3c394df27720f342ec8d6f15de2bac1538dab1876516c62145f38be637a247dc79f1532081407f844f12b2209c6748337040a14dca3293b907a6354a3d0c0ff0a6e3c9c49188f90892081454c879f0f0e169c2a4946f27ee172499140ff953214dc33e820501fe359c3d08de30ce239343368c2f1c4253546ad8e0681ff23ec6b387a10f0e14dc54c820501fe2e14342d6ab1efd03fe34286710d060bec6ef8b0d161211242a585c90dc63dfcc24896f12da4e4447088f5208a5b8c273979d0ae203fc06c815727b923ee29b8a990ce2081447d8e2d1b8217547024dc19ace14dc54c8671040a1e8447d8d5b1bbd23ee47d87a1170a359c3368205153214dc6e094d5185e38526e0c8fb1ace1e845c282051ab637e247dc7110baa359c3d08b850b9e14dc3b482051532174c47d8d5b1be136ee36a84ea8f4314dc54c867d040a1e846714bcf84b60b623d0c7a1040a19b438880032c311e863d08d670a6e2a6433882051c5a152c2e59871179e4d3c7024bcf8a6e2a6433882050cfa39343368003267d1e8654c85370ce208143d085d917951e861028a990a6e19f43b4866d0f42198c3888ce28f432a6429b867d040a1dbc3d08bce9b4b1eaca1a4bcfa4d2061c5e747a18f4229346cdc4bb0de614ec2754d779b720a9c6c048fb8b4e1eac47d4d6981ca61526b3c79f040a33a26adc5cf0a6e112426586e3040a1e843b7800328ca25bc47092e10a3a13dc9138a4d086e115c22c922f004a01dc9e084fb0c1a53d481b4d538b9617646d5955d1add2e1610285e9194517cea6f85d91ba117a629b8d530dc61c5c54c87870bd2172c2f98d530bd214dc3718a990b961c5c3c394a3281e2e142f78b868be717cc2fa94a3281e36ea2f4c5371aa61b8c2f48a990ed2175c38b8d830bba0f4c6e098b52d9d354e3cf85e5172517a6102879f0bd237a48c68b928bd308143b785e91aa6356c8c68d5f8b962e226adc76f0751354e1d4986e8bd3081465185370bd2354ca3289671212356cc214d538bba10142038d5e8bd3354c20384050bd2357e64b8a990b4e14dc3c3946512da247c8718b708bd317a464c4d53b062354a6adc175296d354e29b86e315321e1c3b4871728ca25b4a2885e5170e2e242f794a317092cfe3d38b3e8c6318c464649458ce22512661cd5f04ea363a617c5a7172d30166d482751ad92f361e983fd28992e5e2248f7f289251ba59fd5cd25892b0e33895fa94c31b8c3d387070cfa2984a3293b92ed6105cbc64a618e0e1e9c4b7896d12ce24cc48f92490e4e1f3c20d8e9a86734e247bf432987fe629213bc29901ae0a52102ca990f4e330c19c945304ee176463a827715321e9c661820510060fe43ff870f28a614dc194896d27721764aae85e314bf0f4c6c743298bb20ca42ef8cb4840b09dc1028a990a6e330c4bc88270bb251945e693b9079a25f49c883390f4e514c3c38a5f099655749dc83cd0dc6371ca2d8b3e94bf) (q (ReplayFast.packedGroup 6 0x1b3c30c86c10c36187c66e8b1f072613bc1918223063e0adc61883271ca130c6674861f0c322c2466e8b1f072613bc111831f04020de457f861b1ee20f4c6d88c8d186236da728c6190c361a7cb4184a71ad113be5848cdd163e0e4c57f86cd0c321b0430d8e511d5254cc75a869f288a12842778eb718aa36e46f483d11ce23d742688f649d6f1b3436084ef0c32186c75b8f011ce23d747b284d118420a3479296831ee93ade1e983df18293ad673e8f0b1ee20a4462a83d318293aa65848aff1d5217ec30d876d1d6a56647db4eb58c32186c24f96db1f6d3aa6754946f2c813aa60018d689ca3337458f86cf0d820fbc15c4d69ac8e3ada58fcb0915fe1b3c360965b2cba56d458f82b9056a099c999953302e23ad47d4856b1ca12c7e1fb8b1f17de3dc266ecb0906f2186430d8d6919aa1b9c6748cdd19ce0f7c7544c3198625e92754d6cf283e506a724ce671dc20a3476e4d699c920fa46b44e4996121e0436783c915fe515436686c103223aa415c96791c92558c7d7931d16522bbc2e68aa69d5327a44f295629c93186430d803d2ac601acb6d4b099c922c24001936a9c7f1ea4abe4d6993ca3d045a04a99aa021b3436786c1007606c499c9639056a2a6462a8c430b9a4c6c6104a99ac724dac36686c11c7e2a647998e6b0e8213c479684d330de37a254cc42715323b72584ce4915fe51545848d691dee1d0c77c4d699f3a108c7a787431ea52c266b483e928aa35a45848a2f1d5135a6bbb8b092d261dd43c0876d1e420fdc19e8331034e047c0d893d11ad25dc41b74f21a7325ddc584969315fe1b3c30c861b07ca3c84bd9935b05a2544403b80eb27a2040434f9356a6b709a495c9357ac7e2dba790d6930eea1e041dd956306de01b4c2a4e498c36187c72493271e414a8e0d683309f3b3dc43a18f74963f186462a8b1f1a913c86724977701de2c24b498aff0eea1b1c36686cf0f021b041b781c31e423e7420882d12cf255e27ced777038603bc0d1973f08213c86367878100e209a42089563079250540d6963f18d539b612f823a9c93000ca2a86c70d824a8a71fcf211dfa0a347364b1f9b725aacb954b0995fe515458496752c9238fa584c03d2d261dd436386cd0f021864360861f16125ddc130822312220dbc58f813d2a992c263c0876d1c920cbc57f86cf0c321b0430f8f9d2a122c227cecf4f1e6610847b84e4995fe515430c861f29ea0fbc5848e3fac763bdc36386c10e96182c3a64e078c32187c01e826126b6088a69fc61b0c3a163c23c4b1f8c36187c99397772d261dd43c086190eda59d4a7a9513065e0404bd596e91c0e4f42585c61b0c3e4c9a57fcaff0c32335257fc61b19ba2bfc58f97770c362c2cb49866d28aa1b1c3c086c10eda34fcb3a94f504c20cbc0af937f00061d2269fce3f0c36392457f87810c321db47ce832d1e020f7469f4f9d9c7e392457f8b1f0c362c2cb4994550d9a1e0430c86c10c3a1db47ce8ea907ee0cc40d8980f1e124ce4c374f9d8ce2186c5858f4117a138fe57f86712d261e043b682011c7e524c30d8b0b0d8e1b343c086190d8234fc104957918a538fe31482011c922bfc58f86710c365ddc585969328aa1b343c086190d8218743b68db707a638fc75483f7066206c499c980f30de115c7c64ea9ad261dd43c082cd05522444a8c836e9c7f080430d8b0b0d9e1e0430c86c10eda0cb479f8d3f04123aa4629810128ce0ae258fce3f28a92c2e5858671163d38fe33686c10d8e38fa57fc66d0d8251543638aff1c7f000c3a54aff9c92000c57f861b2f22515433686c10d8e1d241338f9d1c7e3dd27ced4f51e1a18a47c88f1f893a590271fd4550cda1b0436387490f02186430d876d079a0f7469f8395313a4dfa57fd4550cda1b0436380030e92099c30c861b0c3e38fc57f8f9d0c9a08ec78f4aff8c322c0457f80f304ce1dd43c0877b0c361db424b935726a2594c9ec4db18c322c0457f86c70d9a1e0436083d32af236c2bc8cb0f0ce22c8abc6d5630791392630c861b1c92394c3388e5aaeef186c30f93272aa95dc60ec8410aa331dd436787810d820ad4bb882cd06e61044a8c813903b24f42bb8c6cf0d820ad41668910aed714649595757afb23922b95c3d51e015aae724820918a94ce630f861d267157ee360876d0fe55156a2a80032bf55a66360876d035e1fea723d4551c8e3edab4ac6190c3601dc03a869cad1b1c14b0955fba3b2391e30d8e46a673062c99c4e51ac823e3a723ce470cfa19bc7284e478c32186cbe68e46ab9b1c8c79b554daaf21042a8cc7750f02186c30f823b06de381c2085509856e06aca80d6991dd23b942108ee0a9eb186430f82a3295b0984111549d9dee5a34770549387ca0cb2a43c209189d5156a4380030c32390c30d94551c99521e30c861b0d3151be36686190d82187424e946989e2115aa33c0af25d951660849694a8ab337c3388fb6a8a3129c34e5445894a359a69fcd471a7619c469f54398d8a1b2c3a5543585020654bd9540f81de4d62a06d51912d94bf636e92fc8ca74cec4948652a1cf439c7e4828d21f54ffe37596cea7ef46fc984d211083e44ca968c06f2612100c968825d2aba0e82936c3d30fd90bce179926ca7bb1544a3453318e2a014402584b726614a763d4929ca7431c3ca8053538e2e1eecc26532980ce) (ReplayFast.packedGroup 6 0xe4445488ab110a08b400081f1106a3c0c9ce8483007a09849488f86920f03bc1248047068a0e0c7998ec1002a006c07a81011d5659ac08d8857106a11fc9f6939c838f092402d80571dfa3c0c0f88f011e563c2c6bf8eed110a31b41168ec1066e0cfc1bd83851e6605847bd81010212070c7558ed3028a15dc14d885710b6220448395150b5a0a147c581c70c0e3a340698f889aff35fc74680d31e263e22799c337068a0cfc7608f7b02c2070c09f4f139e163c36776860b1f2135fe7858eed10f63bf478181f11afe0a14a8a95b1060a3aac0d68f5c9aff3c2c776887b1afe22a477e8f0300ae09240e38f7b067e10541c88f5d061206b475541c78d82071ca8892c705a609a42ea939b102e331c7c685cb19c93c2e21180dd01aa3d747c88f891ce61d1c15482d29aff3bf478180cb071635fca8a8ec1050a0b0c7958f0b1dda107406780d51ef63a3473981d92cf53c2e1bc86191e163a340698f892e963e3c3e586071f153c2e30c81c11e1639cc06c8f892e96181c305964e9e173a1ca9d852f2ab13bf677e8f2b1e03036c06b84211dda39cc0d78f5c9dfb186430f94f52a263d74739842301b23bb47c8860b1f1135fe1bc822b024a55541c2838b1e063934a8a828505863cac6bf8f8901b239cc74380d31d193a1e36686c11c8f13aca9d4d7f8c32186cba58f8f0ce219f47c887471ae535e613487430d3935c65848285014935a62138f2a9aa30a44a8a4c6d84920d141164a9983064bb2538c3ff18d92956360876d0ff5279606780db1d0d1fd6b4b969d1e7d1c16338866f19bd13be27783f91e022d6a277c6c10eda1c143f98d6909de295438287f513ca3dd49b586191ae21e043b68d811c8e19b47a993b912de4e44bd2820125465f823fac70509de29545388a730d821db41e687f51e2636024f2c7051eea1c14277861914aa35c4a7a8f851e1a3bf4206470589de186c52a8d790c3235c44f2866d1aa20f346bf8d810dc64ee44b7893315320af43a187051af52a6636786c109de186452a8d711afe36044f2866d1aa20f349dc896f27225e941008a99056a35a4366877f035e02dc0d496390b8e61ba54cc4ef0c3229546b88d7f1b0227943368d51079a4ee44b793912f4a08043c8861b1af229cc6b487810eda302c75f968d129e35ec67a8331035a2a626bfc9e528e629542778c0b1aa219b430d8d790c3235c46bf87a92b8e3d3a75fc7431d7d35462778a5514e229cc360876d0ff636047928d5093cb13bc30d8a551af218646b889e50ce235fa6a8cd5107a610347ac49e589de295430c8d711f023d0c6c09473181627947998f0b04123d3e1f98cf49e6751cc30c861f044e0f9c20649e59ad23d3c2778a5514e61e043b68f7113ca1084799832c9e8713bc52a86191ae21b8c3c88f43079a4ee44b793912f4a18ac1008f9d09de18646b88d690f021db4b1f924519e93e7622184ef0d9a1b040d88faf1cfa13cc26a8d5c9dfb0f941f48efc9e8713bc52a8a7114e63dc4789c3d31e4a354277ecc0b041233d211ec61b0c3e096c11e4e478d8e1b043a58e46986300ec30f861d012e040c0164a5594aa3bf478983e518613c4e77e83e914a93bf677e8ce90c3233543c884ef14aa35a42068c951e860dec635931f07de2faa77eca5507e651cc618cd690c32187c1138c311dfa351c66a820917d5351e5518d469d7f5a54be84c3189de5f82592c61b0c3e097c11e4a55964a3d6452a84ef081929565928d691e7e30c42778ebf06f629547924ebf8f021b3c1e48f3f1862186c3b6833d065a0cbc7ce92851e2530c6026804f1d7d2c966b4861926b62c9400d8067222a29640918ea4964b4d6c4f2cb2528e6279452a8c0107a23c9468249e587b60f3c4f28f2518292c966188b251a920f3c7928db898630f7461847058e0a1c9a9adca330f021b3c9ad83c927320f4c64a53998eda1b049cc535b8eda1b049ad93998ff633a29adcd690f020cf41e9956319293c4e9528ebf9d7e0d147894f3396123cca9abc5df25494c6e98d8eee9ad335a427795972c814c7698e849309223e7a98ed52f1f514c6e76f864d1ded4b9626584569d6f12342498f8a9c9b3c0cb568f149b63186c30f9634986329541ef83d3186135a60018e4d1b623adc27786c70d821d2c8c581691ad139366d88eb709de1b1c360817125ca05c436386c11c994b968c5874a9c9b462c302874c9b63187c30c92e504c6088ca398eb71b6220647db4db18c3e18649728263044651ccb2d831f007a186c726800326363dd41e98db10cde2c3c7928c8ca637186430d97569c9b186430d8e4d1c8619c466f52e5a6361b043b687fb10324b9298dd2e5103213bc1f98398a5cb3adc30c8fb71f223c343148cd49f3b064c0ca92ec9e83390ca438d429e4b1b3c3c0978c9e43075c1e44f0189de1b3c3c0861f0c3a28bc6408a3307f6325497283ca9d6f186c277826b0c32547c34f4ea9929e630443544ef89de515440b8ea89d6b129c58f4ea9abf613ba738c26b28892c7e1348d669613186430f94ac95ff39cc2698f8889df000c2778aff1f6d13be2778b0928aa186430d861f04d6597434f9445094e2c7ca8996830f021db4944860c963f09aca228b1e9ca30f3c6dc4cdd87ba0f4c6824b1f8d8e1b0458f4c318d8e1b343c086c11a0a2964abc8c00963f000c3a744ef9612)))) (q (q (ReplayFast.packedGroup 6 0x46c42b8881022a241c781861b0c3e3e443a3932705a63c541429514800303a47a2861b0c3e0adc00093271e290ade19d8f0303863b4c07c80e91e8a05540e3811b10ae210479582b71ce60a3411242b79e5603a47a281af056d0cee0e18ed301f203a47a28155038e046c42b8841022a186430f8907044e3cac14282251ce60ab415bc4211eb9089604280d70149071e0e18ed301d23d1419d8155022a00cc3ba877f0f021dec30c861b0c3e18743b68309060e3c0c7ae803d120e0894b249115044e0cd41568f2b00fa3e3c1428f151ce6035c0239677107e20ccac486731f0e595c9eb41c381d23d140e18eed038e0c1c0d18f5c838f03a408a86cd0f021b0430f861d0eda0d1c73982b71e060cc40e38f5d2d1e0a444e389c503163e342798bf50b922fc215bc1c31dda0d1c07481150d9e1864360861f120e183c11381a3056d183e0748781022a1db419781c78386071a1a3c1c303423bb20e1c347019e070a1a3c0e91e8a0554019861b0c3e108c2138f911eba3cac3a394f503524c9c7818e731e2a0c240f882d3050a210c5d7433b8c32186c121825704a63e3c7958745094a1a72074cf9101d21814115cf8b0ad23e320e3c1a31dd9070eb948e8c81d303a443e8033038e3c54023828904563cac123860f1dda054c7c4833b038620cc42582cb084a0a141a38f5d1ce61b3436084eb035254ec76996a11d19189e26980ac8c1f3e342b48d7e868f186430f8285051a5514781422b81d221f40e38f1505124dbc1158e8d0c1e39cc04186271dda02941428b09068e3c0a313c22b1d1a183c739808301d221f40e38f150512011c0e1936f0066054c6b88f03048a55da307c26701d6183c15482d08c1f187c30c95131e06071c78a80e910fa214c7ae830b2d0a0a1430780911da603e408d8153281e3bb2307c6cd0d8213acbfd422b81d221f40e38f150512214c025860f1e0608ac77681530c4e00e404792ed01ea25447ae830b0235254636686c10552391a313c1c71e2a03a443e82890c1e08ac776936f1ce6189c14294c111532bfc7c6462781ca4d62307c04b04ce03a49b786190c3e00f4b2d82232a260bec1428e732ae659dc0a58ed328b23b02115c0e910fa071c78a8f03045639cc1a3c3471eba0a44b4243479ce603a443e81c71e2a0a249b781a31da63e3457f96f4845706bc743822b1eb90a267c486190c3e037c06980d901ba3cac7468e731dda06bca898e871eba3c0c115c2852d09071e12e8910838711fc11540e990be03a40e38db081d3217c0198f15008e03a40e18ec102960a241a3882f0c1e22a47c4460f83863b0407b862710be128c24b860f1f1522a606f80dd1e56623c776462783863b0442f80f70eea1e043bd861b0eda17e47c5965127b2183eab78f86868f3b0430d861d08fe08ac7388f8f090e3e1c23c8577128d08ae30c861b0c1d070e0e1822b1e550766066948a83870d1c7bd81d90196035c06d80d11ce63bb4746808f0386030a0eccf15048e0d1c7bd80e91e2a011c01986190c36189c417847f03b1189e367815302ae3bb47c581c32d62102ca0a83988c1f5b6c9ce434784563cac7c8841f0c063bb219dc6190c361c7439186991f1d08ae7c8826702c603a478a80470066186c4a88efd1f1e0e5cb76824b1f16055c41780cb04563e2418fc74705b108ae3c086190c3e1db406e80d91dda39cca89928881d33c5411580e8845b03740f2422b8456054c0ab8d7f1dd908ae1ae8f7b066e221c01986190c3e0a241158f8f0ce6028411681f11e0600f4b2d826304460c7cae48f5d068e3a3406880cd06750d1e026861b0c3a516476983a5191a19347c385190b3611f2115c22b02c6013419b8047110e0d1c08e8f02868f09ac30c861f007a01fca22847f1f1220bc06c80df067739cca898f2a8513091c1258f2b18da3e3a115c163009a186430d807704560914123824b1e063cac7c78e07283908ae0658077008e186430d882f03b319ccb6d8f8e81d30cdc42f80e8838f0d8419b80e9ad0e3b02050c047049620ba000cf91000205640ae8eed0c123e2a000c1c7000208ac12480470c32187c0508b092a260a147398031105e208c9b78885045a002405240a1808e3c0cb3981f12821000611580010076092402386cd0d9e186430f8337068a0cfc7608f7b009a040495292ed1e6607640e780a11dda3a34769951302b203a4b509673291d08ae30c861b08fe3e446bc8f8f273a181475b40e9819e03547468e7303b2023c06580c2800300047768379120e22a41a28ec1068e0cec7558f03061207c40aa966b049208ac0238e5f0c1e071c1c28f911dfa20bc419882326c221f44768885050a39341178ebf0dce3e3c326866f0c4e3e1c780849709323e247c5935d01d214b42a480030ad20a2443b4f018c36187423c8d3f0aee03a47c54efd8c32186c23f86731af23e3a339c47f1d6e121c00acd3f1f0d00061bc890711520d147608eab1e060c240f881552cd6092411580471e66005400d80f502c23bf408d885110ae2214440822f1c9a071c000883524fe19cc7c749078f021db4a7a832f2ce922a675581552cd6092411580471e0607c4184822d110e221443e88a91c9a0e440e38c6d10461a0c7c7400181de071c48380009dfb31b47c787cb1aff3e2c3048f9098db186430d96831f2100067c48249008e) (q (ReplayFast.packedGroup 6 0x1e0430d82672542125498d80c30bca077c2778eeb07960ff464641d3909e3b745858edf012e5814779800d1dee3bc42488251006a012c01f861f0c3a074c733808f005a03d40808eb902a238bc19b83451dca05a48c541d39dbe011c7658ef71de2124476e8251006a186430e808503a620bc9b796e708ad074e76580851dbe5814779815d02a23b9475c867309964ae417d832101560a4477440979dee3bc42488e9f120e399c06c88a9012e05540ab8ee5290a3bca04bc84f1dba2c2c76f80471dee094401a803f0c321874417936f012e3b2c97296f4812f2c2c76f80e50096187c30e809728b200b475c80f51c5e0d2c0e98eea91533bc44838e6701b23a7c77b8491109e3b741288035009600fc36386cf0d8252743a68e49056a275c45494591d72052c30c861d25ca491a454c9d71cce3a7c7659677107e20cc0ab88a8920f012c30e861f007e023c01680e10efe1e0406181db0456044a454d6051de521467728ef70f962142427cef7109e3b9412b8f1f1de2124430c861f0c3a5814779815d0f962144a898b091cce0a1422b8a4d01b2132c7778049248d214636386c1293a1d3466f484f9e3e186430f826304461b34a2e86728f3f02ec3cf8ef8903b09ac950479f80025814000987900021e7c74c964100fa2074ada86c10d8e1d24b278cdf1f4a3edc39196691e6d2076b20807d0d9a1e0430c86c10c3e18743b6845709e2517411192888f3f3c7c000418b8d8e1864360861b0d322c7c3a740bb80021b1c36687810c321b0430d861f0c3a1db405d84f72566062cb2084572e12581403e849d0a4e180cc07961910a251740d78223066656d4b278ea51a79149e7d184fb1f31062e30d84f725663bbc27d879e8177000430c818b0176293477740bb80023c7c05d422b83022a6205dc0010c321874b84884f01761b1c36686cf0f02186430d83470a363e6411586730996068405b81af2d323b547b083c9103a149c7018c8d07b230a240ecdfd184e0f646c845278922034c337881d0a4d213e30c8a4d1f25062e000818b0f3e3c7c4278851835608aa427cf1f1d5e5814421cf9f0ad23e82420c88d109d1a7630c861b0d391e7e78f8ef08d3b1d149c0445b86c236c20c5c18b1dea062c22d80008c1f3e9c2bc8ec688b71b3422d86c70176147428d822b0d9a1b3c3c086190c3e1db40d09699035e06ac1e48f6d1d6619cca2e95470c32187c113879f1e11062e22d851d09060004307818b045606840d58e9d0d3a59023cfc30b19f234741ec8bf28d3b127c2b48ed684571b3430c86c10c3a51a20c5cecb0316034c733808309a6617a0c5c6cd0d8e02ec28e851b007e1b043b681a90ff6062c55f822b03022e8a0c5c6cd0d8e02ec28e851b0c3e18743cf818b0b961a723cfc6cd0d8e02ec28d86190c3601ac034804f15621a7c98d469d83523ba4556956314bd19ce30c861d08ad183e30c861d25ca120c069852511d2211cb6a44799f6e57347d243478c32293219dc34514b90ade3018fa4847b0584a724225909202920bfc4fb2ab5000600085fb1f21000600085ff1f2100067c582251dda056c7c680011d563e2406e823d1da600340d28e8d1ce62bfc0bf8658847b08947768f8901ba1b0436684eb1f16056c3bf8f8d00023aac30d861d02ea171c11e81b114aa079443688470512177c2f1847d1f0e5b5474681db1d8215e4b79428985120a6e2e485cf17750a266af8b92847b08947768f8b02b63e347398aff225508963018f90839b1dd43bf81c7809a01442d041c380d201ac6b340e98096529200acbc7175a11845d0400d809630c2002c61b0c3a37c2000c00101d23d1408a8253049e3cac4838f02800300047c480e91e8a05540028ec101ee003473981c30236215c00a888101be0a247958f152eee08f20e1c0e91e8a186430f82fb06120c1c7818f5d055a089a006c0051d8203dc02280011f1203a47a28155022a00cc30c861f01b2005408d82fb06123c0c4839649044e3cac7c7939d0019005607b80451f1203a47a281550066186c30e885110ae217441a847f273a120c7c384790aee04ac19b8345164a3c52002c0011f1203a47a281550066013400a81c310ae071c0028e8d008620bc9b781cd1e060c2414d811b1da603d4112822b8c3e187401c879e839b00047c481c7006600540748f4502aa00147468043105e4dbc0e18857009a187c30e803d039a0bec08d80f501f200b47698091044b39cc4548658839b03a408a89071e56010c7a281550066186430f9649044e3e3c006c2851e3900160008f89038e070c42b8015009a03a47a281550066186430f81cd1e560014781803d28b23b4c07c811b05f60c1c19a9649044e3d7478a8f8f050a0ab40508e7326de0892002c1c310ae073479580011f12071c00a804d01d23d140aa803306120a6c08d8ed3000a0034a2c882f007221f4739828d041507360748f45022a241c781829b1da60734b8f41c78196034c06c80dd1d1a39cc776808f2b51070e0008f891102070c06f82891e562c2c78a41c380023e2400a80e91e8a05540198835008e3c540e1807d1221070e01980011f1200540748f4502aa20d40248f871a7e08aa00ac47f091e120c00a8f8a800303a408a87810eda000419889071e563d142138f0c800303a47a280011dda35a40e18ed301f203a47a28155038e) (ReplayFast.packedGroup 6 0x3dfc4b392492f6227d2047c9ff275a005c7bf896724923a6c510406f8f265fca00bca1b002e27d40378a21275a1e4c3d3833905d20adc19e83cd011e0de44e086eb28b661ec982896d0e1e285448f8a050f9e5f2433694d514110ce64fd95f513d9023e4fd95f507de27b2037c2f100de0adc19e83cd06f20ce44b39249011e288219cc79328b61532047c08f067228122a6cf7f2996172c9d98a8f3162272a037c07100de0e8451089ed0f4e0e2c0478a05067225ec48f924f0b46628a047c039007e3d2c4ff8f7f12da247cbe4808e876f4b444cb4339a552023e4cb92d11411005e50d854d00e2005c19b82390f661e4c01e803f144228341ff83851b3627fc2e786e9011e4c1ca8b866d142a5f2432197ff158e30bc19c83b71411283637986ef13fe28446178339141219b433897ff142915362a68a0d07fe1ecc3c986af05be27b22a6c54d13f603ec9d4454d8f26153269fc2df13c934f62e5932a99f311242e78bf298db0ffc162924b2f61191e01e803f0df2191a2a6c7b307a61532618d24b100930a63838726984f1c1c9774bf3a9324e2492e4bc78e0e4bbc96f97b097771c1c36e961a964b12bc2e69436963f01149fd4b098e1e586a57fc6ef0c8d2796308937892a31ba4a5e47d389a219623cfc2b72f351d763c986dd29451b3e0ac90668d6b0e2c831469da43a48d42b59080844b1184961408381060334112948a8ce7507c3e9461f929e0f54c64450f8412455a285d7e9089d0e96224925c863f1e7435a42b781f60ba4c4e41d3809e01343c1877706ed047e32c84fb306903a61849070811f1e9c3c995170f9d0016002805b0196000422186cd0efe1b3c3c086c10eda074c0d581a503623b2c77a87fb0b8e3ba41e482b71de213ac06984cf1d0203a408f831f1b160e940478eea863f3ba41ee85cb1a110ade00281d30356016c2ff8ef883a7001402d800103a6068415b8e9e83a7074c02d8e9f00020ade2b68ef483a71dfc3c0811303a60014b4c831f01a6181c15b431f81d239fc00080e90ada3a520e9c00103a63ac42b68fa6856f1dfc36685c70002110c36084eb1f4207a414441d38002074c2b38eb281d300e430f861d01d1074e2b58000800b074c00285f901b2016c77886091f4900160e980d900b61dd43bf80050b42176c3ae82b71de100160e9805b000a0c7c28786730a16180475c46738c023bca287c00108861b3436084f28a17035c02d80010c32186c3008ee11dde1a745858579263637142248e16863f074c06c8f9f0002159c7d0400583a6033406c861b0c3a001423e85191d21074e02d8e67000239ec2b385fd1cf1016e02d800101aa033c33981d32cde398434e8b0b1cfa39a42878e750866193418f8e632e52399407e850b08ce2194b2a450b8a1e39d42bc85f91cf10c7e0e980d5019e3984b9b966e83a7037418f867300021e7c22189511eca032c04784191ef9023e04781d2863f187c339861b264e033c4f285f90a163a3c00086730d3a3a5c30f86192a263a0c31480cb1d0a193457f8267063e3a6257fce931d2e186430d8e890f9638ea54cc1f100b601644468883122e08c4b56837f0d19142e285875c8a1f143c3aec61b0c3a1d7234ec4a50d39279604780cb0a22031a445c88b024d19ce06d89e50ce603747968a992c8a012c01c808f25da2bfc0ef8f2895ff5a6c57f81b11d452bfe092877f0f020454c3b4a99ae3a3aea52fc4831069025e243883480030004b02809694ab186430f8f0f2a263bea4ebd5732e2511a6234882e938b0394b93491184d64cb2483c25704a23d1cb338f06909f186430d867d0cea2bc204bc0010c321874b8480011e3e025a339c0db01aa39aa307c15b029a3b12277c049008e3c5a09cc0210272030a1a3c60f1f2d025e04b8347000213bcb20807b00ee213c30c861d0ce6115a476c5e12ab119ce366945d0d821b1c33986c107420dd4428d75b103119ce9ac874c89df078c30643478002213c33984ef068d213e03e96408ce71b3430c861f0c3a088ca2e8456868f025c3cf884f263a00043398e971d123a0c12b80352aee01241a38e8e8ce7025c339884f82b605647a446738ce6025c3cf931d00021b3430c86c10c3a214442781a528d1214602180970002186c0f2886d10e6211ca9884f72566214441a80351e0e5b5478248518486244477d484f80863b6c7678ecd04ae00d4abb4843ae465a823cfc0dd2d2119ce30c86cd000219cca2e964100fa293426580970c3e186411189111df61e7cb329681263a213cb7b8842909f39fc7568eaf0feb13ecad2479f806600d475044ef80021b04b20807709de19ccc76879f03b6030a3cfc04b000200fc360867331da4bb43c0964128de1dfc089822b302113be000964100ee025c36686190d82187422b84f131da06c43fa81d383be030a05dcfa91d923e6204bc0970c061e7a04bc0bb0002186430e8e812e123c7c77b884f1dba094401a804b007e186c30f8ef10922025cb028ef303a63b84a4e885101be13bc43f97331d720404976808f1c9223b412e967e91db3b7ca8a88a985f64ae2277c0df11da186430e92e50a59074e04b96051de63bc477b804b007e186c30f861d16163b7c0e980d91cce023c01681011d7213bc77297770f960d146ba976b263513be04b804b1de2074c06c8e67011e2c2c072800d0d9e))) (q (ReplayFast.packedGroup 6 0x1c2c01c8ae10c5e2bd43ce83eb152e5cf426cc3cd09b222d61f68a7e87d717242579437136e177c568403980721bfc37886f713b6337c3178af48073175c58e870b07d6276c45a8a970072063c3fc8af5102e18bc66f40398dda00c401a83cd07da29fc13883fd00720a6245ac5d7163a1c2c47183cd09b2499453f44d9806a09c445a8a4b01f6576466f96cd112235c21f5c5d7163a1ebc3eb8613006a00ccac18a4b0f36136454b85d315a2152447183cd07d629fc170933d0629238e2e98ad10bae2c74974818f102e175457a870512522ada26cc5d7163a00d448e818f0ff22bd440b8f8319be17544918ab711c6136248ed58314961e6c01a8033079a0fac53f83fd05c237e2317c62f123a5802317c6db0c5d3b5e3cb905a862700d4019837b05be1e6c18944d9806200dc25686df0a3e1362494c95d12524aa276ac3cd05253b4e95597de90f31f542a58879276118be01a80370cde18ba45ac27105c200c401a8033241a0ff445b88b5112a227c14c83150eaa553a767c54b305d3b3618a93b705313b2637193b927123b22765c7930b96152cc1788f711c200c401b86e909cd3b2601a80370f2218ca762c3dd07a633da115d6850616220442b811a802f005c1154ec1802e3c9275fc01726713aee00b926885e7005c1794eb7802e5e7a61dc0171875156600b85589d5f005ca574ead802e5dba623c017188d3aae00b95ce9d53005caf44471802e11c2752c0172505066600b81989d47005ca3d4ea1802e4dfa74fc01726cd3a7600b97629d33005cbaa4e95802e4d42749c01724fd3a4600b96708b8b005c2e24e8f802e53fa746c01729553a2600b93d29d0f005c9ea4e85802e4f22741c01725e53a0600b936c9cff005c9a54e7d802e4be2261c017098539d600b92f69ce7005c948402d802e00b203fc01700fd39c68cc919709f64052735cfdb051a454204fc09f099139a63c8930c929718443cc82df1295399e00b84a32689086e03e84e52da6086c22c4a11809228426dec7d91b7902a612680a89ccb035435c4de387ae378a5d7c035175d398e37292e09bdb1ab46f647a18f161e82730c793294537163c88dc49b631b4c6d84d9b8dce366a652c6e319492cde3648b369cbf1e5cbce472b8dca1caa6bcc3d51af13936372920296731e2c59c4e4981f64a2a08dc14b0235154e1ef93fe823b091408e403b902200ea236c55308d9391e07d93bc9c5f03eca414e2381f651aa70bc0fb2b7d380e07d95d2865b03ec196433381f60cca197c0fb065d1e8e07d87a29be303ecaba476b8ed61db43b787692db1378607d8e229b931e2c9644abb8de62aea6e2c7d529211abe3c986ae95d31bbc5744db18d8a50ba6cdc3cf2ef1362e07d92448abf0b842af4d7f8f1657f26bcc7992cb1131e36184c69aeb1e3c8984d718dc257c26b4c78f299d1c7e3ec871e9acf1e2c8ed4d5f8f4e5e1259cc7a72f0d2cce1ff97a6958f1504abf4a8f9bc20002530c4352af5297e36f9426823703dc08d4a2f88725c22513ca1b144319749ec4a1b81f65b0a50ac017054a544c048976f2ff5284606e8a5e941b60141e983df165d2826889841d23952816413926105c256dc35683ae8ae71ec42b949ff8f8261324fdd8cf12ea57124fac6bf0d86146a4f6c051009601347f784fb211d272e3b4876f0b41270637b8374932f056c0ac87d093072ce459984611669241649395e31e4d0cc607d833091af162ca4448438d264eba31cc0172b2902a614680a900120832234c03108d1118e0678842817f3f647f487cb1fc9002e42688d7017e002c231432584c61e1419295750c721a8cb6d87111b9922c601880d9106120060f896ad0ce208c23cfc16b2e191d7e03b80750d411a461b694c706e10ad6ace958d09ea0ad431d97208c8f0a44055461f8912124490a45bf8f320f54138861f1b92106c754454d8a9a447420d91088a9b109c9c941cf839e5ee225ec15102510ede00b928328b90cf6881900309f6440219cc017009a4e1a060c0d309f6030218fc7930b96501c2df42b7804a12f493d98ec81d31a443a440718bc211d200bc0170bca265a036c4fb2461005e00b8a2e807f46847ea8291228500f63cc94be805f00bc8e4830b20d500ee37887130e9500e64008890802f00e43cf8017144e0fcc01cc017144e27b401c8a1b0de200ec01e83db138100f61e6967904f60f3c4fd403b8072286c00b8a27063e284401f803b102e47e422492e913fd00ee00b8a2707da0ce451040398e3a27b400b8a27063e2844036803b007a00fc03882d900722704104808f858a44f4827856d227d00e603680710e3a0b6400b8a2707ea6062017c30501d1005e00b871d0e0e023c3c983b7056e191c4f689c124be25bc499889527220f844c1806d0e3a01c416a86dd007600e4017803d058a584c3af833d0cda09cc137854d1422082492e8fcb209e1114b7e811730c9191e38e82b7138203ec3238a21142219f4b09454d807a00fcc0143b78a9a023c00b803d007e27ec4e0870111622844a3f8643144227b4336890512da265c48f83b691631e4c00b8a611441153600b86dd0e0e27ec1ec8271275a22c21dbc5df089e282219ec03d007e1c9c9e2866d3006284215bc06d007200f4038870104f60b6415a408f93fe023c15b83b7002e3dfc4b39249319a282215bc01713fe) (q (ReplayFast.packedGroup 6 0xaa40db4e3d9fe20c1c182905489d339142748e3ca01f1e545bc4ff1a28e419418591c48cef01240238043201d008e0118ff08c3f19dc30f9229090248727c0c0491f0140ee800903b029e410a7fbcff7083e109c8ea46918d2205340ac90990e4642aa71dc4c9177f0094c0443bf877e1e12343d04b178219d45df461f8906187a33bc67f0d0e19dc71d504b8cfa5e5a7f8c027033938fe019803720f136ee3628dba8d2305340ac90a6855f1efc348410581ba01140a68105055d2e360228ff08ce72e445c6867516622e445c98b610dc219ca5c3c0dd03ca21c443988331422187a3d0cb91171a2e2c3d08b8697472e8c5ce8ba116c638fc5cd4fcb81b63f2a823d04b208d41f67c78fcaa03f0374067901e9fcb054c7f24f8f81be3e3a83ac655005941c612782572281412e8208723209541ae8768723220d419e8d98423233d416e21d8474a0a30634016504fa3ba09448a24ff1808e010c7f8503f90fa083a815c04f04b601fa80bd01720d609448285017849e095c82b5007a3ca107490546cf9e4a1b3a7e6c0dd1f9940060aa815302964232783c04b1e0d3f1e00980b89f8b43ec8d0842323213ef67de923b090e48aa7dec491090648c27ddcfbb200203347e24fb99f7a3f1c06c80d31f713f1e7e380cd200d3ef606a80dd019e3ef280ad189083a468a801d01f083a40aa7fbd18f083a46a27f7c14d156d3f960ac814d207d3f7e02580e100fd3f3606790329f9754d4a969016826312740984fbb81aa033c7dd4fc383d607b403f4fb7a32243ec20e91aa9f3b0b145f0413181da04c27cad3b90f223e527ccc2c517b53e4e15e93cd084a10848844f91a3ca109c8944f8f81a2401a7c6c6a126a601fa7c5c051092a01fa7c4c16306c2050a625c67d0cde312a7c3c28d01593e161628b2a9f03010c7fb4f7d81a2035c7dc4f7b804202e27bac0f702553dc606d80d12011270e16289c28263004c09840978092025a7b2c10902853d8637993a69987330c6fa44019912100463a4f5d9b560fec6b74f5981f60c743c24f539ea63d6412a824722e13d667a991670496463a7a9c24904ae094c8b64f4f86ba63527a5c25730b53d1ea4a802c988f0bc46234f458f821682339c78907ba0e2c33996ce9e873d0c7a28fe7099e3f7a7a2c4d109a6489a7a1d21f1fc6135491c4f3fa03213ec8d84f339f7e13ec7f04f2d9fda13ec83e4e6ba18615b485a403f807e4f947354dd1870a31b2205c3b908150f661ec82710dd637441d7494b8f66252c4bc4f2b81f6186c3e195d082db05b407886389e53186437d86d68b5b05442bc85ac9e4f095c01981552b113c960ab815b02ba410a78fc6cd0d8e146a78ec63b2e025b5a78bc4893056149278ac0e7009605c431c474581e61d1425285449ceb07dc32b804f094218ec94d829d1cea5b72789d5ad2c2d15ce17083cf0f2a15ca787c0fb28f93aae9f3825f1d553c3610493c527463e0a785d15323a60c2483a4f0781ca01fa782c70731ed3c0e25b87190a353c06026804f06d93bf6027825f00fd3bee3cb926f234d3be63cb879b1a75248601e892124b93bde148862917c53bbe86590db0e46437a776c037006a00c47e6434f8f660d3a775c0fb05d60f9c9e7453d8f2a0f5c29e4ee98f4e5612772c6f1102e62fa770c4af0b853b7e17083cf075d16fe17085be83270be40c983c49dbb1e2c468891f0c5a1f3c3d6c20106f20cb21bfc37f0f5a1f4276dc7f70ff21dc4a7e44cd8e0e09c416283fd07a25b345259553127e1332599c3ff0f660f4c1718b332a9e259c93647678f360b843b34ed7b09a2c1276ac2e113c93b2e347863e9a731e5c3cd8d389d931c2c3838cd690231bc438988110e913aae004832d05da08e26fcc0f72d11368601880d710692c7636f8933099a24e258cc3c92b461e0417c8eae940b0f5c50243a7895e1c1c97583a712f9222e1628c9c80130ba41964007848e52c442580bd000e00244454af58b162b860e297aa956f0334b9181d8952f09841964a7fa9d63242525c2710e0e0b14c5597c08603184418583012fc618ca4edc11506f20cba12cc259306526de09083308127024c05c4235846a1a4cc4243e387c65e4c13d82eb29761bec10f97f68cb7196c942498d879a2de248ec7d924d523962e694e691c745948ad864d226d22d60188035058a0a4a376cfc31fca15e47f0439784c60e5a1f5c543287900e601c83eb13b626dc37685d915c11bb61ef87930b963b3ca24940487d70fac57085d9136d0fae509803907d600c47658a97016e172c0018fe68c5f0f743f743eb8f5e0faca298ae087d71c2c3d7898d1d5629fc1e983fd1d924b5c57a8979140a292c56485d50ba619b455b892915a100e65098b19006e0fac4ed84d90f5e00e45fb881719be5d9ca9c8af5156e3b5c4ba97a28073284c58c803915c20fac4ed8031006a2a5c395976715e913660018bf687d700e45708031006a00dc1f5800309b2337c16286e10c5e2a5c39584e715ea239494088971da918be0188035006e4ba4a1983cd15ea0a4c9d18ed689b3000c58e8031006a00dc38984d9152e3684974961912c250cc3c383cd0cda0af457a90a127460a4a26cc031006a1cac35b8af487d71c2c01c8ae1006200d401b83eb19be205c26c8a970dda1cac2738af511be4a04b6688b489b3205c26c92e887d7) (ReplayFast.packedGroup 6 0x18de5d191328c3f365c1e78d1c88f310848f7446b98962f8a205c0d701b246d2202cdfb0cde38021ddc40b22f50c767be8fba855f12bc18f412796b2173c5a4409182a605648364015824e02440d28015012205ac2d997410cbd07e68ce913f1dee46b200ac091024e040c0b581230b66129ca2185fb034e5da42f285e12d524fe42eb846b0bf2005208fc31d04ca07e2048c127023e02440ea88ec81231c742fd8127055e17f408f87df20f25aa4b8390810bc24d2438b87bb0352024405b82db07763e4c88843bba26a511c94b866a81231c7415790810f761c5c2fd934920f2534c2f085d72d52049c2f2811f01221f7c86f83bb053e3ca42648b371c7600ac20292b087770abcb838127023e17ec0d485fd0cc10abe08f871d077641e48ca8127023e0eec0d482af099617e42fe85e10bca5b442fd91011f9644c430f803302a607942b6886f10a618dc405880d08f22f24a20944702e239ac8fc8df923bd11e60f2887303fa2ff47de883508f209541608983246118de2fd910126922ff47c28fbd08f10eee15780b7023d0abe093811f01220abcb5480b8855f17ec2f285d70bf22fdc7e24015851240dc9209239245e13ec00a86751739047e093811f0bc21e8208fc673024e17ec38e85e5023e42042fe9349037a0eec2fc90810f761c5c30d87df09ea0abc3d185e1288d0abe27a86f90c6e0d4cb1b411f8bf217ec33984cb0bca0abc2fe84f50bc2511c5e48fb91f7a1a1c91d8fe92072047c918465f893e13d2157c5e50ce6049cb6885fb0df241e42eb85e10bfa17e432f81bd2b1a13d44a9849f0b6605c415783bb004608ec38e94f10fe90abe38e87e1055e1da492b92850fea4b7492147f5a2023e347a980310fe91e8e253943e8ce7179409386730bae2efc2fc85fb30463d0c5a446738bfa178409381bd07da0eec1f483e50ce61e86b5497268ce717f42fc8fb90bf64d242f285d7024e5b442d186730d720a2481b8fe72472430c28f814d26151ae67e4913309a644a21dfc80b077d138606780d51f7d102e1a290b8800f43ec80486b9212a001c8754127824e175c2f085e50bf2102c0b584e110162034b81816b0bf61f7c38e90792d5211aca2085b3216a127c27a81b1016e4ba416d8b850f461a1c76990ab0f412e1637c86432952088401397de8f43470490391650f4248c23facf811f7a41f47e695768d73442484a834521d513862f2840b02d617e42fe85e1024e1384aac970d09e9138638e816b09c241e4b5485b3093e13d405b82d489c317ec9a48bfd0bf65eac0b584cb0b66127c27a81b1016e4ba4a7b8f85141a46648cb90ef213639c424192e280db01b491d4479a03246d43fa91b0881717ec09385e50bfa17e485985e12ab241e438e80b7232a02d423c880d08165b040b296e1094e1382205c71d016e556483c9195036e17ec20544e19dde440430f815308c640cc841901888f317ec09385e50bfa17e485985e12ab241e438e80b7232a11e405a934917fa1ae4b60816529125acc013810b2dc21efc7018b852b6a0dba205cfcb0fbe3e1479b928f2146432c8df910d2d6a138419b840a8d733e147e590fb2146432c80c91b1236a1ae49bb96d4a26b581427050dd89ea1bf4a1984f109721152859c5fd0369420e39190389efb036c7be507d829a0564856506f8d7e60a27e5cfcb20f9405e06880069fcb0d2c1a291d6867f42c484b833f2159049e2fd81270bf25aa42eb85e50bfa06dc0dc816b1ef617ec2d984a71f8b44d438e906e9ef720945fb8f7b02452e8e21292048f430a2c4c14691901a1b5a330cf931f89049e38e869120f2049c0b585b32d52168c2fd85f90bc21794a2184a7093e06c416d82a330722fdc1f787a30e3a0b4c3308ba31e861e82348c12702d65c0c2fd8fe52866049c2f297ab0bfa17e47779079250e54cc0d886909fcb049c0b597030bca175c2fc85fb22691a467c691010d223d0c8954f8d9faa3fa43918fe28c3f420c83041278e3a049c83c85fd036a39148ca41278bf2175c2f085e50bfa3e342fe85e50bc25aa483c871d0bf217eca19928729a644c488081b5104a2fdcaac92bf045202e47e59053004a0084b7597d517923e0430f8fe52aee1a1c80b81270ada42ca7c6d6a920f217ec38e81b52ab244d42538f8d02920a24899903708c6437289ac2892261420e8458723210544c691c91bf0e464902888d1bf221b41842b691ae88f31c7430d861928a211e2883cf9123694136826842720d9440689a90fa86370c6ca2550f38dfa13c2827c14f209d437e04880b8a16b581436650aba5560c7411187850056156a850d5ad29b6050a366c6c10d9a13aa84cc41b21dd416e82d91109e8f58b40c98f468cbf2f2432f94471b75423e08098eea09f0d14003412783ca21bc429886d10ba03dc093811b0ada0df48274f81808a3e02821cb87208655da83cc07d20f1420625386a120f301e42d9506fab0e53c42d9506784d23c1a832d067239210948c7505ba1de1c8c88650558d865232825c6bf3175374e33e86751ba5197ea21865ea0773f9481d4bfd893211ea32fc7df304a2f2482d865e833b09c4b304013adc2004c0ce4bed858a2ff41c28bec9a6b1b0cc2548558e3a215433e8d34a08712342439212a02b43cc80a8427083e473a7f8c67d1a1d38f671e8ff120de0c248a64e45836a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b3c5798b030e0a02ea8e8c0f309463a526f0c6711bc1472613595329f4b133c7d24fad8ace3eb2758ceb1000113be58584ee9d63159c2b68eb0a38b000430c8a8d08922b2a8dec32131c52fbe5f7953d2a7d3ae69ab908e8c1f183c75c51b9800212242458f9ea35b09941964eb99de6054475c51a9854a57fa8d2c64d15993c8612f837291db0774bd5489991da314a39cc98319451cc638988988a231c54288955f0e9d0d063988738867f0cfc1a08f208d231f8c1e086909f0b3e145aa4b6b96e62d741c28b6a86ef14449f7437186ee0dc249dc93b315145e63e592409fcb45e47f290b0a107615c3f948998ea222643a74d999b3242a484191049e8f1f141b941959e8e065401651a38f4e579c3e8519f8496025a8ccc6fd3019306eb82807d1835422e8f7908b06124592790c34b22e50f0e0ee854c84833c841e14239848208e2421c6c5273d09064218240a32f12142459216a31f19747364e7fab3a13c473f83caa3031e0c2d050f9a71a14b2843d83d19bd41fe919907f0ad6486a82dd087247a15ac9124d2f98ae0e2c63e4cf199e234ba3fad05b0fea0c1c82350f58f9661b2824d049231e48d42469218a11b03dc58f5049891e4602792d0f50f9643e2367c6cf1e4a41226ccc15b2119358e6b18d98a09344140aa8159209146062448491244145ae8b591b9048e46028b5c24b04aa45aa8c7c48b092648728b8d74f22e1462613d92f122e32f3c0ff516d87fe1ecc9bd94c4a09751cc8254a7187fa29c28b4cc7f054e324a666c6750cfa333282ad7f918c9412e13d86ff2096415436b4d2399de0e146914d6586f60e2c6b2516784121b9c14c5147a28e4da28adc3ff18ad33f63d3838b05c20ff4afb958a844b1ed41124cf199fa0a9c678437f8f1e0dfa6a2c7892c21242e2a8890a88df1ec46a242378f8661a404a846f046d455eae482d32355454e29d86f309e1170e2e1914da4ea4c426a2c7b31a89452633e8be29cfb1ec473e4afb8e0e2bea8a3c82912fe4e821d3c3a71915401e1388be49e531bc440b87f29c831ec41fe8fab200e25e2705c6131e5122eeaeb8729014612ac45d4afb8f622bea198c2e9066113a62748e409c131e243e64d458f4e3592679ccf304ea3512604cc091c11358e70582a71ac50bf648f878f0db619f417e89e4887710ec04f4377afba0dda8a2c79511f5401e2a49006a2834ee43f486eb17c5242e259890aa27f1e24b0894f8a27b10748994fb79f6e1d3a803c79b200d1ee63dc82e3129944e61fe963d100944de50491f2a09f03448274e718d861b243a445078a0e6392625cc4b1ce24524126918ea26b54ac3789300a263138406690089ce309547384b7387160dec5b95129968e0fec5a2512584c608825b6cb6d07a60f745af4fbb9f762d5a891c6970d2a01fa88cc49d28c1444624e97ee877b02140458fbe8227568c1de8281022600b2886c6c30d921d32885d44725325a9a881c6f10ff143c62508efca1df4814b0191bea1db0ba419750eba8665792874d1d12f96446421391a4a1331b14365874c882b1054885909921f9437e96691a1083246aa862c103005942d633e8de09dc3154477050b388b2115c03e96b6a10b15b4842508d82a2057484650a982b2053485450aba47e430c2bc922e8ee71dcc3be8370a1371544259949ea12f43a489249398112021c49c509581f65742849c0ed21bd420e0a79092a103127424b84409df71bac77d507d8f1641b283ac78f20d941c63c494d8a0db1e9cadc87cea0d71e2c3e74e7d8e0e4bd20cbc1971cf9401e17083cf2fd93b563ed8ed49fd32dec2248b74972f0f3c1e88c009703048c7424b6d97020f3c5b6487587fa10448f8453f8dd62e5a1ecd261104e0f6220bc53f0a7201fa20ac875082e10548764875a30e1084878452b90ea14aa7e9c0ed01253f26259890b304d3f161ed8c549f772d141538b469b571b0c364874e9adf35bc1538daa9f6f1c447c097c49cef000426a84cf1ced3e56b258dd683171b1c360818b0e913e4e3d383fd05c247dc9274f8f82e24cca7c3d0b9218a193484b402380462efc08490749c6f1c3c46a46938e221a4c3314c059c66301471b4f81894e128c3a84d779aee396a7bec4d102fd3dd6a3b89650d6225e440242efa68645a211bc23700590a0e17682ef05063aba166c2cd059e01fa7a9cb7521a62dea79bc5cb0eb13ca63eb87af284a4cea3acc75924ce1faa78ec3fd191d3bee3718be29def0ff45af48498cb221240ec4ed3a00e44a2754c4330902119a74ec8d308cd39c612882571ea60cd489c4e6b90da21bc42e936f2ad604a259bc0fd2ca90ade59b84f4816302c415b4c3b87de30ea313c0d90c4d1b3e0a986ce9c77035c7c34e038dc63e522d6c4850b5938062e48efa899b1b7c2664df9848a55826eec3d32855374e0a58f749897094c8384c0b81b63e3a5fec2651e3928c6122972e897f12e4c5c446d897e11b2400c6e51461066e3ce819a8df7092c40042b58df60ad2234c0d508d12e8e3808ea8973b1b5474e4b85a356428c1a091908a9b15347db4007a1f640240688006966f50cc24f90dd250d260e1fe8c8291db30541538c0a8cbf374c32f480da5b24b7c61447f5a0d6440a3f0c2c517bd1e8e176832c8f431b6c3708be28e2f44cc339cfc909aa448a32fcddd1bad07e68de81f91fa5) (ReplayFast.packedGroup 6 0x309cac1844f183d31ce6398c5a88d31c1c37083d104e211f416294711ae210a4394842d049e12440ac846898e71ce46398c968e731ff41ff873907da2d2498b8c6e9d5f4f2c51347ad8f121e9cc4141478f4e42d474d410b828e042c757429592e620ac4b78895052a1eb4214484190820762763c6eb0fd102563e180949d87342c2668d3a9d830e2c8d1419b9ae208040cd4d7f888635fa66bd67d1fa93336666870519ae19f466c4ccd99a233346674db18a5e1b14c06932f016a29342f18db087f729c41fd4ebfa56614bcb7f400b81a613ec0054eb787f253845954eb58dd21b8c6ea4eb39ada38cc1538da89d6303ecbcc4eafa54a583c1974e9d8dea200274bd7fd295a462c1964ced87ba33b25ccc69f0e9125765cc8ba512ba2ed2748c70f29a139ee3d3945287f732041fd8c949b971ba43718dca80df0f7c0374c198dd61ba460c4e798f6232d273bc5df192d354e63a8d53198d39d61f28e2e9c470a9c5ae434f8702092c1a74e07831241426c1cd83124d2e6e3368b9b31a61a1a6c1c82912fe543a6b7cf9d1989359633686752d7931e61fe8c73879e1d9a445c88b17b511ce6388c7308e631e2691d24b1d351a46c75890682e70dcc0b98efc80030004348434180020d0267ec001226932ae0008f58972700047e94b7780024252141c0010505008e000802296330004ad74b0b8002428257fc0011e252a3e0008e7481270004049429d80020a72192c00106490bce00082f2819300040644a5580023aba32ac0010ca9292e00093de945b0004b774a278002388a289c0010a25043e000810e92ef0004b6c485980022162483c0012c45240600095ac91670004a6d4879800225da427c0012555164e00085928b0700042c1480180024a5236bc0010dad1e1600087848f0345349b4477f81f6085c57f451180021c5436286d50a211dd636286cb0e911db66b78e348a370ffc5eb400f91de003a288c5110a350efe00087df077d1b364808da4832b58b40ca46c78f520e3433d87ce8d8319b4285463197a2169c5d8461d8e1e1c2c655461b8c62394a30ccbad25522e82307c5a716ed16863d387ce8517122414545899aca348a11cd2b1047114ae1e78cfc8a4f12c488544ef902628b2274c0a3226113761e988b289530f3c7c9447d87a2292a23bc15b2151116e26e9110868f173496d93210eaa12bc3b093370b750c063cb880083f30ac40fc41cd8f320c020e1c7e31631062e3c9887880b7126c513401787de3ada002c1e320c9000600285fd0002005c02d4001800a000436386c1038607340c581cd03863afc00281e900021b043b6845b0ace3ac473c81ad09aa1fec760834688b700140d58eb0868f3da45c983d30b96360a145c4d101b25bf49b8852c839b00143018fb28387001400084430d9a182c3038fac83171824303818b0e923e9422d418b8c36186434c80050c12181c253818a817718a4578400d9d3a208a002c00d000a17e400bc0010c321db405d81c30a76005c2e784491e522bf20e1c0bb0386014402780010eea1b1c8ed91f7109e159c78c8ed6817707340e18051009e013430d8faf1e363e5c1a391a4800b00340e186c70d8200143a485fb00b7000422186cd00a201340e691c5068e11dc00bc051038607348e2804f0c362a7454a85a71e310016006800108861b3405d804d000a070c028804f008200dc00b805b051639dc2678a551de23b0c0a6904280b7012c0288f1f0002110c36681c31f463a5c26785271515003600695fb0bfe0034afd85fb0002003430d86190eda3ca434c86c10ff6016c7d4800108861b3414584778ace11da02dc00108861b3430d86190d323e847d791dd051613440d88e7a801b016c2fc800c88b74764145c61b0c32197c6ea87051bb5016e14586c70d8200342fd874900b6000422186cd1d7e13a48ec428b801a1b1c30c86c10c363ad4a93869880b7003400bc5fb1f6500367d685ff002e47c438e8001001a3ac414585a1000a46e400085671f3e016c26790f885170a2c03d861b0c3a11f202dc05b0c1e0792006c001002e168400084431f5a47c438e8815002e14ac2c484a90d821b1c3a686cd1d7e13bc75c8b0b08b61dd43c0800d11da5eac1b781db1d2203acc7044ef89de46e430791f700b6000401b844303ca410c439890711b21dee267852c8b13000430c861b2d0616242d0c5671de5162600085671e5e10942138f6923923d22006cebf001914ae758801688ef133c7cf445b8bbe0a2200bcfad0bfe3bd47d3815b0002122c8f8871d0c3618747d08017051601ec22d84771d8e11f6080859b2ae2162223bc05b0002186c30e847708fa15dcb798ed9034a39ec2688e6b03c911de02d84f70a55116e759800085171dd43c0877b0c3618743b693d90bb611da00bcef51f4e056c000848b00b63eb48f88815006e110c36386c11f2e477400b815f1d724ae419b82fb05163ebc3a684a91c0e2c2c784945f1e350a2e02d86190c365a0c79884271e9a4724b33845b1eda3c2478d828b175d005e75f805b0eea1dfc76383470b425bcc76c800d801a005c78f85f689d3186430d84e9151e173c2e58dcaa3ef00047d4c5671f5147c64288faca3bb00047d38eb38ad63aca7d6c0011f5a3eca05dc04d00a2070c0e691c5017618648ed884f151e2be28edc1cd0386014402686190c36)) (q (ReplayFast.packedGroup 6 0x43ec06281490246566c0f481ab035a209418c82b10a2e46841e28a0c817b002c00a90a31e7617f487d815902a646448308101017a002c2fe90fb02b2464400a90a302a641840808f4f25720c8486f40c582fe031487d417f802a428c00581d1127902f62c880898b0a25da005c0152146002c8dd80892da2432a044c00b237617e404490fb001646ec8df8015214646d406e8d71045a162c7ea886d108e02f40bf81db2d4240620bfc4f702ca0504aac80292dd63cfa05ec08921f646fc8da822d10da211c6b88fd501ba005485195312032076cb3e40898112002e00a90a3017a41840bf85a300162b820bfc0bd20c2168c00590fb002a428c05e906102be5eacb6281db2196118c80c40f7894a3bf205ec569237d005600a8601017a41840bf840b01ed05fe30080c5237e17f48dd80bd20c2159c8d791b5091e059c865829b23620d2c0d58fd5006202140bf80a7203220fc422804b01c6240cb9988f10b5a090c2968689265a47021a5c4d301ed0a6e30080c5237e17f48dd80bd20c2159c8d791b5092a10d48dd848f2196002cb7f96af08ea132c80c84f7309d03de0d58fd4818b067c83080bda37e15a4044c5fd237500568df90fb002a17e404491bb235e02f4772829a802b00543064089a37e17e42b391ba802b43ec0a691bf236a08b4436886f10ba4dbc42980c52196005480c92931faa06940d49061234203dc08d96872d120bec18583372322450c0b88396802b05348df822d10e62364437891526de037479c8f3503aa381c1a595591faa134c3138e6b014e569429685770112021c00a87090dc20e6c49a85f712f2259c2da819125521744c598b828697381c0ea814d237e08b443988d901ba13dc29284d319ad031687d814d237e46d406e8d712d6a3f5412e9019018a59f212ec14d08c5031619b812503be46ac5c2834b02e245bc12e839e801746fc8dd8567235e216485191bb237e15dc2ed85df017a46d4306848f0cb2067c8d890cb01fa12f442f886326de002c80c80c52ab202047ea840b2df1216679d810102be4ae407d85df1d720ba442c4659a37e15a483086590ace46ba32cc4950c0246d4247859b2146054402280510aee067c86580fd097a21740d58fc31faa090c31a40bd8bbe176c2e985770c0243ec8df80bd1faa2e7414dc56920c102f630090fb02b646fc06a80bd03ca432c437972926de406432c84cb21d60a6a5cecf3b034a55648659019019e5bcc8518eb90202057c95396b317393b9624e91bf1dca3f5427281a514c246c42bc8c970b9e1724a3097ef2bca171ca198e129dcb056c05e90cb2e522adc80c40bda37e056c06a81e50ace46bc436885d0ad2021483080bd214603f4b79956f0aee29848d840bd9e763ae4080815f017a16542ce8ee4817b057c080815b03ca21b4423814103b602f480c4ee596ee048a703c48f090612248dd91b1235e14642c39446973b2ddc95c493d9e76056c0ac814d02a646ec8c890a320c21dae95281012f560d941ac876b0b0a1e121dbc3b704f60fa417c9315127a085405b8b9d2eda048cb5d84f50a7653c25cec3e904f624f41db8215173a180c65b4b9d83da0fa413d893d29664c5217cc2f9031250621dbc0b707d209ecaa483e9173a4b4c13d893d262a098405b83b703d641bc0dc844d1c0d351e6a38cf480df1bac0374ed98a86590a011d2b9004606d276bc6e92c5e1fba4d9c9a3135e24144d847b5954e2bbc4828b00831726cc4d789a70c261ed40c54e6381d646a26edc0dd30c135c6269912a88d70b142354bbfa0260d147fd4901920220f2038c5d7177e177403844f189ea13c431d981a932f265c1c7842a88bb117433c95209ab335643d383fd18c20f3c170878f0a6e33226acc3fd0dfa3564bb380b707ea2fdcafa8d291ae2205c6964d71a9ae350428e959c9ab357d45fa43e187c200f26a2cd450aa5355e2e484af0e3e09b48f54937a83224dc9294d55acfa6392234c4cd08d1343e93b924907a65852639d2c11cc52fb637082c503372254499819a93cb1a3c9ca9633020d1ce606780dd09fd179e1c58bec8aff279464b87b118e61ce496c897b123e15fc1f697c71a1e0bc4c4385e70dfe09ecac18d551bae3e54be44d55a9ae2e42687cd591aaa169c59f45e78afe5f1c64b87b118e61ce496c8981105625f44998bdb058a309c336865f0f86179c07d8d5707b610a41c58c9e8bcf0fb43ee87fb0d7e1b142f383c90312198ca778784846f61a4028823693cb325c3d88c730e724b644bd857f13ca560c48f87b10fae1524c238d0f1a7e5f1c6eb49e5992e15fcbe38549192e1ec4639873925b225ec48f897d126615fc4f28d57308e3bac0c28b9093cb0b7c4f24d5797e2342c7f88c2693cb1f5c4f2977d17c531ce2bf8739192e31cc1f6855c98e71ec4401897b123e337c6398d0d07165f22639ceeb030a2e3a2bfcc830afe31cc7728d5718e60fcc39c8c970f62200c4bd897924c20dd44e095830db2375460e83d104e20ebc16e8edd19bd355e6398739192e560c77287b1183a200c4bd897924c24e946ab83751382337c35f8dd50ce263146ed457f990635c46398739192e1524ac189c10afe452460f457f8f624b644c0882b12f249844bd88ff12fa24cc44a83d1058a11a42148a9b0f9615fa6b8cc970f621ce496c897b123e25f44998c8318e6) (q (ReplayFast.packedGroup 6 0x1a8cb9c8add15e2152cc40934e91df01940348051009a272ca3a82db00ce007400f806b0dee27040c797c72c565f0cc71822107425d147a287c10f06270c0b98a7127fa4172460cacf0bbe26d22c0c5fb120616042d38cde8b035d6c028804f00d201ac4808b23160a4aa43d8897b11fe15242c0881911de0194025804d00d2277416d82c51181240e028804b009a42ec7fc84fb216d240600192a912f623fc40348efa8ea5d9c3b486a30cd1230684e84fb1fe522ee028804f0e225d4a29fc70f0a7d22060dc98f3037921663d396071d351c26a3683690cd2129ca69974904ca4bc232cc2d32f9e002a323c68f304917461c2837b18cd16b607680b88b2349f4633453187161e243d583d3140a23044ac8997085210acac2924f01b6124cc3a4517a10e0c5a288c5d916d913a666e8e50890f33746a444759d8a3442234ca1b0f0911463ee8f61145a14c4526851088431e4cb0d440b916e25f429443bd8e0e1b8416282712d9a0f4423e893f11750e6e25d986686970b1418bc2d300150bce12982570e4d0abe3e281c705e50a465af8b7f191a2cbc5bd838b186508ae4808591291107c638383fd08d24bba06bc6e9055d03160849480815718ec5178caa811304040a197470111025e0559029012e409406291bd1fd903160268ffb012e40940338069018a0cdcaed82fb0741031604b902500ce01a41cf40ab83e20f4c0f880d7018a402405581ab1fda06840279013009a3fec1ef822b201a0a4410f9793016e29f46ad8a74852307c41ef80d7018a4024055903703563fb40d0806700ca01a44e494150ada63ac817800b138604c442189d883e3031480480ab03563fb406b8825206e0684033806500d207c4142856d205e04c41488a83282a63ac42193db00150a461e881f1818a402405581ab1fda01347fd80d7104a013c809801f00d608ac4f0900d043e02dc57e8453153e112481740d7818a402405581a103563fb41e68097204a013c809804d1ff6019c00e806901ae08ac8068221222a2fdc0f8829112b62a0a148d50b28320d5c1cb41f1818a402405581ab206e3fb40279013009a3fec06b822b201a01a400e822117ee02dc1ee8a510b9e28da06bc0c5201202ac0d58fed079a025c812806700ca0074034806b050a44947e3900d25d20c2c1ef8a508157035cc718fbf018a402406b9037015640bc26a819f1ffe0ef404b9025009e404c17d83230c8e4032055c0c52012035c0cf8fff077a3efc04b9025009e404c00f806b03e20bec191900d08a20a4426580aa83e3638c06bcfbf079a025c81280512062013c809804d1ff6019c00e8fed01ae40340f88317222a5c9494090390c9a0e5cbf38a4707ba2c1a18bc01f00d611547f6804d1ff60bec08d885711de013c80980d7201a025c81283170296031480483cd00a240c403481fd0c4252ec31d9039049619342438da10d16002c38e960881af0a4411540c5879a078c06280d731c606f206bc0c501ae4034034801d04420a94212800a81af03140268ffb029a0144818804f2026019c0348035048a035c817839b31c63fb4115834b050a215c0988a1120650e6e0279013018a01347fd8fbf052208ac2d640d787363fb4c7180c5809e404c0268ffb00ce01a40628fed01ae138406d8fcd00161084806822b050a102a210c06700d20a94205c13103e1035e17d804d1ff603147f6811b10ae00cc0a680512062013c809801f233e40e406b900d2ada07c61cd902e81af0bec0268ffb018a3fb408d8857110200cc0a680512062013c809806700d207f412281f11aa2083c50888351f7e188481984812e3240ba062c2fb009a3fec0a68097204a0144818804f2026007c0358323201a035c0628fbf052235445d7887f090220fc81794c30159031606b804f2026025c8128323201a091401a804d1ff605340289031003e07f415690332e360312156c4832aed0316062902e81af025c8128323201a0bec0289031009e404c0268ffb00ce0194034806b09c2036c7e681a500163ffc07e80d71f8e0a14a8a887b10ba55bc2fc903481af01940349528812f013c0268ffb177e174404b80d708ea3fb206bc0d71f7e00c42e880512062019c00f806900d60ab480484e90816121c2408483207240bc81984512ada5c24265900d0c422b1c28b440b8ba2013c02690131ff6053c20580fd08463ffc0d39028855b3efc2e8804f009a2efc80982491ff6053c0fe819f1ffe03f4095885d0c0217f48199035091e18d206bc1ab03621c248044097803a01a417d8659201a088404b82ad054a40a4210800a812f01a417d801d0cb2403411085d1009e01345df901304923fec0a78051206207f47df803110b23fb46e9830710c640a4151800b01ae368404b848120725c94817485985f6638a384c423205119662e8804d1ff60c241828fed205206b40d881a720121384b798ffe8ba301347fd8051206215e481a8577265116b6c718fec8a2f013c809804d1ff601940348bbf0a2e3fb4c7182fb2d5a21fc41f8e3b05b2002a28bc30908eb540c6e9440b84920d1458f439b8ada40da1a5c30b02350c860b597ab254a040495c92a70b0a2dda18cc865166d0a6e1a2823b829a54da0bfc1ef047503160248037090255da05ec15b092655da00ac15b149d002e00a90a3001602f48dd815720c204040ae919102b6) (ReplayFast.packedGroup 6 0x247c3d7833d0f1a1f3a19ec2d900064cec4bd891f28360bec2c081c70cce25f449586030bf6019c028804f0082012c034866d0cf619e419e839f066e1404322909708ee0544aed8831106a3fac446888310c60c8c096846113561bec8704645808255dc0a6815b1205140633682d900064cec4c0882b12fa239c3858603009e012c32280dd019e140432690108c8b012c6058fb9066e03ec17d8051003e01ac21783f908ee576c7f58323034a5d14c6f8645136111de02689ed21210cf602880410096013419e8477203e55da333c991102e262a2a7c1c70b020b64001933b12f6247c4be88e70e161ebc301806700a2010402580690822264455f8a510f1e0e84363838b2b0a2404927833d0cf205444dd95770bb21ce42598ae68823192400e8069102e29241c5941b0e322bca0e3c58105b2000c99d897b123e25f4499892b0f5e17ec33387a50cea10440e3854f1252561451c454f80a20134ac28a3b184e272ca3a89c6838f19d499d897b123e25f4495804f009a2afc528854f0f1e532456a95cb14de0de47a387c50f06071a208d33b12fa24cc3f28abf1fa210423f2d58313821e844e18e548f4b2ae458d87a52b0627044ee960115f11e9638e8649003a01a463387a515f21c6637b87188f4b01440268e4b2fae2b4c4ee89cb28e9199e2f1866713711c663ce88068ccf176c16c8003267625ec48f8675089e282a2c0c0030fca1ff4bc182d900064cec4bc86670b021a8c55485d312ca1c62351c5d50bb62b3c562933125b62a322c0c2d900064cec4bc88271efe199c16c8003267625e441385810baa2ae454594790aa627322c0c66705b2000c38586a30d5612ac2c08ab915162354a2e83df1399160699d897900a2012cc7285808d4715dc00187fd0d4617dc4da933113451a8e33382d900064cec4bc882725f6180c02085e3130e2ae45458aad0f121544b108e0b02ea154c16e98df139a50641fc986b14ee14c451c466780060b6433394cd2675199e99d8979104e199c35187190ba6154c4e794791efe2a3238ccac50bbe26ba351cae30ba62b4a333c66715c617644dc466788c24cec4bd88ff1b4916064b28ade88232b542ef89ba85b30b642088003102e01440278581117663c4347866d0cce2ae455f8a5b0f1224bca8d975e8ccf17542f19331136516065588b05160e17542ed93310f122b7456693f11529104616c8051009e012c034806b08224d4c2c08ac1164617542ed8f030e322bbc56b8aa72ea6199c35193f314e62ca4be382a715111606028804f0b021e9455c8b1b19be1c6438389150ccd1e9600d8019003a007c3d28ab30bc626d23d2c7a700a2013c02598cf12f6247c3d28f03157e1bf493e8a392b0a19b433e97e70cd22abc52d8769031e0f34a1147a5940e633c4be893300a2013c034806b0baa176c38c86670d4619b446086df103230a43d28ae6918315fc54f4819a812633a3d2d767138516069a99318882301440258ab116062c142f089f5161e1e9cc67897b123e104498c8b06882324f41ba9585148d0b662c082d92eb62c1458793a112fa25e49c888270f4a104449e8819160e1e24a2d89d31182291c56483ef15e21b8c7bf93e9152923069d0897b123e1e9c460924e927b00740348817160619f457886f70f3a2704403d7672f8510469d0897b123e25f449987a72b0a291c2088b07102e49f41ba8b03152a1b644614411a74225ec48f87a708211e969d0897b123e1e9c034806b0cda1a8440b8b070823230470442d98c0617ec028804f26a6201c16c866d0822205c45d87110d1e19ac3bc893d0f4a000c3c4870f274241b44bd897907160e144138a63146a4ee437183cd1db924f65948a6f15fa1c3c1c2907c882317ec301880705b24d4c033806500a2013c034806b10321a8c4e097672f8e0e8416d84112ea624f2208c04b0c06019403485fb26a6206440382d900d61a8cbb382db1f96019c4e083a12f8e19b40288703127a0cdc780841103ae27c41c5878f067a41b4b5a97cf218d24f61fd840d202a24f41c58385146924f6028804b12790b669a9806700ca0144027804b00d25f9c334866731e20e7c16c87690d7e20643fd83ed07f6103480a90e9200a3fdc3e5893da39a13ec80e4807a6a601440278b230e1e201c58d881719be2454bf386690cce29a43b486bf28ea0dd44ee8935aefa319a48accdf00d201ac33686a32ece5f1c4ee8a8111df5b3449f8c26900f4d4c5918051009e1f9440c88bb31e229a434783ff125e1ecc57c89790f221b8c652882730f61fa454089b913ba0f74bca8c668c5723bc58b45818bf601440278581102e205448a88bb31e21c44336868f13fe19ac3d2890300061c3c3ff897d12f625e49c888ff123e209c4038b1b15f21b8c3c8862b0ace5192403c807070a5d7c3ad916c900f201c52e491592062c3c58288c1160d240603380510096013403482fb07160e8485390a509f63fd2460c7a70b4e514c56685d315b916062c088c091df2ca43ae8aee9183245446086030bf60144027806900d6000c40c890115a62c142ef973911de1a8a48ad3530bba2b32480c8c10c0617ec00187a7274225f44bd9391123e240448a89c12f8e28ecafa8a78922b0134034806b15961a8cc40867d218124069d0897925f625ec48f897d27221e9c028804f00d201ac2ef85d311de)))) (q (q (ReplayFast.packedGroup 6 0x10600e85f91652010455385cf038e01b456b4041803a019c032806900d614ec2978ac1008218aa0e3c06700ca01a403585df137901b6028804d215501062ec89bc803b071c00e806d143e0a1c50185cf2472147c0204287850e2fdc5154287943e019400c801f00d201ac16d80b900160b147cc89e12866114c7a1406d838e007450f806500d201b416d818a80db071c03684cb0096025c5fb9539016e2afc42482d880db01b41438a3286770b1400542d980a2012c7998fe2850f071c00e8a1f050e019403485d928f20b6c00582c513250a1e02881c7003a287c02580970996283c2e59239245e4bf424180d30a4a23a442380c084bb589c56f406d838e0074036418b9386002a036c06d0bc2281a036ca2300d24d4c03586a1143e285c028804b0cea01b404b401d803a010650385e31335007600e81c713361794025809700a201040f498df030a28cc05dc3fd13f9010690584fb241100760e3806900d6007405d818b04ba4d4c0208abf102250cc34f4041803a02ec0c5825d038e01044dd8b1b08120b64537425d96520104560418b803a062c033806500d201ac4de801d0176062c0e581d70bbe012c0e38ac100a250ec7e68b230f121f54027804d15ae1eac2ec8aef27e6154455397e50b4609747cd90b922f643642bd96b5069223f212ec04b038e025c02684fb217a097486d418b8bae17740e380bb0676062c55c8aad0f122694204840714b61aa453b418b838e02ec034806b26a61cc414386f315d617944dc880b26a601ac034869f00ce0194027804d05b2267c16880b709e20fbc1d0837305ba062a16cc04b012e019c0288069066e0e7c16c433b8bca269a16cc3850b010a1e034806b26a61cc438987df0faa019400c801f09920a1c5698aa9192e2b145668789095a1ba4708896f113a09b436b86f505a10a1e2f28410817700740e3805100964cc4c7284c101760a1c2f785f508ed0a1e998806700ca01a40358b23154e2bbc9f982d915ad02ee025805131ca1304283866d266201a403580bb28661ed49a9869e81772ca42fa89ba803b071c00e871d07f24cc402580510a0e19b4c7284c101760a1c58d8ae30d0a2a72143d4eb12f24bec095897b123e113c351412b953e249c57340bb80960144283871513ea013c034806b28661a7c33587690fe500760e3801d0de262fc0208ab91472440c1f695f514ed01060e386f1317e50cc035801f08aa006c03381230096025c028804109f63cb490b856d245d010605d801f00d6115488a921f0082457a05dc04b012e019c028806900d622ec38889ff073a16cc2c0833b246d0106028922b0096025c027806900d61a7c91d8641017500760e3804b012e0fe4027804d00d201ac503931112fa25ec4bc892b123e04ac19e8a23003a2bf402084fb217a45fc1a28a6f11761a7c2a78b0680830144027804d0776251453788bb160d00763d38827038e012c04b83f900a2013c026806900d60074143866d0d3e382445d871113fe0cec27d848f22f60eec124898500810cee028804f009a48ac85e917f0af20cea143c051009e63c450b40418096025c028804f0082013406984fb217245ec1dd814f2b4100763c4892b0fae071c025809700a2013c020804d00d201ac324845d28061a7c7c3814f0a9e26241ab86412456034c27c8f4b1062212c441801d050e450200ec1c70096025c028804f22f61d4400e82851462238ca8981d91fc10a1e028804f003a01a477d822317c6227414388e28c8313ec326917e86af0d5ca90454f8ce225141abc4fb24750cf61fc931112f2209c4bd891f0e1e012c04b806700a201a42c0833d16360d5c58288bb073d0d5e57c87910dc6019c034806b0c921ebc34f875123162f34540840313710cf61fc806700a2013c3d3833d0f1241b433687511ce263c415e918b18620d5c2a983d30a9e506c53e84031361153e57889d3191a5194c58945d0a9d0cf6028804f15fa41aca0d866d31e22c1a095c3f9262225f449581c702562c6c320878d067919060e395eb160e013c0268379070a0e2c5378a5105d2502c7a386451bbe2b52095c1c72bd60fe49888979104e04ac5828789067a0de41c28553071629944e98641148d0cf6387804b012e019c032805120da1604336875126662b249ac412b94460fe49888979104e25ec48f897d1256071c3c4833d02561c3c836866d0c8904ae0e3940307f211743d795eb0c42012c04b804d0c8a19b449495211c12194427d845f02ba42f4ac28345023a457c193921f025623247bf844a82572174442959302550476b56956502391916032806905a21d4219ec3f9262225ec48f81c70096025c033805100d20cf43368ac9074216041c589f08b03479427d91e0867b071c3c487af0096025c02687cf12525484704865106f213ec2d190bd068a013c0268a0b067a3d1c4fc454f95ba173454a45018b9e268a23bc9a7082326e44d193f3135d0cf6028804d0ef24602157caa314e5074e00c801f03a60aba16cc5f11379071e2c081c705b2337c40b8b1a85b316040e382d900064cec4bd891f00a2012c19e85e313ea26ec1ba8410867b16040e384770a9e0b64001933b12f623fc00e8069067a0de41c28501102e0fccac189c114ce088c0044501809e013453782e91e8e2b542308da488ef2afc40b8ab4867b0b64001933b12f6) (q (ReplayFast.packedGroup 6 0x4482188c0270dfe000cc0f409f8e36027c40042c9b02606e2159c81317ed009e26c82c919220b242808cc707fa319c1e783f524aa1e1c5fb976705c20b2c38386ff2a1e44e4205897b12f226040ba893311ea227c930882b1dbe09b43568027056604540db81e303d2618c2e48b9085670c4418a83870712080401a82b3057a1c9c394842d09220374abb8af71cbe2a6a280c2c928ea1e1c3ce85d50bb22f045bf8c670ba60b843088bad0fae1ec42a4894d12f618621cdcd852bea342a164c2c928ea1e741cd85d916f657d45b3439b85920b2c1cd844913f50e6e5fb839b0bb22d22164c2cb07ea1bfcbb385010592141cafa8c8a8a0f1bfc1fa82cb05925d9c63142c98f1a1e9c383867d0a0e31641fe92d7167e35046af98931282535c4bd96f10b5616a428e838d05921b5447a91471d9e5faca2e8a008a0f19f436d878d0f4e1c1c1c595851672359caf9895f04020af46ab82b1016e260a280c2850a0232241fe95f53126356468445019b4657d469442cb8a02560cbb38bf709de141c66f8a1d199e323c50c82cb18c9141e7168b550a030fd42ae44f980d21372278c2f111660dcc0fb805084330e4c10c800889bb1f145bb41c3830a09ec0e144c9909e048a013c0b7256a0fd4aa481b90376009c0f58122898f151c30644c387ca04aa074c7110a8203a2260c70711dd114e1f98edc85971e2c3d383fd079e0b841c5852b09525dfcafb845302b622fc4ab82070852561406d8683059512fe421816d287112b63898e9c88ef5724822445385c20ff41e78df30abd105e3ad875507a2575212ec25d00251046201934c825b05349ba812c876f039c43c434b8e3a0d2a009c013076d008e0098022832b004c0ca4409802647420b6c01302d90eee0098e7e8227004c089439f8026448a0cbc013032d0e7600998e08507004c14142cd80260b321abc0132f7d0d260098fc28387004c0e1433d8026244216cc0131ccd0abe0098a148513004c31c42878026207200bc013002d09760098c3a8473004c2ac421f8026244a0e9c01314a9071e0098eac833b004c26341998026311a0c5c01315d1061e0098ea481ff004c07f412b80263a8a087c0131d4102ee0098e98813b004c74a409780263a4a03fc0130b8901b6009932c80d7004c747406980263a22033c0131d0d01460098e82809f004c740404d8026130a025c013254100b6009802c803f004c03f401d902a0f9400982eb00960074ade87130f7a03ec74687df17465ff42c994dd003e462c3358eab1791012e3898960803b004c175871329ba1bcc00e95a32f260f2411c97fd1d2e1b548c58647065a098416884172c4a0c9c3a4401d8026007417580fb0de61c4c3ef83c103321b5c25c801f0f764a34087855a803f004c3ef87130de60f0436b84b90caa0baca6e8ba300261bccbfe918b065e0cb40818261005a0b4420b821700ee2e6200ec2eb0e2653749cb95c9269253dc4aa962d0eee02742f080131d2e5ff499a918b08f60cbc25f90c480371c4c36b4019829a056c85f4013803a004c00d804f00322b5400f804b009a18044d385d903c2178c56283f91d222aa2027c019003e00742ff85f90bbe176c2e989af134a26ec25994770b963ed40e9401b803e006c9548979104e4bec00e85f90bfe01b402785d90032014409585cb1efe2a42028c04f0032176400f801d0a76014412e8b1080a3013c00c85d9003e006c954897d126600742ff804b012e17e4387851d00a2013496a80830dda02dc4f0962713a1006600e86010bfe2fdc00c853b0315013e00f801b255225e4413801d0bf217fc036860109ee15dc00987fd0bee013c4dd925b0031013e009801d0f26516c28089930a7661cc4c689b4803701ac00e85ff0c0217e4027852f0bc60064144806c8033004c00e8067003600644128bf7024616b40da404f803a18042ff806b003e2ab4b138abf104a013c034406b8baa17644d240658dfa0ef2020c7a70a6d004e0ba801f0026178c0c381850bbe0104032806b07fa1374573819d157d01ae53d909b14ed010600985df030a061c2f1801d0bfe05d400f882517ee50cc02080bb00d62ab453d8a411b8e2742035c9d500d629dc0cec90b1f5501aea799471138d01065628a79155228ec4e78acb09661c3c17083cf0c221b9c0ce401380260102034ca77147257d455c406594f2137456a4013803a18042ff806700ca01a403581c7002626bc02785cb1375013e033806500360fb44128bf7305a2e02020c0410bb2071a020c175003e013c4d785e3030a177c5568a7b158a0ff46e08040809f00742fc85ff02ea007c033806500d201ac02780130fc601b44d385db134a6074414897f043e074e028804d13960fe41ff81d3133d013e00e85ff0bc6075c0c285df003e013c00f83fd2421071e0ba801f032226841fe84dd1376071c9a18981043f53ac4dc41c7a9e651c44ce95831325013e53b954b14f1010600f804f29e651c452089d12b060fbc57383d31bba2ccc8ba8adb023a087c8a7401f803e17fc00e401f8082007a0c5c06500d20b6c0c58a1e811f45dc1a291ca808317944cd401f803a019c00d801f00d201ac020882528662fdc52c812308aa2c0488a89e90412023c0e38b2307425d0435a408f93d201940348b1705b6023a0e3c067009e01340348f2916460e843b88f47055d) (ReplayFast.packedGroup 6 0x9de2e58276840f06ec1d381f30f32081c47a896d066a00143178de8866b1b8c13b42078f3200146f486e3040e18cc468896d0c5d081e0028de90dc6152c3cc85750ae2184418583030fde25b41d28dbc810f06ec1d381f30f3216d41a68625076e259c04380051bd261bc1eb87ee810f0edc4b388f311be0e9c1a6862903e6081c312803505c206ec14287990c4212bc1a1854b0b92139c72f83350ae2135c06c830b09260f54417936f2cee029404383ac87ab001459343b783e60e9c0dd834d2c5200143cc86110a9618a431285b51bd261bc1eb87ef12da23d42b882e10fb2152c41c83a58f8e379a1a6d6bf19450d0e2e683d71dad09de0028de8846708cc41b41bb874e07cc3cc86110fb206ec2a583a5154a2a846108d8d0dce082417083d504e20edc1a193c504ee0a6412a81f50572029c08c883f062a35e444488a1113605dc9c89277107218cc4358445104220dc1a6823286870f5417082090a961e64449889f1daa0c3c3e48de683eb09c41ea82e104121b9c2a587991066208c41f888507ea045c202829911262244468889f1daa49dc18783b510d605e41a182330c6607d4222881a8467192c11944058572029a1fac27107aa0b8410486e70f3235e47668179014d0ede3418de685730f5404284b505710e960f98beb04125afa0ddcca3074e07cc0dd89e313ce035c62a83ed074a05d40018eda874b18448d38e4d1c02243447a8e5f060636f43e38c5281af172422486e5095e1e641ee87ef01ae25bc4b6939111c223d47c184db2dc60cd41038085092203649c241bb83e633e410483a51c9a1cac4918175014623e472f811519d20fb40dd43a7920a328a1d0c3e92f1507ce0f98d12866b152c2e484491cbe055c2b841f38dca172422484af14a6295c3088927120a434cb5f890f121a20a433682510926238447a897109ae139c72f851d01b2055c417887d03e6247438f87031a86082ca6f8d48841713bc378874883e707cc6f6820a862335d46d942cb9aea38c215dc27105c211241d28f0d1242246c20d98988573152c13882e11af20ed445b88b9272220a492e856d0b810ace1a58be2855b0f9c1758edc83df1bc467e83b70e9d05063c4960d28b5048e0918c890bb22d1a091c0af2bc2321c6488123192a589c649882524fa205c4e08c83074e323a091c7fd000632443c680af104a324c0918bd928b6259c48493b10bc23212091c0af2bc2321c6488123191602ec56486c11905048eaf08c871922537c617896719062424a9c93b1190902be0578c950bca2d1a059d7c9282e249a057d5e1190e324462c838b2f922d1c4ab92492552178c642409f8b964f7204acb5f04ea2d72035c3fd16fd00be13c97bc800b560c002402786b60022002c2b305960c44383802700260be411c871d07ea1bfc09180b3015e4954bb394e91c421da43b8878707f206140d081a528424d1c03580052f12462415e958729e24b2c5e79333005a1164121837320a605042bb846d0e36370c400843b0cee00bc36784d92a1e25f44998c290e52197c04f852121ea418a017c71d0d32168c04a809f005e2164633409f8e0e197c04f8ec11c7a147c20240958e3a1a6482986870129027e42a8c66812b4394805905722b24574069815305590016035802707ea495471081230472004c0d094e907f21e1c165976706220804002871d0d3207bc2ed857f0dbe543c4be897b272224cc48f862d185202543d391b30f9d025670c8afb1c4d00160138e21030a5d9c165806b0d0e0fd437f976705961c740358699004e08e4009812301664954710809f00565a7c03e85450342398ca4d81a529d20fe43c38311012a168c42c8c67000a1fd20f7c71d1999025601382cb0dfe0fd400981231c42068438e80b324aa08e4035809f00565a7c03e85452ece526c85981a51cc61a64205406b804e0fd492a8771268e38840c287692ece1bfc09180af016609ec17c82cb0e3a1f7415c92f1066a07bc04a806b1bd654120f7d767004e004c165871d05f209ec09180b3015e0fd4a7492550ed21dc47108185268e0ae497890b3066a0804a108239034a06841fc8787062211c40f783730bee0e8426c82bb0b361c1cb9c866d2a1e25f44bd93911266247c31687250a0e3e544618dfb1dd234621d0c2cb0e3a140215dd0b3066a136415d866d0b3619a215dc201185220344a187a711a218b45e041efa1660cd41008649066e0fe438e83792b6a098c1d0835d257e526cbc0854502922e3401581ef0cd241247e582bb0aee543c4be93910a6e153c2a3856922d5153e820812d2079151e019908d0ad2427a29bd0490a0e38fc34e82551062223411890590ad245f2283c7210e46357c3168dd70b92389a238d767004e004c165871d05f209ec09180b3015e0fd492a87690ee238840c2934705724bc485981a508e256d413192bf2f02151482d907f0e465ed2238d767004e004c165871d05f209ec09180b3015e0fd4a7492550ed21dc47108185268e0ae497890b3066a080411c81a502ea0fe43c3831106e617dc23885018b3e1c22238c4d90b36543cb9c897d12f219b49c892fb0c5a16f466042b9a9e245c49658bcf266658c41b984710281048e01382f905961c741fa87dd209653c4091958704f61bfc15c8261003e03bc0de44d98dbe1b6c7ca90628817001489690470ad6))) (q (ReplayFast.packedGroup 6 0x2477f92b9006a3a9c4178309207d015e0108f67090a012419b80110c2a184c01b96a300c622ac46e84670b4e15ac1c888a91d4d014e12f83611e7a0dac1b38e5d00b2014c1278253021a3bfc79181f7151e195c7ad859500b6017c7af89630446057c02b80770d2a0b5202fc29d033a10fa02bc6150c22025c833801f1ec63a2c07584fb1cde134478b402182ca008402b8f1106c23cf402982570b0a5c0c7b740578042397412482450496015c79e8eff1ede1f142c2858f06b2129c19240578492092c79e97071edd00862c580211dce0cdc30b861300ae3c44118888510da0594008822d2e823d8a010c58b066e185c30980571e2208c4443804700423a9c0198615047a3b4407c881f0102022cad58e8a80af015c77386091ee5017620d8f22809f096c027405786d23d5c1b0841d1e79015606e80db1ec63c8c12d82d880a739741248257049e3c447b78eff06ce0dac23440218042014c7738e5d03d20c82010c0211e7a059472e824304a6092412b824f1e463c447b78eff05b20d9c1b592b90156129c6558f631eb6007c783858501d63a2c02d8e6f1efa3d7a029d2b900423cf419b86170c26014c44282311e220da420e8f5680a700840048f3d02ca004443684271e46098416c822d1ec500860b280111cba1dac1b0813d25723c443cf83930646011cb548f5b1d763bfcb839741006e09140f48f63170e3b9a008c6170c2601740088ee702a605640a68ea71e7a3af4029833706c24ae478895670041014e0088ee7029a3af40a98ea702b23cf40ad8f670292397404440118022014c02a8ebd0296067c7534055837e0312029c0531e7a05740aa814f1ece3a9c57a8ebc80a73b440298ea702963af40ab8f670022397402a80fb03d208aa02ac0110731014e008805700aa014c0a486170c2a06ac7b58e6f010a017c0528ebd02a203f47b3881b1076029c26986071ec502960d58e6f254a07047459413072e3c8c77f828d0105017e0d58e6f010a004402b805d02920c8c0108eff10fe20fc052828d23163c8a010c6170c22017a008c05700ba185c309833700223d9c0ab815102ba3a9c75e8f3d033e04041b083651da23c44118888726de008202fc2fb0646017a010ce5d03563dac7378085014e5b7c26584d31eb63d8c88c89768023008475e814b1d4e0cdc02b805500a6185c30a819f03563dac7688e6f01fa021440d80111076218cb6f812f1eb615dc3cf4139810a04260d58e6e81c7022c061c19f1da1017e1078efe804307a419b805500a6017430b86150c260084745805f01ea04240808ed11d4e022c0aa881f1e7a221c1b082311e21017e19b805f00ba052472e86170c2a184cb0b95a7254e15dc2c28f5f16ee119c46d888d0462030a010c05f00ba052472e86150c26038c09c96172b4e4a9c2bb85851ebe2ddc23388db111a0084061cf1106c23cf495c81551d4d008630b861304620cdc06180211079081e2e48c7326d107ce3c783fd0716357a0cac3fd04e20f44c4d4193832606520ddc3dd2b0a507c928403d8c42021c01e86f30a7606ec25b980d265e29342f18d54839b205c22841bb839a021c01e81f30376000c29d86f309d602d46d582d71ce106ee01e8087039a07cc22181bb102e1bccc0f80a318d6205c97483cd17d64974492889722ce07d61388122837706ec2e58ce8837706ec6a48d1f00de30020ddc0030a96188477c81bb0ae2168cbf281e917a62fcc5a041f3810e00f4310800315750736043803d0c42000c65b41bb91ee23d49c8896d24ba06ec7348c548377035c00983dd1f89035e2748486807b00f404380030cb2004c091403d81ae5f3c04380d7007a06ec6008003069506ee06b8beb079e0b8404380d7007a188477c82091b36224c468889f24ba0c542b6800322c500f63108ef90996350c6278f41162a2c4c373803d2756337a01ec5bf04e20f3c170854b0c221f6415f82c30376248401e8447088a228444d81f5112a49dc41c811922ce4e941da83f5057205dc41f8889046620820ddc2c3057e16fc373841b071221ac0fa88b7088e432206bc6211df2021c0dd86e316b6172c1e987ef12ce49dc484896d11ea02dc38081e92a72073408a81b502ea035cc0e82e11a3d07362e5854b0aea110c1d984f28377001467440d7a3360c7a043c1bb03e6152c10384af0b920014043827b07d2035c4938449121e09dc47091eb14be1bd472c40d78376021c17c83e904f6001410385c9095e152c1d3866d03e6188406b82f1283205d40c691a7121e09dc8f58e0d0dea08dcbab8e5881af07cc3cc82070b92152c22483a70376021c15885710aea0fa413d80050dca12bc3ec80d70cfa1f1c0e68335272247ac7c186f50606371472c40d78376001472d81f30f32081c2e483a70376021c1588ecf050a2c8406b43358f321884308896f10ee3b5c16f8d8085630fa413d80050b92112437284af0a9619b43cc86110fb223dc47988f5272223848f5890912da3e0c27386bf0dea469c10080a302ea0ac4a0c95a305ba1de417888392562199419a866f0f6e35ea19acf7f1ca5021e10381f3037600140438db9074e2a141428a8701ad09de22487990c42243c4868829272223d44b88f830aea0c2c76b4207810e06ec1d381f31b1a09dc10386290c4600146f482770f320f743f7896d113e550c6ae84111729) (q (ReplayFast.packedGroup 6 0x3b9c02f8ea700c63a2c030806d033e04e4768406d80423af402286170c2a12f442f80a1103d018e7b180591dce017c753806d00c60286018810880c7034c0248f5b00423af402280110c2e185440f806310be13dc27d81291ebe15dca23406d80be038c75340638c2e1854991405980b201da030c0491eb6008475e85770af25a947af40599ec6037424780491eb6008475e801103ca21b446980571ebe5bfc26595a509ee511c2bb96f31cd602ac76840578c2a184c2bc84668093012402b4055aade21940774049809203e475340498092185430880551ede123422580c500c101560b580591ec6025c79180551e7a109c3038ee680ab01647b186150c22012402a844b02d60a240768f6b09aa39ba02cc6110c2a012402a8059089501867b18059899e3daa02ac16b0c2e1844030848909023d8c7af80971e460154773805901e2221c4df887d1dfe0834146810880ab05ac04b8f2300aa3a2c78a806c80ab05ac04b8f23094e008475e8055050e3bf479e904f1e21015630b861301da39bc02a8f11108208ba02ac65d010214d43af4049919e232445e888d108e216c024847f00c2122c244848d1ece3d8c7b780551d4e018c07380ed1d1607647374081ae5a00ac8c7405590ba0152031c0211d7a185c309816b050e3bf479e92c51e2101560108ebd2d0e046c19b82fb06f64efc79e404980923b9c464885d00423af40408f6701f23a9c0b5806301b6037402a80e11e463d8c7888ed108120a6c79e406381f23a9c01b88bd01023d9c0108ebd008a0044031824301423c8c129824d1e7a3bfc19192be8143008475e8045002222f401b8063048602047b380f91d4e05ac0248ee71192217446988cb0c2a184c16c8f63014a3a2c0728f071d76129c7af8f6f08ca028412884f71e223bfcb9393e71da20cdc11d40a581023d9c07c8ea702d6233441f88c911a600dc0868f5f014a03ac3e98e6e821b185430984fb08c903e62b68f6a810302042b58ea681df15e475440e181aa02ae0d28e6e810300dc46480491dce020476880491dce232c43780211d7a06947328e6e810321740108ebd008a185c30a8b3701fa15e440d8f5f0102022c0428e8b1cde146407080c68093232401b85fd1ece15ac0248ea6814b22f446780211d7a011400886130c22126475d824300c6034c06f8e8b1e46419c815809d04c23dbc7888f3d15323bfa02cc0211d7a184c2458489091a12047b38f631ede3d7c0b780f101ee05b44df8f111e7a37e477f404980423af402286170c2a06ac0cf8e6f1da2021407e881a804301640248f5b0042071495288d7014a3a9a02cc0491eb601647b380210ad63ae4753405981563b9c0248f5b006e008400881650b163d9476881db1d16010c067808b00b103163028f728157008495280ab1ece5ac40db40ab80424a9403b400d8c2a184c242800c811310d428684e30c7a19740fd85050dad01b62138f3c801f1f2c249800f00a5012602480211d7201dc7b340598c2e18540a180f510365c5a024c165093e5c52010c01100923c44044816300b23d6c01082430496091c7b78f2300da03bc07280eb1dce3a2c55b8e6e804302ac753803300b23d6c044816300923c4402380211ece0cdc00886170c2a184c118888f110a223446e80c504c603e4791810d1ec6123c31a88311cde032c06e80d31f163b9c7458f5f0382556427b8464821b1274079833881f302240628263066e185c30980491e2208c444280ab1d4e00cc02c8f5b06ba3d5c02380211ece0044ba18f63093a3a7c20f8ee6818b0cdc30b861300923c44118888710fa01647ad808902c600847b386111dfe28c414280c5091e124c7b18f6f012e09ac7918131051a39ba054c87d26de1844b8796ff1cde132c05440c5866e185c30980491e2208c4443887d0c223bfc518808906b202ac199888f12622234753803300b23d6c0b18047002220c4065833d1ede1a2c1638ee31e4502ae04480491e220cdc30b86130c22040495c959b05f63bfc1229568814b15ac7b3408980423d9c0448ea7014a15ac7ad40a59e7a01247888249066e185c3098231110e21f40448ea7014a3bfc87680211ece223c49880531ede128431d972500561152052c6170c220c24107408980423d9c79e83370c2e184c0248f11049208c4447893100a63dbc72e80591eb6016c95c405d84d201b202dc4a1001202ac132863b0aa9016601080579ece159c7b540538c2618443e5825709261a32024c3691eae0d8479e836700423d9c19b80110c2618440298f6f0f96095c249868d1262245c4578391083a106c17d8ee71e464ae40b080ef04b63a9c00f83091dfe258c1528e6f0ad63d6c24a849d1ebe3d8c02488b080a70da47ab83611e7a017402d813b027a04dc04b8f6300a6165c7af805701a6036402c405380423d9c02d8137012e3d8c247857700a6097c1b48f5706c23cf41b583671cba185c30a86130c2213743c292b914363a9c77f8309041e21ec46984671ebe107473980ef1dcd016e1b580211ece397402d8b77257201de753805f8ad23daa02dc36b06ce39743b7810d00b6015c7af849b1441016e1b58e5d00b63d8c06e80d31dce3a2c0e08afe80b7032c12f84a51d3e03dc773813301aa033c02cce6f2cfa3a2a02bc0211ece1214024805306c23cf40088e5d0c2e184402b8f5b151e) (ReplayFast.packedGroup 6 0x3d468540fd9a1a03e6002805b17e103d61e68817104a0ff407a8d090bb22d8207ac817104a00142bf8bf10bb61b9c1388d07096657b2077c39b1bad021e0438dd881db06442fb939700024f2c1df40e789a62122072c5690d4d038e3d885510bda259c3f686a50d5650da070c81515d5036e40a8960819f09a41f597e505a20d2405b84a12b3d03361fb8bef0051032e5e0838b16cd03161fe989681875774af287508157465c9118481245902a62ab8440814b0fa40e140a18fb61ee204bc7b30651023e3f08cb881130ffc1a740598772016202fc58d00bd02163c5929c80ef1b7475a406d8f1a34e2031c5c90601018646882fc80b30f0408940578fc62c2a02ac6f309d5014e01e8bc28097422418391ec80930cfc7f24037a3da45e491f4035a6e635da014c035240200a402c4035809242bc014907302963ddc00685fd222600d401b81e510da21bc42e8853128e5a1c08d85770a921e6c16f837d26c6472c44d9707061e094490340378bfa444c01a8049215e00a4839814b00660114abb80370bf247fa01bc5fd222600d402490af005241cc0a58483092247ec90381e510da21744a396870aee015a014c05300ee012485780fd0052012c01b91f8809701848ff806d00a601248578607240255bc53091fa806f014c03091ff006e159c902402980c247fc0298029006f181c9004029806e40a403091ff0052014a01bc053006e0334025403781160124857815110c6217c07e805300c247fc0788167008a018c8d08097240e53ec8a88261003e127424b91f923f600dc2198055233e207c324817f22ed018e42682f480c302240309201091e3f6c06c920509a6021486a96f5108a23c429284f7009242bc41f886101fa01b4ab791fb288e018a044c5fd00a501b602985fd00d902160cf805280ef067c86a406d809242bc029819f21aa03f40308fdb240215dc25e885f26de021430091ff2df64812030c1ab00a70124857911300a6480403090d5006a5bcc2bb857923f648143068a6100c7159c8fc4061a226014c02490af0c1a5ca481481a51fde3f6a029c05323f2127c889803502d60124857806100c64352030c05323f2127c0b585b30bf247fc90281a51fb6134c88980350aee0182029d113006a012485780530aee5bcc86a81a500d9014e2fc91ff240a133c2449113006a05ac02490af029a01b40f295a5020a21bc439824311962364c1f877b23f610cc27d844b20521a04029406d8bf247fc9029113006a3f6c0dc84cf09120124857814d03ca5694082886f10e613dc9b788d92d164a4c3bd9029058227148d04061809242bc0a681e52de639ac86a81a51fb5017e24c80612d71015e19b8049215e5c1c407808e80a73f7c2539206806b03748ff80db01aa033c02991a11fb640a4297803480a703540678fdb2cc640a2025c1ab1fb5012602485fd240201240b081c52d663de402c97ab00964a92024c04923f6167c02b40498092472c02b96d121aa017c839911302a60594029836303ca4ed44368871108e3c9c2fc920723fe129c13296d5003e109c81480e52341012602b96d121aa017c839911302a600cc0b2804900a607944368873108e17e4b8391ff240e5b54508919f04aa40a4121917723423c1c1b0973480bf012408088ed211e47cc19b8a091f124ae43cf917705f60c8c8fc970722a2481c314811c80af0124889920102b6017c0af97ab2d8a076c02b90d480bf480402cc05920e5016e142834a80930124839858b240201662b4920480af118c81440498b3a16547bc810112ee0122029c0dd01aa033c8ff8fdb2e3a40a2024c15f020216547bc8049027e012e26e92b88093077489b4035aa763de414f82ab0a26598a014c1c906ed00860b3801e802317242e78e2a801f099431d97012ad9003602f8f6700ee017c7b3800f001a39ba007c04b00b201247ad80211d7a5c3c0d581a51ebe3b9c76884850632015a006c05900923d6c051800d1dfe003c131806c801f028c0068eff011201247ad80211d7a397430b86131e7a00a40078f6f2ada18ec0158439086a047cae08df11ebe1e1402d848500ae196c46d8f11111a4b12007c04b0022003a014c03500923d6c0108ebd008a185c30a802901ea040cab68ed11ede02142078052811301640248f5b1cba090c0368f3d04ae094c1248f6f1e463c44ab68029151d01b60b4959b02065c2c0dc400d80923d6c02c849d001a09341278f231e7a03cc1ce400d809601640108ebd002200347b78493001e3cf403688731ee6182c7328ee680db00d40248f5b00b212740108ebd008a004441a8da101960e74791400d806a01640248f5b00423af402286170c2a184c0368f3d001a3b9c0788167033e43c47688f1101fa0214a768df8801b012c01a805900923d6c0108ebd008a004472e80d5001a04b47af8337068a0224788406d809600d40248f5b00b212740108ebd008a00440b4816d050e025c77380cb1e4600340f28f5f015221ba025c57700b201247ad80211d7a15e45308f5e806b01247ad805900663a9c01a8eff006239bc0368f6701da13943098a13093a008475e970f04364464aa08f5f00963d147b785791e7a1f2c568406d81da12740b5821b003d018eadd96f280c31f042d9405980b23d9c02fc5fb1ee5016602c8ee700be3a9c0108ebd00c203f4061406180b2))))) (q (q (q (ReplayFast.packedGroup 6 0x63c1628707030e3a6c4be81f502cd05b637087a702fe0ba40b6867d184e114c4a1416d82da05fc37087070fae060c0c98e9b12fa25e44c088951266498441592d50a3a048c23e83d104e262840f880a3095643cc549419387fa49f46c24183899a048a0b6c17f01f61b8416287a707ce50b40b0973d07f23a6c4a0880d12fa25ec499891f02da5f245c58561173505b6383881702fe50b41fc8e9b12fa24cc96a8895058a1b843d3880d0cda250414282d301f60f9cb9e8eeb05d20de41978009040205b4211819f0bf63c920b6d19d0526134c64d40cb858a05b40658b7b07fa348a0bfc2c52eb605fc0c1816f07160f6c691818787fa048a0c1c67d0982048a0bfd88716a235d45a1416f99fe0194761416d9aea19f42608b5e82cf1b841e6819a80d7543cc67806a82c3100ca16415fb1864b620aec3cd031e05741ed8d2918ce19f4696415d987a452461f4155ab1e11ec2a08750803736ac42186f10035053e38e82d282972f440358b7f28662f044168005167904f613884b30fae21acc50934312f21af209ac6cd125904461ff83852345023e047800a821f0b843c7894c82070f4c091410183066082017c3ef043241a438080b7030e00bc1ab40f186f20f34211841481db0e2c698408587ca067c04240a9882a461c20c841f230902161758aaa80ff0fbc168407b89da5bfa03ad5df27061d2a02fcbe3007a310a02cc91f010901468a591610f964592026d795002500b6a2e80b71a6900ae196826b1d610086010802b1f020bac000875101f61f8c016832f0b065c1a016c16b0b0616ca015c075031a0bac01087e301f6160c02c8075020600b4015804d00fe156a026c05900420bac3f180fb0002160c03a802d0056055403d8241253e03240b58785077e013402f812b31ca17da026c16b2e0639c2016c2eb02aa01ec120929f0fc603ec2c18103005a02a42628051009a0efc2fb40a985d600040aa807b04824a7c06487e301f6160c3cf816b068218fcb54801f1d7604049e098e501521ddc2fb977b01da1bd4085407b85d61f8c07d85832d5263aa03ac2eb02aa0f24c7580eb0371016617583331cc606f2010c60d00030084000805900ea01fc1d440218bfe0bacaae820500f650e4252810f01e212fc55580210659043e102807b0bfe50e4252827b2aba198488f82870a763a12010c265004101d629985f68003205400087bf0f761ddc175801d00b201d408781030222202cb9d929f2c5a1b54140807b287200b422095e517fa04f2087c001021e044640595c8821f00043df82eb065e447c19980750f761ddc02c935910165cec94f962d0daa0a04a1c832708820624016407580021efc03a82eb0e2600743f1979307921b1403d943917261294330911f050e06ca03ac0010f7e0bac555819f02420f24ad1807b078a5e4c36284bf2872053c8d6834880031f8c07d82eb0f0a01fc8c6801d0fc603ec17587852232016400086c50dea1bbc39d873f0e6e0f24bb281110ab600ac21e810b026a01d4330410b84463ac203ac0590216007484982eb00ea098c09a810f0052002c21294290ce6325a087c63703f1000607d801d0fc60bac3c280590e2614cc58693cb0c02000400d8e9d0502057202cc5dd00b1019e17580fb065a2b0c0b340598296057c1758067079201643f184dd004e043c1088160804f1f8c26e82eb07924a7c013816783fe05860c6806882bf019c0b7414b840a019e03d806701f60664209814a829f01f4252849d294e4abc196414ba92e0a0413f80690daa01641758189005a42040a580f1026a007a0a5c28104fe525c0c4802d00b203ec17580690daa1f8c2a185ff0b2650e42a6833d088104d60cf8e4904c60cba033c0672cd901ee17580f302aa63aa033c27b03960f04140816080b30bac07d807900e617fc03d86d5050209fc0cc806700d21f040a58135029e3ac4c759439064e059c0b4815f00b1053e17580fb00ce1f04140827f00d2066413d86d5032605fc196814f02d905fe3e086d500e601e407d94b526b205b6a1c832702bd052e17580fb00f6019c3e0828104fe01a40cc827b0daa17fc03980790296525c0b394b526b250e41938189005a057e2cc8440829701ec07d8199082501ee2ff807300f60bac07d87e3253e0f240af816d0bbe104c0a587c5004e38bc2788259034a241cc5b98bd253505b610282eb00f601cc0af816d02dd057e17583c9253e073c0af8e2e82df104c94f4167824238ba03ac2eb00ea0cbc0b8833304c6043a03ac16b021e0bac0b5816700ea1814a1c815784d646b203ac16b094601d42ee85b280eb055c17583c9253e067c03a816b02ce128c209814b0c0a19820b6c14b1e8d059e0aa82d882c314ec0aec5ad0371055eb368403080e0bac3f186070a7608140c2934703721b143658b9282ab099c54b414f81e657fa0a5c393072a007a0a1d0770616455209fc15702a24224bd590c2827b1a5c758413b873247b209cc6fd097615741d588170352420a09bc6030c0202fc3a88f8d19bd04c67e083091f9d03269aa95112cd21bd4064412f9c6200f4721412d8716347a094c0491689047e0c281b8823b11e400541138ba233b4727410d82d2445a084c32b06660ba4b76410599ce332c6518cbf27e633a2080d2e7043d006e3ef801a81cb0394c4640f58de21574c0f8cf72866) (ReplayFast.packedGroup 6 0x6bc0a587f30d86171cb648f4282971dbc0d985c6822302340bd814b0012060c1e6823900ca00140cd88250221052e046817b0296019409c80050012174c2bf81b9037e5794849871683730194046817b027200140a585d3001215fc0dc8065011a05ec09c8005033608e40a585d50ba607040ba8c1b001220940058193058a107ca87897924c253cc60841c18afe05d40df9093037a0f345be82e1173e44e20dfc0090373183494396a91d0a06a47a140cb904a032a0a5c009104a08e40328139000a066c2ea819d222e060c1e6811196aa032e0a580cb022106ce21b8f42833b05ac263419b800a00244128b2d0012209411c8b5f0012209409c80f50baa06545b1419799fe065468c416f9dee064c088894102dd03d600480f501f904e609c8239000a00244128065031e0c5a0c9c2c50221063e5aa82c502222cf20bdc08d02f5060e3fb98e70ff105ee0bd80050012209411c8065030615745e1818f182a36dc1888d04831f2e5c0c78b4083070f340c1817b000a0024412823916822e0c0c7c2bb16dd060e0328bc282f701945e18009104a01940bd8d1325d21bf42e984bb18ce349c84187ab0b4e06a455d84f31afe350a0bdc17b172a08e4032800925d21bf425d908303522aec279844324ba24944518bd1041235d487b8db282f700145a0408d8bb2332c046816d80120fb40c28eda811b17640b0808d0e1e178c6fa8d8f2bea345a046c009104a05b404685d9198d02362ec83fd0f4e4b5c4bc926100ca57d40028d2917ea28fc51e83d104e21b9ca3885e3075e554c68b82e505ce02340bd416d815e0586004882481871164b9880c280cb0024a19403185a635bc00540098012000a006c2c50e0e25f44c0893310564b5488d8c26801300240b6800c8013205c0048cdf001a00c403283fd079a001434d81610ec61ec41d78c352686176c4c09311185505861fe92d912f249844e08edf18cd019e394815905e6376a032c3fd0fe20f3438382712d9a13341de8bed2aae224449f8a9b116e07c2018c3fd001a1fc41e688170012337c383806500ce09c423e84c12d9a1334c6c83bd2aae00c44488a9b1bae10b421493c50cfe1a040ac80d5256d019e002800917cd019640b8009000a421a006c005102e002466f8707031e1e8400682c500ca019c1fe827109825b3426683d12aae575c49f842d085212ccac092d480cf205c004800516ae00340918cdf058a063c98b818505a63bacad18c67044e5df44568c7680cb0034004881719be2d5c0328197262e06146b58eeb126901960068009102e337c5ab818f00ca17ac6d38e2707fa133441685911b9d019640b800919be00345ab80650bb2369a032c4cd00ca15fa006c009000a205c66f8b5700ce301cc438c1107fa003460f85d91b0630fa033c005102e063c5f186110012337c5ab97b10f6625e40338c6706ea1e5c362820518220b8cbdd85d9187d019e40b800919be5ec44bd87b3000a063c5f18b570fae34fc2ec854b187d00360028817031e2f8c0048cdf16ae1f5c93e85d918ce30fc2a5800d180e252cbd8400d801200145ab927d18ce621c60883fd079e1d9c2ef8c348013001440b800d17ca060c0c7800d00ce0a9c1fe8e9b12fa4e440028be30f421e2c33e8b390c5a07cc1bc820117aa00245eb4067800a060c0c7800d17c61e840c9806703360584091419b833a066c601419d870a0ffc59c419b8cfa1e9c156897b2f622f5a033c183031e00345f1819b0a36019a0cdc19303064c5c0914193801a2caa0c1c3f3000a05b400695f517a905b61f6812282cf0014607411197c619f459681f3165d019e4a085e7167100360cd83ed033604440b68285102e063c00680fb1e1e3bacb9e86bf0d8a059c0338185285a3bac1fc817529d625e497d8b8f175608e47708bb680cf1f04513820300cd059e0b3881703360034a1683f91e1e1b64175811102da1e9c0c183851ae63784981418383360034a1683f91dd60444a8e8185102e2f120b3c81703360034a1683f91dd605d407d973d031e044471c8dd5260625e497d8239234e3892006c817031e0444006878b0f1e34da006c8170222063c006816d07321e9c3eb8c6507160f6c8e38c7b199e0b7c3a9856312410036308800d07b634da088c16702da1e9cbad8707058a1b840c183852f623744bbe83ff167225f44bd83cd101a24cc48f818f25aa04440b7927d1b0a5f2428f8d9d1aca3642088c38507fe0b14bd88981105610bc383897d12664b5406e86e11ba20f3459c977d0222064ca1682050825064e1e6818f18c504461c283ff2f622604415842f0f4e2034344818f16721c1c36287fb1e1e1e1c5218a4530ba04420c1c16d03060fe40cd942d032631dc6ba915a8337059c091419382ce5f1c0914183858a059c0b68e9b1282260463b882b0dee063c1e6842907165f1c1ba8cea82cf05b415383fd04e2060c38382c51d3625044be8c7702ce063a0c1c817054e31ec0b6c19307a2060c40b816d1e3a066c3818ec90e1e32b42ed8cb9033a1d9c632419d99721f0c3ee8f2b07e6391c4e0927d199e3274b64944123e9066e0c1881702da3c740c983d12aa20a1480387a725ae25f44bc9261241a31941ba927d0db232740ca891d195a17546624199841e0a4a0c9c123030705b440b988716a905fe1c5907482db05b40c783ed02da)) (q (ReplayFast.packedGroup 6 0x1ff400486f10aba1774389820b04d2013c0748349026e1832027c69f2c9a128430681ad011900fe00d8033800a0b4a00dc02500321adc0048825000a006c0058cdf007e4ba401990dd09ea0adc03e95b5094212543068229017e01445e49055035a0a34622908a8067178466f800b035e06c430685e50bba41e4aac92bf0452534c82a8c4b1f96002c7c8904d006607f41c5908b02326184884403f8032002400d800b009e00fc01280190d6e002441280050bae415466f838b199e112402985c90061014e8f692272b6a597cba8404f8012006400d800b007e3d0c0128cdf0d6e2094002905507166244025d1ed23ca134c7ec403f800a222a012c0090032179438e801f800a0b4c7c2800a80330014029816100320194004801f25d215743fc87f70d7e1da4014805f00f615fc01285af009600fc60e83db1a1900fe7cc800b27063e3cba4803e8097009400f816100da220201fc5b5009e199432f91ef22ca490418288a4804b0064004801f25d201ec2a5805300be01940b0855d000a012c3ec860d03da0094046819f1db603bc0a5806b12f62e443d3806101f1009622b84592166009403e80b92c1200fc5ed407b803e002403281610aba00a43fb87690ff21b0c35f92e9000a012c0438f4300f64a1c22c95dd2166198c306807d2b6a582401f800b023a2f8c382846b1891021e00f800900ca4ba4002806d035607b405c802508ae17f4046406d803e012c0b080090c1a01b4b2f80eb0cc101b600492e9000a0444742405f8aba00249748005009605840f4860d1102177c2f196a91d0a06747bd401f800a014c025816100ca002402f860d003e4a1c03685df0bc65aa483c857f04524afc7a181b12a76021c05c905329a6465401281fd18963f2c005854d2dd63e4482681dd1f7a40044119577108e40240609126810f600409f406d96ae007c004804b00be18342d183ed00a60064032806d09523d4a036c05302c200640328b6721a603d200fc05f003e0024025860d056e06a40d88b570012012c306800502c201942ef9079257e01b481d8087027e1534a698cdf03be440477784632575021e83c813680db177c83c96a903ba05942a685b3185a0b6a00fc0090096017c306800500ca05840368053003e177cb549079257e021c168854c810f18342ef90792d52168c3d383f929d625ec48f924f0f9a19b404382db20aa002a043cc2d00b3277c2d9401f80a600249f1876900ca012c02f860d0b460fb40028161003216d40438abb039a30b405a85f70b62161c00f869305220ff425494eb16ce2da402c897a810f014c032800907da0f3400281610032021c221913b015e03945be40af819605ba043c3ed000a014c0b0806516aa27ec0b795f516f5017e1f683cd000a014c02581610032019400481e9035e017c55d919909ea4374221807d2c12002c5ab819301f9017e0f481e307da014c0b0805f172203d42958b7480bf06bc0f483ed000a014c025816100ca002402f80c31e85017e7a1845900fa58240c7800a80a700640b080650b6a001402f804b0012014c0f4860d0bbe5aa483c8087025e0b6c19d4087809600240f4860d0bbe41e4b54800500ca0b4409f404b8096021c004800507da157432c404b80120064043800507da60b40b6855d02720fe45ab8edb212605d40328029015e172402582d321dd02be3d3800502c2019407a83db17c6057c60e4087800a058400c8065010e00f466a40878246021c2ae83cd0a6614ec28e8161003201941fe80af18ce05740b38c1f1b7e1b9c387813c82cf0aec1038c2a82bb375c5f181951bf502be0b080870a6614ec03280af17c657d40cb80ee815f0194af2816100320024afa80f50b925002043c1610012019400c808725d20f3429785b502ba04bc66f80e5015d057600c81610012019404386590246019400486fd0a3a0ff41de8be31a82145a07ec5b5025e337c0728d011b5a059c6c9925d12ea4e82072c3fd2bea3c1468d8d3717f612cc37382712aa5021eaf280870b9203f491340878a3a021c072814b99be361cafa8d0c81fb16d422482b3025e337c0a58d3681cb021c07780fd01c9052eafa8dac81fb0ff40778d4118ce20b460f40e599ee5d646c4408d81ca6234842922280972f8c72b8b3a8033001400c808d00ca0024412814b02720fb4c1683f90aba2ee40258d291a6603f4c498d2c8097012c5f183db0051012e0ae804b07161e9c59c95c7187905760ae80288297048c00c8cc7011a00640048825177a57d45b2413f8de23eda09cc00907da49c2088c16b1ef5012e1658c428033174c025855d011a002437885d502f6066c0028139104a019411c857f022257942a185f90c02060c38b80192e4e052c0d1923f1fce40dc09f8ab683470e2c055961d2bea2cbc7f4850f16f502ae8ef84d51fb1006600486010de215740c187170bf215042e98825210606d436493c70a2a4ae403a81fd09c202ac00c8eed2aee090c1c395331fb247b426a91de830700240d484df2105052e5bf8ba11c822eb2088c5d3027215fc00486f1000a0194088860d20f23edc09bd6a905a104462ae86f10012068c0d781b32105012e0bd808d0222174c30081390afe0194002819b001220940a581a3033e06842fe8f4300521164aee90b300fa56d471e96090096134c09b414b827215fc03280090306) (q (ReplayFast.packedGroup 6 0x2cc41f483ef007a048cbba8b6083fb2d2c38787a70a761bcc1a987ff12f2209c2a980b71655050e0a1802882ab176c0aa8b4b03f3007479b41f7af462d2a0aac5d3169d044e2b4920e82070fa402d8b2a80b3040c001805882072cac089810317c1044e2ec8b2a80ef2f6c5ef98d717b9016603b8b2b0bbe178c2ec801d00b2044c0aa8c2b182e4fcc6114155803a2cac2ec85e300ee016479b8113987e309460c8e3680b32cac0f480770bbe176400e97e50b4630b40898c3f0f121e9c0e2891f0f9a19b402c411380ee2cac081c5df020639ec65d4103ac4e01de03b8bea810b5edc0a29263108501de2f28b2a80d325cc4c0925880a75d6c38996190cda2584036801d1c06110cbfa959e804f1e54584401d83ee009c1ef8be100a6009c1ef801d0bba177c5a0401d80a6009c08183dd07be00746008129080e2cb200ec053004e040c00e918d03d2000c0ec8658803b009c1ef8b3d0206014c034802707be4fcc5a081cb003a2cc2034c02702060f7c61c8129080e2cd2029c05307be009c5eb87b328a5014e1ef8103079a4c5c1788eb71ee9009e03b83dd004e319c3d38053020601a4a0c925305ba0fe4357406987ba009c633805300ee040c12e827b079a06140fc811316c1014e0fb83dd18c2009e081802728c601da013c10304ba07dc1e682f100a602140aa83e3004e331c64c8cc1185e32d2013c27b0fc61374013821300d105561ee81f7010a3182089c6e90b9a41c2042c103079a01dc3fe9317126e05d412e9849169101de08183cd00ee528412e9317126e05d40fb8ccb30922e5203bc00303ee040c0898ccb04ba0554bc983e30b961e4c0ba808503b201dc3f38967121216f20aac3dd1a8d044e081825d03ee0f740aa81cb2eb6443c2f085dd095a3abc1cc8b65022647b42e68b6082270f74633811327e616220fdc2cf26c907e61fc83ff2bde2d720c4c1892f1d07de08183cd025506460c88936816302ec38080b701620b22011c611004507d62e594ca83e72bb44ed97c883e328144bc83d70a524d0492c41efa4be319a0f6c71d03d904a62f2975b03961c4cc058b0d02523eea0e5c1cb0bc217942eb98450dba2d2c7308b4e839717940354155901604a20a2c84305ae1dd2094c7bf02aa04a41cc911f2b924d62094c7bf0f76055411f87790bca5d6c3de94e12ffa051409441558bca1efc3de975b03de1534a8387790bc2072c3dd85fd2a1a07c4a70854d2a0e0194005944f02aa3e120f8c12910d252e20f7c5e50f7e0e64ae488090bae07bc04294b683df5d6c00593f71f0a01ac5a785cd01b62d220f6c16f0a2d07661f28020839f4d340e6c16f0305072e2f287bd1699013e0b7804e838b1e9c4b6897b28ae5b3a0e1d8ed038d07061bd95430852080415e83a0837f0b7cbae418383060c5a0a8c5cb0b9e373a076c151202d001600280ec8373001423a4105800a0412089c00502250046002801081af001406b41b3800a14420d8c005181106be0028eb2835b001430d41a9800a30120d3c00522d1068e002937c833b00146bb419b800a2db20ccc00517dd065e002861e824f00140934193800a2fe20c7c00531e906360028e4e830700149ed417b800a4f0a0b9c005157905be002885082db00145124167800a28a20b0c00514d9057e0028a6a82bb00146a7414b800a35b209fc005199104f60028cda827300146344137800a32f2097c0051b2d04760028dee8233001468e4111800a314207ec0051bc903e60028db481eb00146cf40f1800a340a077c0051c6503a60028da881cb001470940e1800a31fa06cc0051ac103360028d7c8197001467240c3800a32c2060c00519d102fe0028ce0817300146fb40af800a0fda054c0051a49029e0028d30814300145ff4095800a3282049c00517d1023e0028c40811b001461b4087800a304a03ec005189901ee0028e2880eb00146694071800a37f2037c0051c350026633807500e201bc2f2800880eb319c038806f0bca2d7a038c00518ce01d4681807b00e233ea03dd5e100eb00242ef800518ce33cc13a8cef00e3589c67885d9012901be68282a719e901b629d871301b609a4070406b800a2d6200dc005003501962e88d2e806b001401a4061800a033202fc0051132358c6bb806f0ed9014e0c6941880a324bc638404f85a6023a01ec3fd16e900ee01e8d3a806723144014025882a02a4078841d084e464a011c5490f2e028200fc4011eb9006e38e885080331b8416287b307fe203438397b112fa24cc96a8491130220ac4bd88a7112a5df41ef9761003222d4636842d0eb609cc1378383070203741aa882f26de21f4053819880330b1437087070fae2f1c63697b10f660ffc1c1897d12f6513444a8933114e1d5c3ad88b52f824b541aa80d9163a24e47a595908013388c63340058012001400f85e50031001600488250032175c79487690bca1bc438980050036150c3ee853b0126607c3008023127607bc01285dd0bf21dc435b8075007615042ae93fd0066013c8e4835b036a01c4335404f866e0c74005837302e6263c0d38b43007e109c1c590e7285230d201fd0ad22125ad48684033adb63c8434f4025803600640048825000a175c3ee80f300661bc42ae87131e5224ec29d981f0ed21dc4c2a80930bca180401193fd26b20dca00dc03f0036009400c86b7000a) (ReplayFast.packedGroup 6 0x2161c5808518d602846a2402799ce319c65780a1004d0216029838b0f9225b462f8c0d18c101de00681e9030a00942f180492f6e02642ef934d00ee021489785f92d520512042c41d02b2435c231902c80ef00340f48185004a178c02497b7013250d42ef966d269a5ff4999871d21a247a488490250bf2118c04591e5010a0244bfd879f040501262f1966d001a00949a697fd2666061417b81e90fc6019495880770bbe43448f491090bf2479406e80d5009200fa06ac1db211e4094048846280ef1ccc39e8a4b03c217ec75c9105219e4084367846280af0e2c62f8c6127c2316a012c5e3004a59b400681e9030a015c0f0854d0732058cb7294392f6d015e006802503d20614b31811f036a015c3a891c90a99015e012966d03d25c44a1a81a4804b177c2f18003001a028400c966d269a016400e86eb030a17fc012877907964264336807720f618742104025830a0094bd983c70796000c028c771079a0034b368065269a006423780d50cda015cb178efb2282586c4b3870f2492014202bc78305ba1dc41e6800d2cda4d340f4818500322794083861d04020c6c3ff807912f625e402b889f104e0784b3181b5022a0c340298c6681ab11bc03b89e50f260352012c5ff030a0bdcb36934d001a006484c866d004a0bc498b83cd0006028403b868f06e239b409996e506dd01deb178efb2282586c4b7870f27222f7462e894f195100962ff800d213219b40c282f70bb259b49a685e50032019401283cd0f2601dc6dd94470be6000c06ac46f0c3a586c83686eb17cd01de086807701aa11bca068ec6804b59b41cc81e900490386bca820503b2079c0a2404f80ca04ea00cc04f0bbe04dc065966d231a55741fc80c101c20e1400c94ea809f013c2f280c0809f032c2ef8137009e4aa4049c5e30185013e09c838b0bbe04dc00cc97b123e5f22006c5df001a4d340e5804f0032000c32c404f801a073a00cc00d030a494c027801d017e1b7438387b1084100360d0840307f202fc00683e500320074bca81852b4606e43c9976080330034bca81cc801b068420183f9017e00641e683e90356059c0b680e101260034b0f41ab8f5a07b200cc1852b4602fc0d0840307f204ac00c80e1027204fcb0f977d12f2024c97d804d124e025200cc01d0356132c02681b92ec21e543c8801917a906e64fb89f317ae0034c669311260611ca0d5c01d035631d41a38c6e83575d84b0f879512f2318462d882711c906860e5840307f202fc0608c81003a06140d58c6b03421e54807927307d225b40f1889f07e206fa0d5c1cb01820f94001806c834303046408beb034231aa0d2c3990a9906863ca930e833f0074982419b803a07120c4c3e50311029637a80a4832f00740cb418d803a5b3a0b7c77d050503ce079869082a705bc01441438df2085c0e140bf96aa61142ec80bf003a33142e58ce30eb2178c6564021804200a204ec53b0c1a30b404e4135831e4b5a086c0c1199634f465140d59976327c9f08cc681431e9c3d88cba8107091c06894108043008400e806a8043028488e842323ae008406a81a506463f74bd681d5010503ae956811a81ab41dc0d580a1223a108c8eb83cd242206f407580d5013a044a06ac0210142447417d80d503a242c206ac15302360d44429886f045a482c2518497241e15e490440a1833e41dc90885fd02250086050819f0041028688e842323ae0434010c021026a00840d98199003a029c05080b7242217240dc40a18042066414290771fba028488e815301aa275a050c1e3223a07a40cd4021a0ee06ac00e83cd2c5a00840a191d708460c1c88e81a101425dcc0c640a183560074ba697ad0141050e1e681ab004258b400e8267039208840a180a12f5a03ac9ac41c986f20f34bb9847680430af471795c922ae503c01041ab803a01ac00581ab1fba0a3c1e690df223a3f740e48083810640b20d5c3cd21be44742fe920f035641dc2b4921084073f6414591de83ff068c09141fd82de002a0dcc1b9026b0f3c09140db8b9a471a069d75b007a17744a48b572eb6007401487d52d9e25b41f28b6b07322d347a88551168635a45a240c9aeb60fa401440538aa6016201ec0d301922d2c029803d00d62d5c7bf89672492036c5d285d727422ec206dcf7f12da247c47a85cf0dde1e243ea87ab0b4e152496791fd01f63ec417f8b650bae2dba069c0d301922d2c0298b5700d61e2401e8ba71766173c96785d71785034e01e805300d62d5c6178b4c8193014c5ab806b007a17545d2850b185e19b4b638bb280db0074014405380d617740aa8b5a807b01ac5ab803d1712014c0368155177901b65de806d0bee110c5ab87a70a761e2499f866d0942032430685a30f9a257c4ab939124924cec3ff8bb50d4a57aca188b5081934eec99f8269069101b67b085f680a72e2429d87890e3a1c4c2ee812900da036c57580c90cda178400e8029026a07f406995eb15762ecc154805281a72d2c5d287ab0cda26a44d68bb52b1e11843868919206248ac1c6838f01a612249af41fd8e26036c29d81290de601b406485e116960074575866d0bba487c8178e0309f62ecc90b95eb12a504d65a58ba50886380c5d995eb176a25742308134807b00f42eb8b5a807b17540fe8b4b007a259c92492a902aa325a01ec1fd003a00a43d387891d8e)))) (q (q (ReplayFast.packedGroup 6 0x173c2e481ae81b7069c06540d383d2004a04dc09b0a125c42068c00d002503260a880ef0b9203f2035d7b7002501a6861923f230603b481b400187ca0002018c0310036060a033c1430f46071a02dc7072a9e10b42148067101900c601e801300b65f4c36e83f903da006c74d8979104e1764ad985cb0061016e0a781d4807b1794009c05b1686040c0688077007a09ec3f1805b00d6007403482f105f2004ca7083f916ae0e2c064808b008e049406997a108520af40e78025042a19b40ed941f1dd1034e035801d01a200f41f481d8819301a406480d1007a0644035801d07d22d3c0148b4b03f2000a064c03d05e260dc068406981a200f4035801d019201a45b9805b0732034401e806b003a06441f480131996036c5ca406980b60e645b980d1007a01ac00e87fd03220fa40098b4f238e17340348b7081a32d5c595810301a603440a08b5b0c920e2c035805b00a2259c924896d123e3ba4336812709ee5f245a941278f4e07da069c06b16561bac01e810301a601aa034c06b0f2a0ffc081801d125e01a44bc88a31056209c0e0925f1655040e093800300d6007401481030079049e035801d01a21e545dd87b1024d03465a1805b807a01ac2618b4f0b960f942618b4f00d6007401480d10252000a01ec123007a016c035801d01a2000c2e5812981c62d3201ec03d169d016e0a9815502520fe4035805b169a26544cc853116ad016e02d8b2b00d6007401483ef168505562ee815396b601ac02d8b2b003a00a41f7806b16ae01045a1403d80d600f42eb8b5b0ae6049e0aa8b4c80830b843ca801d07fa010201ec05b1656054c2da83a300d600742eb803d024e2d0c1f788750005049e0a9805b1656073409341db80d600749dc92511715054e5a1806b003a016c59583ef02a50766001802880b70764bad806b0dd6016c01e85e11cc22d2a02dc1d92eb6016a0eccb5b00d62d5c0a6c5531a1e259a0a0cb5700d62cac92f896d123e0e2c0a0814d2f922ea20a6c06b0bba05545e54141871601ac595925f12ce49dc17d87a90282053403080d10006483430740d181a201aa0a6c14d00d62cac92f87a9071605044b392490dd607645a585e1267618c20ecc06b01a65e8c318414d8f5201ac595925f12ce492437585db1696034cbd18b5a81a30554001408388ba2604415897b123e25f447387a70d8e265c041845f103e20bc39c842d01be034427f4083930220ac4be892b11ce193c32984fd0a06376c041842c81c359f482f40898dbe1ecc1ff92d912f6229c4be89330e0e10940a68729101a124429080892aed02fe07080be82a71c740a940d381a602fa02cc059017d075638e81fc80a7014c05f403d807a02fa04ec09d017d015602a80be83a7076405f41c1838202fa0c1c71d030500c638e80308003000405f41d18eea02fa067c0cf017d073e1d080be839b409c05f41cbb18e02fa0e4ced9017d03ce07980be838b1dfc05f41c39ce202fa0dfc527017d06e61cf80be8357443405f41a5a13202fa0d0cdab017d05be0b780be833f0b3405f418baf5e02fa0c2c235017d05f676580be82cf0ad405f4163a87202fa00bc017017d056ebf280be828b41ec05f413b93be02fa092c1d3017d047e61680be822f062c05f4115896202fa086d619017d041e51680be820b5b1c05f410186be02fa073d39b017d035634780be817b1d0c05f40a58e8202fa051c73f017d026639a80be812f1cbc05f40918e5a02fa045c715017d021638880be80ef1bd405f40578de602fa027c6ef017d012629d80be808f14cc05f402b8a8602fa013c539017d00963a680be80331d2405f40158ea202fa006c019001a1f8c0c281e9004a100c00e802700ca0e6400a805904f60294a0c83e902021dc43bc81fb036e43f486680c72036118c0a484c8802b00340128403004e0e640328019003a0fe40c283a300a225b44b9891f105610a421582c3057e011c015815b03ca0054436804f21a2219c2e5817c808f27ac4f78c6718ae1e24baf80bd21c500ae00c8795004a0fe400e800d0806009c032805112e620ac21482bd12ce49244b6891f113e17940158ce721c63202015c7952606015a00ac01d00a225cc4158429057e0b0c15e842b12da247c453889f0dd61e4c001819f00560124023801500af015c63e87a70281015e04b82df06fe32bc1f08cd919a214cc83d4047808e4c944fb4049862627ca00ac15b03ca21b442e88712aee00547748c7d0f66538c0df81170b4a5952015c9eb13de319c3d3985d0281009e00c801d001a009420183f903d20bacbca820507ca01641368001023e1bac051802712de0a5444a82bd05324264100802a804f0074a9240258bc6009415e800d003259b49a68059003a1bac2ec85e500a225bc024889500ca5edc2ef826d0daa0a5c0519153004e1e2402b40518aa607ba024c0490bc659b40068025269a5ff499982bd0032016400e86eb030a25bc4b98895105610c40ad8077030a0f2c3bc8771001a5ecc1e385e3269a0094bfe85d903d217943f185df00a22c6408281e10de614ecb3183ba80ef0af41368099052e2adc8128ffd20461d1c6b890028093178cb36800d004a4d34bfe9333057a006402c801d0dd617640f485e5030a0124bdb85df04da02640f0812500ee1d1c2fd802700a625bc44a8085052e40848f180e723cd) (q (ReplayFast.packedGroup 6 0xf405e80a5012215dc031866d05f602bc01680b7262613d40138167079a110cb9283271c0637340328c7700ea14f46d740af815e00f205ac01b0026176401e80a50daa517400180af8036018c336857300b2497c4b68967123e492477492a91b29024e2b981bb1b4d023605791c2810f1e343cd8c66810706cc1e780a68003006c000407dabb6430a03ac7890b4241b44ac86a52c15019e14480f706d9014601e801700a2259c92493a100c63172021c03d002e01144b485db18bd00f606880258246005c09c807500b5005e00b813f0036005c02d82fb02ba024c0698117004a0534265804900ce010c0d8803d0a96021c04581230036016c9888981105625e4930897d11ce225438793a502f205dc13883d10bd2105c066816102be628417286e7010631dc0c88145057a30c4216873900f9010e0128117002e010c2a580b48087005c0498117004a16e4069804280fb109c0ac912b03ca0a4c437824f207d010e061801301b605e40bb85df0036016c0c7880512fa239c4bd807d0086140c0c980cb039604da03ec01b11fe023408881cb1b4a118403e40438036010c02d818f100a25e4930897b066e0f4420b85e905ca032c0b681370106072c09e40db817e004a05ac05b0186022e25985c280cf024c0a6814f00360f941758057009263b4069801303d208140c4827f038e3a5c08581570349009600d80470116024c0698017029a015cc76932f022a019c0b78025149a178c0704025803602d402b80fb089a009415081b9136e0e5406d40258036398cab6802480cf006c02b804731da1f8c1f28131020e36c40808066829b172404a4131acda004a08bc01702a5024e0098117002e59b40d18092822f004c1fc80938bbe004c00b805b0a9602845728092822b006c08a4017802607340e7955d002e06b42f181c0802f006c0e68793039e0534174819d022e331c00d80171b96025400d801d01a61fac3d3896d11ea0ba448f81f312de23849c88077196a01146608131289a1ac49f541cf839a00346a941cd8006006c0e68059003a034c00b94cb012a259c25789092499073600685df024602841fe83d912f2200a0a6c00300360f941f78059029a048c1fe853f00260f644bc8969197617c465741c59e6e3652038c92f2c2a01c20a6c3ef07ca048c00d814d00b107060ce81230a7e329a0dfc19d274253ac1fe8d8e835b006c02c41a9833a369c61f853f1be906362ef80128033006c0248057003204ec05b958c81eb056c0f480f8810f063404340679c2e019a01dc03b01e9034e0698125016202542e785c9027d02c6068801b07de005c05841a78b9e25420a9c04500b500f601e8152800b00f4002412d807a04b20d1c03d03fd067601e8cca807700f401d405f807a017a01ac03d0069007e01e801e81af00f406b4191807a06b20bdc03d07f5057601e817a82ab00f470f4151807a32fa0a5c03d1a4d051e01e8e0481ff00f471a40f9807a17da07ac03d1a65036601e8e14818300f468f40bb807a3872059c03d1bfd022601e840c80f70bec03040719a964e846a6406fa9ce4af49c540638bc6004a02dc03d01810136c4b804582aa004a013d447037e009c27a403180ee018200dc01b002500be63383cf01f1008e1f78e46803700f400d81510181006e068804502a204e42ef80310036054402d83fd0bb2013407287b125b225ec0318095017661ac03d8181004600bc0a540638f621b7c406866d159201ecc4980ee809b07a41fe804d2a72025473e80631d3632ea031c6df07de25f44bd897911c224cc47a92fb1852469c33681751592018c037404d809a1c1c08e88051b0625ec04a80bb30d601c40c08023005e036202dc70701ea17642a480e9032239f44bc809525f661aca9c81752a4604ba026c4b30a964c446c18979012a4bec707986a808b05442ef804518f204da022c045003610440914045808a0544068815d2bea0332022c2fb0e0e00c400d81512f621ecc1ff837b05be5b2c4be897b130245b41e683cf1266227c4158045062610bc0448095009a176407495392f52152c059805a806300c401e8151017e030409c8075abea032a018c03d02a20304018801b057a0ba407f801b07de0ba401e8151017e068c03a86db028e032a018c03102a2036a03dc5d900f5060e2ec80b88037006c0c14191a5d603d20c1c151030506365eb82a7022105ce35886bb05c20f3c1fe82ef075d054e0ce81a9096606c202dc11902e604bc0cb83fd05c2016a0a8c5d9007a054c665875d02a1054e3c98151003a2de44b3924902aa4c420a8c5d9007a0544665879302aa177c0a94155801a061a0a9c01d0e0e1b7473c944c82a300340a84031af2a00c20a8c03d02a2178c6594151803a061c3d681ed003a061c3d68707195e54e404a8b250bb632ea05fc00d024500c6018966c812b00f404a8ca28003000405f4095802639dc2ec80952c4e32620a7d55d0025050e0068198828303440cc41318da609f413c84f88257007407140b382ea3f22027c1311fb1001605985a70f561e342a4812b0f9a19b40a0897d12f625e49c888f525f637242b8892700f6110c002804f28fe071410e864282831eac009800d03fe200a095c95925f6249c09f40b3816604fa094c3cd025606ca093c7ab1c12507c0c641258bb2004a081c5eb002503f605b81b481db) (ReplayFast.packedGroup 6 0xcbc084877d05da06f40db82a5004a0aba005c01f0bb244a2003c00705f604a401682fb000e050400382fb0252002c0688027029a01a2003c00b01a200bc0038095024a00f4015804e800f00bc001801b000e00bc2ff801128ba06ac15e95390062034401b896b071601146184037806200bc00885ff28f2010401e4031802200bc2ff800b01a2000c0189479007a00dc0c381f0806f172c6d340318016000c04a8125007a00ac2e681f1006d00be0088027005e00c2013c0b7004d00c602d800b012a1734092819c805f006c0088077000e039c0058031004e00bc01c800a8063004400580b7006200e609280c8806f04946d340318036004405b8077000e039c005802f805e02542e686e911aa0494c45402f80361e9c0088077000e039c06881a3026a25ec4bc92610246002c06881a30f4e1f5c1708765021e0ec42db8125027d00ae0d185cd00c9009e00d800700925634086401185f600bc03081250021009600d80268023006c17d803100165ff4999802f000e004436481c309be116c086809501920e2c0554011803600c4012802f000e00440e8806a8023006c17d800b2ffa4ccc3f18025000e01240158099014603cc04a80c930aa2e4c0c2838b015600448f791731d7e3d52018c01b005e0094003816300d500be092802f0016172c01e402f807a06b492f896724ee019403380128017004c2ef800b02a2006c00582fb01a2035c02d8795002617640ce805d03d2001c9f080950096056a005c01b00ba004c012800705f6002c01784110bbe5edc0e88163197617e4bfe9333006d00be00580130bb200bc0c68cb4805f00bc00985e30186068c3c0402f80ba00bc0188759002600e405f40318036001c17d803101cd00be00d8013004a001c17d83cd262e066403b80e7003a004c2ec82fb004a0f3498b8069032e451c017400b8036017400985d9004a001c17d87b100160f3498b819900ee039c034855100da068c572819680db004c2ec82fb004a0f3498b914500d3007404180e88017006c02e80130bb2001c17d80d100d20194030807701ce04fca6589672492002a034c01b01a20174003806900ee039c071954b031e04bc0b9943680d3034403d805d80ba0114001405d802602fc00d80130bb200f417d805d0286532c4b3927710d60162033c5d9007a06b443580be80bb004c2ec805d033a004c2ec803d017e01046634065808a067202ec003008a004c2ec803d0f2a0174a9c80950dd24fd4001896711f6492403287a725ae02fc3598de280cb004c2ef8cba80bb006c00985d9007a001c02e804928ba06ac15e8003003a532c3ac89731056570c657405d8026176401e809500064bfc05f80130bb200f401cc041195d009e02480a301322e4a012c0d1004e0bec032839902f600940cc808c804b006c17d80650732009c01c817b239e001c8ea849123a60a148eb860321fe037401284cb016e14b47eb88eb26de189a012c2fb073201940bd802723a6475c04a8125004a013e00e85cd034e06744bc81f114fd012e00c803f823e16ca01cc2fb00ca0e6406885ff011205ec8eb402d803a00f2013c0d10111008600d984080173eac653400780162b6400580cb01a2002c0038103198e002c031802107fa07c2010c01d0389002e031866d0016016c3d38ee912ae4924068805b031e068c96b400b8016010406d400b800e040c0ce866d0042002cac24021800e040c0ce878f0cda008404a87610f52172c00d8049003a018c33687eb12de259c9c889090b764d3c255814728ba035402c894f0165008600e85cd03761d84037400b92ca2562003c125000e018c336800b00b60474387817f1975002e00e80070cda002c65d838b00ea000a005c01d000e018c33682fb0016015c65d95f9071601d48f685cb01b1002e00e8795000e19b404a86e90fd225b44b3891f121232ec0dd8ee90ec24e3c06c40078026006c17d802d03d2001c30695f900ba03442bb80630042009c0c5800b220e153404280df0112563c19b81df03ba00fc129842707160e24a1d9127007249e2013c01b094e07a40cf816b1c89008617d802d03d2001c30695f9004e017404a82fb030207a430680672fbe03440eb804b00da068c010404b85520a8c02586b91da6013c20e84d31e15019e0f48068800f001c03180270e8a07a4016806700d3075c2a64067805a07a4013812501a2018c3a280070016025433682fb2bf25b940b481d72612019c0d181870f2a4fc404880fe80cf044c83b4007800e018c013874501a207a401682fb073202242a64007805a018c013805d05f61d140f480692dca0f0c00d85f9066e00ac0f48d9900ce077c0034069803617e419b87450016025c0f48125012a19b40a481330126077c003837906b601a42e780c900b6063c043906c800f002c7b8803f084e001c04094288127006c099802b00ee07a40f09663018e026c0da827d0dae05a43b9405d85f600b40688060804f049417d802d004e01842bb800d00c603e202bc01b01e9009e00d804900ae132c016857700c60a14a2e9479016e1b4436484b90342033c27a8027039203e42fe8a4b013a01743cf8e451f7255b40a4804f03ae02b4769884526de23c4437852303ca50ea016c02d0cda0254092803d0f2a000c3d893f101a2024a048c7ab037500b6009800d0006006c05a80130bb2))) (q (ReplayFast.packedGroup 5 0x5c0018c6702563cdc0288d152a720162005c01b0016018c01f8056801700440b58171003239d4005800f012a049400a805b00c6008405c80e9032a023a010c0110b620054007801f812a016c0508153312d0066003800f012a005409280110b62016c050804d014d002e003800f012a049400885b1002a016c050800b01a2008c05380c501e1003e09281eb003e02c400d801102e2002c0b5801f06620054092803d0032012400780552ffa068200fc007002a049401e80190cda018c02d80110b62319c0548119118e113a00ac125003600440b581650b62168c005833700e601e40108e47002e0fbc02c801f014200946a2866d0029009600f80110b6232ecb138cc6803f00840058e4700220ba419b8ad900360fbc02c86eb02e226dc07d816b0b62168c029896d123e007c336800f1b16382409380bb0f5205f40aa401f80360fbc00b816b02ca01cc03c8015827602542e7801f00fe0052010c0070036007400885b10b46319c3c98021000606740a5803b0f5607d42e5896d12ce44fc48f89090cda1f449d881050259008600d80070022319c2d187a700420254012805900a235143368018804b001c01080950022319c0b585b103d654e407e8175008a31842a5808b013e3452010c00718ce007492889672492008402180248043001c00885a318ce1e9c3c9801d24a225b448f87d112ce49242e781eb227a53aa00fc0070c0a01f484440118036001c0f5801118ce007c00e80210c1a056c023809524a2259c9248025000e006c008801f03d600840ad80950dd204943068047033a39840604025800e4e8462e402180c6004400f81250006001c00e8c611e6e317200fc01f024a00f200fc00700360044633805b0f4e07ac306815b008e02540928119014e1c3c97a4011801607ac0908395236e004a005c1250036007c02d81eb0016004400b81d30c1a056c01a81af008e02540d894092621007e00d81eb0016004400e801f0042034c02c86eb024a005c0e9860d02b6025402385cd035238dc66140218022002c0f58021024a005a010c01b003e00740e9860d008e532c4b3924924ee01c200fc01b003a049400b81d30c1a00a402383ef00bd004600380108017001c005801181a20022005c5fb02d605c473a85f9003e002c00880892415002e01a85cb001500460b581711cea16c400883cd07de17e400f85a30292004c2ec85e301da017c04a80190cda008404490768043001c050880312f6247c47f85650ade1f3465d857d0af6046c42b885311b221bc010822d01be00ca00fc00702d605940f58149211248e489990c301ba03aa008c16b02e207ac03c86611c2e) (q (ReplayFast.packedGroup 2 0x66c47f81cb044a34aa002c003000200342f180071efe259c9248005037e319a002cf7f12ce492400e801700520fbc0df81a88003001c001819d007a029c0058001012a03a400280d30bc6023c0ca8182800b006c07780e5000a0672001c003007a002c00f400380061a1404a4003800e006c2e5801d0016) (ReplayFast.packedGroup 1 0x24a0634009801b000e000c0ce8001000a0254005801718ce348402885a700b20344a9c80091a2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38089 : (runProg 6 (evenMask 217) (s38089,get4 s38089 0) p38089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h42 h64 h78 h87 h96 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38089 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3233 u64 64),Z6934,(R u1 Z6 1)⟩,⟨Z864,(R (R Z4207 u23 23) u87 87),(R Z7762 u64 64),Z864⟩,⟨Z1566,Z5087,Z1566,Z1566⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z5744 u124 124),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩⟩,⟨⟨Z175,Z3493,Z7161,Z175⟩,⟨(R u117 Z1069 117),(R Z4412 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1822 4),(R (R Z5221 u23 23) u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,Z6042,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z415 65),Z3722,Z7437,(R u65 Z415 65)⟩,⟨Z1294,Z4692,Z1294,Z1294⟩,⟨(R Z2002 u47 47),Z5336,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2789 117),Z6362,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3886,Z7625,(R u78 Z626 78)⟩,⟨(R u32 Z1399 32),(R Z4977 u15 15),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2215 u47 47),Z5508,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2943 121),Z6594,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,Z6987,(R u65 Z28 65)⟩,⟨Z911,(R (R (R Z4242 u23 23) u87 87) u124 124),Z7810,Z911⟩,⟨(R u32 Z1617 32),Z5137,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2560,Z5813,Z2560,Z2560⟩⟩,⟨⟨Z225,Z3568,(R Z7234 u110 110),Z225⟩,⟨Z1108,Z4509,Z1108,Z1108⟩,⟨(R u68 Z1860 68),(R (R Z5256 u23 23) u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u124 124),Z6114,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z478 78),Z3780,Z7466,(R u78 Z478 78)⟩,⟨Z1326,(R Z4727 u124 124),Z1326,Z1326⟩,⟨Z2046,Z5382,Z2046,Z2046⟩,⟨Z2875,Z6450,Z2875,Z2875⟩⟩,⟨⟨(R u78 Z680 78),(R Z4068 u15 15),(R Z7651 u64 64),(R u78 Z680 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5009 u15 15) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2239,Z5558,Z2239,Z2239⟩,⟨(R u121 Z2981 121),(R Z6658 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨Z88,Z3376,Z7070,Z88⟩,⟨(R Z969 u87 87),Z4284,(R (R Z7851 u64 64) u110 110),(R Z969 u87 87)⟩,⟨Z1706,Z5170,Z1706,Z1706⟩,⟨Z2608,Z5858,Z2608,Z2608⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3615,(R Z7288 u110 110),(R (R Z306 u15 15) u23 23)⟩,⟨Z1195,Z4552,Z1195,Z1195⟩,⟨(R u117 Z1911 117),(R (R Z5286 u23 23) u87 87),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2738 117),Z6202,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z541,Z3827,Z7510,Z541⟩,⟨Z1347,(R Z4920 u15 15),Z1347,Z1347⟩,⟨(R u112 Z2073 112),(R Z5412 u124 124),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2902,Z6497,Z2902,Z2902⟩⟩,⟨⟨Z736,(R (R Z4122 u23 23) u87 87),(R Z7687 u64 64),Z736⟩,⟨Z1487,(R (R Z5044 u15 15) u124 124),Z1487,Z1487⟩,⟨Z2320,Z5672,Z2320,Z2320⟩,⟨(R u121 Z3039 121),(R Z6747 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3425,(R Z7117 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z4340,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,(R (R Z5200 u23 23) u87 87),Z1782,Z1782⟩,⟨Z2659,Z5954,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z361 68),Z3675,Z7404,(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z4637 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1957,(R (R Z5308 u23 23) u87 87),Z1957,Z1957⟩,⟨(R u53 Z2757 53),Z6302,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3864,(R Z7560 u64 64),(R u68 Z577 68)⟩,⟨Z1375,(R Z4940 u15 15),Z1375,Z1375⟩,⟨(R u42 Z2140 42),Z5462,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2921 57),Z6542,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z752,Z4184,(R Z7717 u64 64),Z752⟩,⟨Z1518,(R (R Z5065 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z5702 u124 124),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6868 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u111 Z3254 111),(R Z6945 u64 64),(R u1 Z13 1)⟩,⟨Z882,(R (R Z4218 u23 23) u87 87),(R Z7781 u64 64),Z882⟩,⟨Z1598,Z5100,Z1598,Z1598⟩,⟨(R u112 Z2499 112),(R Z5750 u124 124),(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨(R u1 Z182 1),Z3501,(R (R Z7169 u64 64) u110 110),(R u1 Z182 1)⟩,⟨Z1082,Z4420,Z1082,Z1082⟩,⟨(R u4 Z1831 4),(R (R Z5227 u23 23) u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2684,Z6058,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z424 65),Z3733,(R Z7443 u64 64),(R u65 Z424 65)⟩,⟨Z1302,Z4705,Z1302,Z1302⟩,⟨Z2007,Z5355,Z2007,Z2007⟩,⟨(R u53 Z2809 53),(R Z6386 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3950,Z7637,(R u78 Z631 78)⟩,⟨(R u32 Z1406 32),(R Z4994 u15 15),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u111 Z2221 111),(R Z5529 u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2947 57),Z6606,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,(R Z7000 u64 64),(R u65 Z32 65)⟩,⟨Z916,(R (R Z4247 u23 23) u87 87),Z7821,Z916⟩,⟨(R (R u32 Z1628 32) u64 64),Z5143,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2576,Z5826,Z2576,Z2576⟩⟩,⟨⟨Z251,Z3581,Z7243,Z251⟩,⟨Z1116,Z4520,Z1116,Z1116⟩,⟨Z1865,(R (R Z5262 u23 23) u87 87),Z1865,Z1865⟩,⟨(R u53 Z2723 53),Z6130,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3787,(R Z7478 u64 64),(R Z515 u15 15)⟩,⟨Z1334,Z4732,Z1334,Z1334⟩,⟨(R Z2054 u48 48),Z5391,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z2883 u64 64),Z6458,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4089 u15 15),Z7658,(R u78 Z686 78)⟩,⟨Z1455,(R Z5024 u15 15),Z1455,Z1455⟩,⟨(R u42 Z2256 42),Z5564,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3001 57),Z6682,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3384,Z7077,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z4300,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u42 Z1729 42),Z5183,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2613,Z5862,Z2613,Z2613⟩⟩,⟨⟨(R Z332 u87 87),Z3632,Z7333,(R Z332 u87 87)⟩,⟨(R u32 Z1202 32),Z4599,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1919,(R (R Z5290 u23 23) u87 87),Z1919,Z1919⟩,⟨(R u117 Z2744 117),Z6226,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z546,Z3833,Z7520,Z546⟩,⟨Z1355,(R (R (R Z4925 u15 15) u23 23) u87 87),Z1355,Z1355⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5417,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2906,Z6514,Z2906,Z2906⟩⟩,⟨⟨(R u111 Z740 111),Z4136,Z7695,(R u111 Z740 111)⟩,⟨Z1498,(R Z5049 u15 15),Z1498,Z1498⟩,⟨(R u42 Z2353 42),Z5679,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3061,(R Z6792 u64 64),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3445,(R Z7124 u110 110),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z4360 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1790,(R (R Z5206 u23 23) u87 87),Z1790,Z1790⟩,⟨Z2663,Z5978,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z371 68),Z3689,Z7418,(R u68 Z371 68)⟩,⟨(R u121 Z1265 121),Z4645,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1969,(R (R Z5312 u23 23) u87 87),Z1969,Z1969⟩,⟨(R u53 Z2761 53),Z6310,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3874,Z7568,(R u68 Z586 68)⟩,⟨Z1384,(R Z4947 u15 15),Z1384,Z1384⟩,⟨(R u42 Z2149 42),Z5484,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2930 121),Z6550,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4188,(R Z7726 u64 64),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u78 Z1534 78),(R (R Z5071 u23 23) u87 87),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u111 Z2439 111),Z5707,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R Z3180 u64 64),(R Z6883 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3292,Z6965,(R u1 Z18 1)⟩,⟨Z892,(R (R Z4230 u23 23) u87 87),(R (R Z7793 u64 64) u110 110),Z892⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5112 u124 124),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5792,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3527,Z7196,(R u65 Z206 65)⟩,⟨Z1093,Z4484,Z1093,Z1093⟩,⟨(R u4 Z1837 4),(R (R (R Z5232 u23 23) u87 87) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,Z6078,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z431 65),Z3739,Z7451,(R u65 Z431 65)⟩,⟨Z1311,Z4716,Z1311,Z1311⟩,⟨(R u111 Z2012 111),Z5361,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2833 117),Z6409,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3966,(R Z7642 u64 64),(R u78 Z635 78)⟩,⟨Z1418,(R (R Z4999 u15 15) u124 124),Z1418,Z1418⟩,⟨Z2225,Z5536,Z2225,Z2225⟩,⟨(R u57 Z2951 57),(R Z6626 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3352,(R Z7021 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,(R (R Z4251 u23 23) u87 87),(R Z7832 u64 64),Z941⟩,⟨(R (R u32 Z1632 32) u64 64),Z5159,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2584,Z5834,Z2584,Z2584⟩⟩,⟨⟨(R u78 Z263 78),Z3589,(R Z7264 u64 64),(R u78 Z263 78)⟩,⟨Z1123,Z4536,Z1123,Z1123⟩,⟨(R u53 Z1883 53),(R (R Z5266 u23 23) u87 87),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2728 53),Z6150,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z522,Z3799,(R Z7484 u110 110),Z522⟩,⟨Z1338,(R Z4909 u15 15),Z1338,Z1338⟩,⟨Z2059,Z5395,Z2059,Z2059⟩,⟨Z2892,(R Z6478 u110 110),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z695 78),(R Z4100 u15 15),(R Z7672 u64 64),(R u78 Z695 78)⟩,⟨Z1470,(R Z5028 u15 15),Z1470,Z1470⟩,⟨(R u112 Z2275 112),Z5576,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3011 57),(R (R Z6697 u64 64) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3412,Z7084,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),Z4308,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1760 u106 106),(R Z5190 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,(R Z5867 u124 124),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z340 4),Z3641,(R Z7352 u64 64),(R u4 Z340 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z4609 u124 124),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1937,(R (R (R Z5300 u23 23) u87 87) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2749 117),Z6253,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3840,(R Z7530 u64 64),(R u4 Z555 4)⟩,⟨Z1364,(R (R (R Z4931 u15 15) u23 23) u87 87),Z1364,Z1364⟩,⟨(R u57 Z2095 57),Z5430,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2910,(R Z6529 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u111 Z744 111),Z4160,Z7700,(R u111 Z744 111)⟩,⟨(R u32 Z1502 32),(R (R Z5055 u15 15) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2372 u14 14) u48 48),Z5686,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R Z3075 u64 64),Z6819,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3471,Z7135,(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),Z4366,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1805,(R (R Z5211 u23 23) u87 87),Z1805,Z1805⟩,⟨Z2668,Z5990,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z378 68),Z3696,Z7425,(R u68 Z378 68)⟩,⟨(R u121 Z1274 121),Z4676,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1974 u110 110),Z5319,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2781 117),Z6326,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3878,Z7586,(R u68 Z592 68)⟩,⟨Z1390,(R Z4954 u15 15),Z1390,Z1390⟩,⟨(R u42 Z2157 42),Z5498,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2934 121),Z6562,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4192 u23 23) u87 87),(R Z7737 u110 110),(R u1 Z814 1)⟩,⟨Z1544,Z5076,Z1544,Z1544⟩,⟨(R u111 Z2445 111),Z5724,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3199,Z6904,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3312 u96 96) u124 124),(R Z6981 u64 64),(R u65 Z24 65)⟩,⟨Z901,(R (R Z4237 u23 23) u87 87),Z7803,Z901⟩,⟨(R u32 Z1609 32),Z5130,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5804 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3550,Z7227,(R u65 Z213 65)⟩,⟨Z1101,(R Z4502 u124 124),Z1101,Z1101⟩,⟨(R u68 Z1853 68),(R (R Z5250 u23 23) u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u124 124),(R Z6098 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u42 Z456 42),Z3763,Z7456,(R u42 Z456 42)⟩,⟨Z1317,(R Z4721 u124 124),Z1317,Z1317⟩,⟨(R u111 Z2021 111),Z5367,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2844 117),Z6430,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z644,(R (R (R Z4055 u15 15) u23 23) u87 87),Z7646,Z644⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5004 u15 15),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u111 Z2232 111),Z5541,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z2955 57),Z6646,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3359,(R Z7036 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z964 u87 87),Z4272,(R (R Z7839 u64 64) u110 110),(R Z964 u87 87)⟩,⟨(R u65 Z1694 65),Z5164,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2601,Z5853,Z2601,Z2601⟩⟩,⟨⟨Z277,Z3595,(R Z7277 u64 64),Z277⟩,⟨Z1127,(R Z4544 u124 124),Z1127,Z1127⟩,⟨(R u117 Z1903 117),(R (R Z5281 u23 23) u87 87),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2734 53),Z6174,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z531,Z3806,Z7501,Z531⟩,⟨Z1342,(R Z4916 u15 15),Z1342,Z1342⟩,⟨Z2068,(R Z5405 u124 124),Z2068,Z2068⟩,⟨Z2898,(R Z6491 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4112 u15 15) u124 124),Z7680,(R (R u78 Z702 78) u110 110)⟩,⟨Z1475,(R (R Z5033 u15 15) u124 124),Z1475,Z1475⟩,⟨Z2304,Z5586,Z2304,Z2304⟩,⟨(R u57 Z3015 57),Z6716,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3418,Z7101,(R u4 Z153 4)⟩,⟨(R u68 Z999 68),Z4312,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1764 u106 106),(R (R Z5194 u23 23) u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2647,Z5871,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z347 4),Z3647,(R Z7382 u64 64),(R u4 Z347 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z4626,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1947,(R (R (R Z5304 u23 23) u87 87) u124 124),Z1947,Z1947⟩,⟨Z2753,(R Z6278 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z563 4),Z3859,Z7550,(R u4 Z563 4)⟩,⟨Z1370,(R (R (R Z4935 u15 15) u23 23) u87 87),Z1370,Z1370⟩,⟨(R u121 Z2128 121),(R Z5451 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),Z6534,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z748,Z4176,Z7707,Z748⟩,⟨Z1509,(R (R Z5059 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u112 (R u111 Z2431 111) 112),Z5697,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6838 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3481,Z7146,(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),Z4388,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1815,(R (R Z5217 u23 23) u87 87),Z1815,Z1815⟩,⟨Z2674,Z6010,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z392 1),Z3713,Z7432,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z4684 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1981,Z5329,Z1981,Z1981⟩,⟨(R u117 Z2785 117),(R Z6346 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z619,Z3882,(R Z7604 u64 64),Z619⟩,⟨Z1394,(R Z4971 u15 15),Z1394,Z1394⟩,⟨Z2198,Z5502,Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R Z6568 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4196 u23 23) u87 87),(R Z7747 u64 64),(R u65 Z845 65)⟩,⟨Z1553,Z5083,Z1553,Z1553⟩,⟨(R u112 (R u111 Z2485 111) 112),Z5731,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨(R Z3208 u110 110),Z6912,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3234 u47 47) u64 64),Z6935,(R u1 Z7 1)⟩,⟨Z875,(R (R Z4208 u23 23) u87 87),(R Z7764 u110 110),Z875⟩,⟨Z1591,Z5088,Z1591,Z1591⟩,⟨(R u112 (R u111 Z2490 111) 112),Z5745,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3495,(R Z7162 u64 64),(R u1 Z176 1)⟩,⟨(R Z1070 u87 87),Z4416,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u4 Z1825 4),(R (R Z5223 u23 23) u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2680,Z6046,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z418 65),Z3727,Z7438,(R u65 Z418 65)⟩,⟨Z1296,Z4696,Z1296,Z1296⟩,⟨(R Z2003 u47 47),Z5338,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2806,Z6370,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z3907 u23 23) u87 87),(R (R Z7629 u64 64) u110 110),(R u78 Z627 78)⟩,⟨(R u32 Z1400 32),(R Z4978 u15 15),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2216 111),Z5524,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2944 121),(R Z6597 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,(R Z6988 u110 110),(R u65 Z29 65)⟩,⟨Z913,(R (R (R Z4244 u23 23) u87 87) u124 124),(R Z7811 u64 64),Z913⟩,⟨(R u32 Z1618 32),Z5139,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2572,Z5816,Z2572,Z2572⟩⟩,⟨⟨Z228,Z3570,(R Z7237 u64 64),Z228⟩,⟨Z1113,Z4510,Z1113,Z1113⟩,⟨(R u68 Z1862 68),(R (R Z5257 u23 23) u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2718 u124 124),Z6122,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z490 u106 106),Z3782,(R Z7467 u64 64),(R Z490 u106 106)⟩,⟨Z1328,(R Z4728 u124 124),Z1328,Z1328⟩,⟨(R Z2051 u48 48),(R Z5387 u124 124),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2878,Z6453,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z681 78),(R Z4076 u15 15),Z7654,(R u78 Z681 78)⟩,⟨Z1447,(R Z5010 u15 15),Z1447,Z1447⟩,⟨Z2242,Z5560,Z2242,Z2242⟩,⟨(R (R Z2998 u106 106) u124 124),Z6666,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3378,Z7071,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z4289,Z970,Z970⟩,⟨Z1712,Z5171,Z1712,Z1712⟩,⟨Z2609,Z5859,Z2609,Z2609⟩⟩,⟨⟨(R Z328 u87 87),Z3616,(R (R Z7289 u64 64) u110 110),(R Z328 u87 87)⟩,⟨(R u32 Z1196 32),Z4590,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u117 Z1913 117),(R (R Z5287 u23 23) u87 87),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z6210,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z543,Z3828,(R Z7511 u64 64),Z543⟩,⟨Z1348,(R (R (R Z4921 u15 15) u23 23) u87 87),Z1348,Z1348⟩,⟨(R u112 Z2076 112),Z5414,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2903,Z6498,Z2903,Z2903⟩⟩,⟨⟨Z737,(R (R Z4124 u23 23) u87 87),Z7688,Z737⟩,⟨Z1495,(R Z5046 u15 15),Z1495,Z1495⟩,⟨(R Z2321 u47 47),Z5674,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 Z3040 121),(R Z6763 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3427,Z7120,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z4348,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,(R (R Z5202 u23 23) u87 87),Z1787,Z1787⟩,⟨Z2660,Z5962,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z365 68),Z3677,(R Z7407 u110 110),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),(R Z4640 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1962,(R (R Z5309 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u53 Z2758 53),Z6305,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3866,(R (R Z7563 u64 64) u110 110),(R u68 Z580 68)⟩,⟨Z1376,(R Z4941 u15 15),Z1376,Z1376⟩,⟨(R u42 Z2141 42),Z5463,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z2922 57),Z6545,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z758,Z4185,Z7718,Z758⟩,⟨Z1531,(R (R Z5067 u23 23) u87 87),Z1531,Z1531⟩,⟨(R u112 (R u111 Z2436 111) 112),Z5704,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u111 Z3256 111),Z6957,(R u1 Z14 1)⟩,⟨Z885,(R (R Z4220 u23 23) u87 87),(R Z7786 u64 64),Z885⟩,⟨(R (R Z1600 u87 87) u96 96),Z5101,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u112 Z2500 112),(R Z5751 u124 124),(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3503,(R Z7172 u64 64),(R u1 Z186 1)⟩,⟨Z1087,Z4472,Z1087,Z1087⟩,⟨(R u4 Z1833 4),(R (R Z5229 u23 23) u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2689,Z6061,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z427 65),Z3735,Z7444,(R u65 Z427 65)⟩,⟨Z1305,Z4706,Z1305,Z1305⟩,⟨(R u111 Z2008 111),Z5357,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2817 53),Z6394,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3958,Z7638,(R u78 Z632 78)⟩,⟨(R u32 Z1407 32),(R Z4996 u15 15),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u111 Z2222 111),Z5530,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2948 57),Z6610,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,Z7003,(R u65 Z33 65)⟩,⟨Z917,(R (R Z4248 u23 23) u87 87),(R Z7822 u64 64),Z917⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5145 u124 124),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2581,Z5830,Z2581,Z2581⟩⟩,⟨⟨(R Z253 u14 14),Z3585,Z7246,(R Z253 u14 14)⟩,⟨Z1118,Z4522,Z1118,Z1118⟩,⟨Z1871,(R (R Z5263 u23 23) u87 87),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6138,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z517,Z3789,(R Z7479 u110 110),Z517⟩,⟨Z1335,(R (R (R Z4904 u15 15) u23 23) u87 87),Z1335,Z1335⟩,⟨(R Z2055 u48 48),Z5392,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2885 u64 64),Z6462,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4090 u15 15),(R Z7659 u64 64),(R u78 Z689 78)⟩,⟨Z1459,(R Z5025 u15 15),Z1459,Z1459⟩,⟨(R u42 Z2258 42),Z5565,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3002 57),(R Z6685 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3385,Z7080,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R Z4301 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1735,(R Z5184 u124 124),Z1735,Z1735⟩,⟨Z2622,Z5864,Z2622,Z2622⟩⟩,⟨⟨Z334,Z3633,(R Z7342 u64 64),Z334⟩,⟨(R Z1205 u23 23),Z4600,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1924,(R (R Z5291 u23 23) u87 87),Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z6234,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3835,(R Z7521 u64 64),(R u4 Z548 4)⟩,⟨Z1358,(R (R (R Z4926 u15 15) u23 23) u87 87),Z1358,Z1358⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5420,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2907,(R Z6517 u110 110),Z2907,Z2907⟩⟩,⟨⟨(R u111 Z741 111),Z4142,(R Z7696 u64 64),(R u111 Z741 111)⟩,⟨Z1499,(R Z5050 u15 15),Z1499,Z1499⟩,⟨(R u42 Z2354 42),Z5681,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3072,Z6794,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3446,Z7126,(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),Z4361,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1799,(R (R Z5207 u23 23) u87 87),Z1799,Z1799⟩,⟨Z2665,Z5982,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z372 68),Z3690,(R Z7422 u64 64),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z4646,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1971 u110 110),Z5313,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2762 53),Z6314,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3875,Z7573,(R u68 Z587 68)⟩,⟨Z1387,(R (R Z4949 u15 15) u124 124),Z1387,Z1387⟩,⟨(R u42 Z2151 42),(R Z5485 u124 124),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2931 121),(R Z6553 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z4189 u23 23) u87 87),(R Z7728 u110 110),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1535,(R (R Z5072 u23 23) u87 87),Z1535,Z1535⟩,⟨(R u111 Z2440 111),Z5719,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨(R Z3181 u64 64),Z6886,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u112 Z3293 112),(R Z6970 u64 64),(R u65 Z20 65)⟩,⟨Z895,(R (R Z4233 u23 23) u87 87),Z7797,Z895⟩,⟨(R (R Z1604 u87 87) u96 96),Z5113,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5794,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3530,Z7197,(R u65 Z207 65)⟩,⟨Z1097,Z4491,Z1097,Z1097⟩,⟨(R u4 Z1838 4),(R (R Z5233 u23 23) u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,Z6082,Z2699,Z2699⟩⟩,⟨⟨Z436,Z3741,(R Z7452 u64 64),Z436⟩,⟨Z1312,Z4717,Z1312,Z1312⟩,⟨Z2013,Z5362,Z2013,Z2013⟩,⟨(R u117 Z2834 117),Z6410,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z637,(R Z4052 u15 15),Z7643,Z637⟩,⟨Z1422,(R Z5000 u15 15),Z1422,Z1422⟩,⟨(R u111 Z2226 111),Z5538,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6630,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3353,(R Z7026 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z942 u23 23),(R (R Z4252 u23 23) u87 87),(R Z7833 u110 110),(R Z942 u23 23)⟩,⟨(R u1 Z1663 1),Z5161,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R Z5835 u124 124),Z2585,Z2585⟩⟩,⟨⟨(R u78 Z268 78),Z3591,Z7270,(R u78 Z268 78)⟩,⟨Z1124,Z4538,Z1124,Z1124⟩,⟨(R u53 Z1885 53),(R (R Z5267 u23 23) u87 87),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),(R Z6154 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z525,Z3800,(R (R Z7485 u64 64) u110 110),Z525⟩,⟨Z1339,(R Z4910 u15 15),Z1339,Z1339⟩,⟨(R u112 Z2064 112),Z5396,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2894,Z6486,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z699 78),(R Z4104 u15 15),(R Z7674 u110 110),(R u78 Z699 78)⟩,⟨Z1471,(R Z5030 u15 15),Z1471,Z1471⟩,⟨(R (R Z2292 u106 106) u124 124),Z5583,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3012 57),(R (R Z6698 u64 64) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3413,Z7087,(R u4 Z145 4)⟩,⟨(R u4 Z987 4),Z4309,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1761,(R Z5191 u124 124),Z1761,Z1761⟩,⟨Z2639,Z5868,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3642,(R Z7358 u110 110),(R u4 Z341 4)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z4612 u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z1939,(R (R Z5301 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u117 Z2750 117),Z6262,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3841,(R Z7535 u110 110),(R u4 Z557 4)⟩,⟨Z1366,(R (R (R Z4932 u15 15) u23 23) u87 87),Z1366,Z1366⟩,⟨(R u121 Z2123 121),Z5446,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2911,(R Z6530 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z745,Z4172,(R Z7701 u110 110),Z745⟩,⟨(R u32 Z1504 32),(R Z5056 u15 15),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),Z5693,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨(R Z3078 u64 64),(R Z6825 u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3472,(R Z7136 u64 64),(R u68 Z168 68)⟩,⟨(R u53 Z1033 53),Z4368,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1808,(R (R Z5213 u23 23) u87 87),Z1808,Z1808⟩,⟨Z2669,Z5998,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z379 68),Z3707,Z7428,(R u68 Z379 68)⟩,⟨(R u121 Z1276 121),Z4680,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1975 u110 110),Z5325,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2782 117),Z6330,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z595,Z3879,(R Z7587 u64 64),Z595⟩,⟨Z1391,(R (R Z4963 u15 15) u124 124),Z1391,Z1391⟩,⟨(R u42 Z2159 42),Z5499,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2935 121),(R Z6565 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4193 u23 23) u87 87),(R Z7740 u64 64),(R u1 Z817 1)⟩,⟨(R u78 Z1545 78),Z5077,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u111 Z2446 111),Z5727,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R Z3205 u110 110),Z6905,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z6982,(R u65 Z25 65)⟩,⟨Z903,(R (R Z4238 u23 23) u87 87),(R Z7804 u110 110),Z903⟩,⟨(R u32 Z1611 32),Z5132,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5805,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3563,Z7228,(R u65 Z214 65)⟩,⟨Z1102,(R Z4503 u124 124),Z1102,Z1102⟩,⟨(R u68 Z1854 68),(R (R Z5252 u23 23) u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2714 u124 124),(R Z6100 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z461 u14 14),Z3775,(R Z7457 u110 110),(R Z461 u14 14)⟩,⟨Z1319,(R Z4724 u124 124),Z1319,Z1319⟩,⟨Z2026,Z5369,Z2026,Z2026⟩,⟨(R Z2857 u87 87),(R Z6434 u110 110),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨Z645,(R (R (R Z4056 u15 15) u23 23) u87 87),Z7647,Z645⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5006 u15 15),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u111 Z2233 111),Z5551,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z6649 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3372,Z7038,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z966 u87 87),Z4280,(R Z7842 u64 64),(R Z966 u87 87)⟩,⟨(R u65 Z1698 65),Z5166,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R Z5854 u124 124),Z2602,Z2602⟩⟩,⟨⟨Z281,Z3596,Z7278,Z281⟩,⟨Z1128,Z4545,Z1128,Z1128⟩,⟨(R u117 Z1905 117),(R (R (R Z5282 u23 23) u87 87) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z6186,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z535,Z3809,Z7502,Z535⟩,⟨Z1343,(R Z4917 u15 15),Z1343,Z1343⟩,⟨(R u112 Z2070 112),Z5407,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2899,(R Z6492 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4116 u15 15),(R Z7681 u64 64),(R (R u78 Z703 78) u110 110)⟩,⟨Z1476,(R Z5034 u15 15),Z1476,Z1476⟩,⟨(R Z2316 u47 47),Z5654,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 Z3036 121),Z6719,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3420,Z7108,(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),Z4328,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1765,(R (R Z5196 u23 23) u87 87),Z1765,Z1765⟩,⟨Z2648,(R Z5872 u124 124),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z351 4),Z3649,(R Z7387 u64 64),(R u4 Z351 4)⟩,⟨(R Z1234 u96 96),Z4628,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1949,(R (R Z5305 u23 23) u87 87),Z1949,Z1949⟩,⟨(R u53 Z2754 53),Z6286,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3860,(R Z7551 u64 64),(R u4 Z564 4)⟩,⟨Z1372,(R (R (R Z4936 u15 15) u23 23) u87 87),Z1372,Z1372⟩,⟨(R Z2131 u106 106),Z5452,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2918 57),Z6537,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u111 Z749 111),(R Z4177 u124 124),(R Z7708 u110 110),(R u111 Z749 111)⟩,⟨(R u32 Z1511 32),(R (R Z5061 u23 23) u87 87),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z5698,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6847 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3488,(R Z7151 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),Z4392,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1816,(R (R Z5218 u23 23) u87 87),Z1816,Z1816⟩,⟨Z2675,(R Z6014 u110 110),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z395 1),Z3716,(R Z7433 u64 64),(R u1 Z395 1)⟩,⟨Z1288,Z4685,Z1288,Z1288⟩,⟨Z1984,Z5331,Z1984,Z1984⟩,⟨(R u117 Z2786 117),Z6350,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3883,(R Z7617 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1395 32),(R Z4973 u15 15),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2210 u47 47),Z5505,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2939 121),Z6570,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4198 u23 23) u87 87),(R Z7753 u64 64),(R u65 Z849 65)⟩,⟨(R u32 Z1554 32),Z5084,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z5740 u124 124),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨(R Z3209 u110 110),(R Z6916 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3235 u47 47) u64 64),Z6937,(R u1 Z9 1)⟩,⟨Z877,(R (R Z4210 u23 23) u87 87),(R (R Z7765 u64 64) u110 110),Z877⟩,⟨Z1592,Z5094,Z1592,Z1592⟩,⟨(R u112 Z2497 112),Z5746,(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3498,(R Z7166 u64 64),(R u1 Z180 1)⟩,⟨Z1076,Z4417,Z1076,Z1076⟩,⟨(R u4 Z1827 4),(R (R Z5224 u23 23) u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2681,Z6050,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z421 65),Z3729,Z7439,(R u65 Z421 65)⟩,⟨Z1299,(R Z4700 u124 124),Z1299,Z1299⟩,⟨Z2004,Z5339,Z2004,Z2004⟩,⟨(R u53 Z2807 53),Z6374,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3914,Z7633,(R u78 Z628 78)⟩,⟨(R u32 Z1401 32),(R Z4991 u15 15),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2219,Z5526,Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R Z6598 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R Z6991 u64 64),(R u65 Z30 65)⟩,⟨Z914,(R (R Z4245 u23 23) u87 87),(R Z7813 u110 110),Z914⟩,⟨(R u32 Z1620 32),Z5140,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2573,Z5824,Z2573,Z2573⟩⟩,⟨⟨(R Z249 u14 14),Z3574,Z7241,(R Z249 u14 14)⟩,⟨Z1114,Z4511,Z1114,Z1114⟩,⟨(R u68 Z1863 68),(R (R Z5259 u23 23) u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),Z6126,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z493,Z3783,Z7469,Z493⟩,⟨Z1329,Z4730,Z1329,Z1329⟩,⟨(R Z2052 u48 48),Z5388,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2880 u64 64),Z6454,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4080 u15 15),Z7655,(R u78 Z683 78)⟩,⟨Z1450,(R Z5021 u15 15),Z1450,Z1450⟩,⟨(R u42 Z2244 42),Z5562,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z2999,(R Z6670 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3380,Z7075,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),Z4291,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u42 Z1720 42),Z5179,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2610,(R Z5860 u124 124),Z2610,Z2610⟩⟩,⟨⟨Z329,Z3619,(R Z7292 u64 64),Z329⟩,⟨(R u32 Z1197 32),Z4592,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u117 Z1914 117),(R (R Z5288 u23 23) u87 87),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z6214,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z544,Z3829,Z7514,Z544⟩,⟨Z1349,(R (R (R Z4922 u15 15) u23 23) u87 87),Z1349,Z1349⟩,⟨Z2079,(R Z5415 u124 124),Z2079,Z2079⟩,⟨Z2904,Z6502,Z2904,Z2904⟩⟩,⟨⟨(R u111 Z738 111),Z4126,Z7691,(R u111 Z738 111)⟩,⟨Z1496,(R Z5047 u15 15),Z1496,Z1496⟩,⟨(R u111 Z2334 111),Z5675,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 Z3041 121),Z6781,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3430,Z7122,(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),Z4352,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1788,(R (R Z5204 u23 23) u87 87),Z1788,Z1788⟩,⟨Z2661,Z5966,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z366 68),Z3679,Z7409,(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),Z4641,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1963,(R (R (R Z5310 u23 23) u87 87) u124 124),Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z6306,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3868,(R Z7566 u64 64),(R u68 Z581 68)⟩,⟨Z1377,(R Z4944 u15 15),Z1377,Z1377⟩,⟨(R u42 Z2143 42),(R Z5478 u124 124),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u57 Z2927 57),Z6546,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4186,(R Z7722 u64 64),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u78 Z1532 78),(R (R Z5069 u23 23) u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z5705 u124 124),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3158,(R Z6877 u64 64),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u111 Z3257 111),(R Z6958 u64 64),(R u1 Z15 1)⟩,⟨Z887,(R (R Z4222 u23 23) u87 87),(R Z7787 u110 110),Z887⟩,⟨(R (R Z1601 u87 87) u96 96),Z5107,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z5752,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩⟩,⟨⟨(R u1 Z193 1),Z3505,Z7191,(R u1 Z193 1)⟩,⟨Z1088,Z4480,Z1088,Z1088⟩,⟨(R u4 Z1834 4),(R (R Z5230 u23 23) u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2690,Z6070,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z428 65),Z3737,Z7447,(R u65 Z428 65)⟩,⟨Z1309,Z4707,Z1309,Z1309⟩,⟨Z2009,Z5359,Z2009,Z2009⟩,⟨(R u53 Z2818 53),(R Z6398 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z633 78),(R Z3962 u124 124),(R Z7639 u110 110),(R u78 Z633 78)⟩,⟨(R u32 Z1412 32),(R Z4997 u15 15),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2223,Z5531,Z2223,Z2223⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z6614 u110 110),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R Z7008 u64 64),(R u65 Z34 65)⟩,⟨(R Z938 u23 23),(R (R Z4249 u23 23) u87 87),(R Z7826 u64 64),(R Z938 u23 23)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5147,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2582,Z5831,Z2582,Z2582⟩⟩,⟨⟨(R Z254 u14 14),Z3586,(R Z7247 u64 64),(R Z254 u14 14)⟩,⟨Z1119,Z4524,Z1119,Z1119⟩,⟨(R u53 Z1874 53),(R (R Z5264 u23 23) u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z6142,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3791,Z7481,(R Z518 u15 15)⟩,⟨Z1336,(R Z4905 u15 15),Z1336,Z1336⟩,⟨(R Z2056 u48 48),Z5393,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2890,Z6470,Z2890,Z2890⟩⟩,⟨⟨(R u78 Z690 78),(R Z4091 u15 15),(R Z7663 u110 110),(R u78 Z690 78)⟩,⟨Z1464,(R (R Z5026 u15 15) u124 124),Z1464,Z1464⟩,⟨(R Z2267 u48 48),Z5573,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3003 57),(R Z6686 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3386,(R Z7081 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R Z4303 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1744,Z5185,Z1744,Z1744⟩,⟨Z2623,Z5865,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z335 4),Z3635,Z7343,(R u4 Z335 4)⟩,⟨Z1221,Z4604,Z1221,Z1221⟩,⟨Z1928,(R (R Z5298 u23 23) u87 87),Z1928,Z1928⟩,⟨(R u117 Z2747 117),Z6238,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3837,Z7525,(R u4 Z551 4)⟩,⟨Z1359,(R (R (R Z4928 u15 15) u23 23) u87 87),Z1359,Z1359⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5428 u124 124),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2908,(R Z6518 u110 110),Z2908,Z2908⟩⟩,⟨⟨Z742,Z4148,Z7698,Z742⟩,⟨Z1500,(R Z5052 u15 15),Z1500,Z1500⟩,⟨Z2356,Z5682,Z2356,Z2356⟩,⟨(R Z3073 u64 64),Z6798,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3469,(R Z7127 u64 64),(R u68 Z164 68)⟩,⟨Z1023,Z4363,Z1023,Z1023⟩,⟨Z1802,(R (R Z5208 u23 23) u87 87),Z1802,Z1802⟩,⟨Z2666,Z5986,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z373 68),Z3691,Z7423,(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z4647,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1972 u110 110),Z5315,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2763 53),Z6318,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3876,Z7576,(R u68 Z589 68)⟩,⟨Z1388,(R Z4950 u15 15),Z1388,Z1388⟩,⟨(R u42 Z2154 42),Z5486,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2932 121),(R Z6554 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z4190 u23 23) u87 87),(R (R Z7729 u64 64) u110 110),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u78 Z1536 78),Z5073,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u111 Z2442 111),(R Z5722 u124 124),(R u111 Z2442 111),(R u111 Z2442 111)⟩,⟨(R Z3182 u64 64),(R Z6900 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3298 112),Z6972,(R u65 Z21 65)⟩,⟨Z897,(R (R Z4234 u23 23) u87 87),Z7801,Z897⟩,⟨(R u32 Z1607 32),Z5114,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5795,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3531,(R Z7201 u64 64),(R u65 Z208 65)⟩,⟨Z1098,Z4496,Z1098,Z1098⟩,⟨(R u68 Z1848 68),(R (R Z5234 u23 23) u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,(R Z6086 u110 110),Z2704,Z2704⟩⟩,⟨⟨Z440,Z3743,Z7454,Z440⟩,⟨Z1313,Z4719,Z1313,Z1313⟩,⟨(R u111 Z2014 111),Z5364,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2835 117),Z6418,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z639,(R (R (R Z4053 u15 15) u23 23) u87 87),Z7644,Z639⟩,⟨Z1423,(R Z5001 u15 15),Z1423,Z1423⟩,⟨(R u111 Z2228 111),(R Z5539 u124 124),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2953 57),Z6634,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3355,(R Z7030 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z952,Z4256,Z7835,Z952⟩,⟨(R u65 Z1689 65),(R Z5162 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,(R Z5836 u124 124),Z2598,Z2598⟩⟩,⟨⟨(R u78 Z269 78),Z3593,(R Z7271 u64 64),(R u78 Z269 78)⟩,⟨Z1125,Z4540,Z1125,Z1125⟩,⟨(R u53 Z1891 53),(R (R Z5277 u23 23) u87 87),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2731 53),Z6162,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z526,Z3801,(R Z7488 u64 64),Z526⟩,⟨Z1340,(R Z4912 u15 15),Z1340,Z1340⟩,⟨Z2066,Z5403,Z2066,Z2066⟩,⟨Z2895,(R Z6489 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4108 u15 15),(R Z7677 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨Z1472,(R Z5031 u15 15),Z1472,Z1472⟩,⟨Z2295,(R Z5584 u124 124),Z2295,Z2295⟩,⟨(R u57 Z3013 57),(R (R Z6700 u64 64) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3415,Z7089,(R u4 Z149 4)⟩,⟨(R u4 Z989 4),Z4310,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1762 u106 106),Z5192,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,(R Z5869 u124 124),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z345 4),Z3644,(R Z7361 u64 64),(R u4 Z345 4)⟩,⟨(R Z1231 u87 87),Z4616,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1942,(R (R Z5302 u23 23) u87 87),Z1942,Z1942⟩,⟨(R u117 Z2751 117),Z6266,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3854,(R Z7538 u64 64),(R u4 Z560 4)⟩,⟨Z1367,(R (R (R Z4933 u15 15) u23 23) u87 87),Z1367,Z1367⟩,⟨(R u121 Z2125 121),Z5448,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),(R Z6531 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u111 Z746 111),Z4173,Z7703,(R u111 Z746 111)⟩,⟨Z1505,(R (R Z5057 u23 23) u87 87),Z1505,Z1505⟩,⟨(R u112 (R u111 Z2429 111) 112),Z5694,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3475,(R Z7141 u110 110),(R u68 Z169 68)⟩,⟨(R u53 Z1041 53),Z4376,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1813,(R (R Z5214 u23 23) u87 87),Z1813,Z1813⟩,⟨Z2671,Z6002,Z2671,Z2671⟩⟩,⟨⟨Z387,Z3710,Z7429,Z387⟩,⟨(R u121 Z1277 121),(R Z4681 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1976 u110 110),Z5326,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2783 117),(R Z6334 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z599,Z3880,(R Z7593 u110 110),Z599⟩,⟨Z1392,(R Z4967 u15 15),Z1392,Z1392⟩,⟨(R u42 Z2161 42),(R Z5500 u124 124),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2936 121),(R Z6566 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z833,(R (R Z4194 u23 23) u87 87),Z7743,Z833⟩,⟨(R u78 Z1546 78),Z5080,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u111 Z2447 111),(R Z5729 u124 124),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3206,Z6906,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z6983,(R u65 Z26 65)⟩,⟨Z905,(R (R Z4239 u23 23) u87 87),Z7806,Z905⟩,⟨(R u32 Z1612 32),Z5134,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5806,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3564,Z7232,(R u65 Z218 65)⟩,⟨Z1103,(R Z4504 u124 124),Z1103,Z1103⟩,⟨(R u68 Z1857 68),(R (R Z5254 u23 23) u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,Z6106,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z467 78),Z3776,(R Z7460 u64 64),(R u78 Z467 78)⟩,⟨Z1322,(R Z4725 u124 124),Z1322,Z1322⟩,⟨Z2030,Z5371,Z2030,Z2030⟩,⟨Z2859,Z6442,Z2859,Z2859⟩⟩,⟨⟨Z651,(R Z4060 u15 15),(R Z7648 u110 110),Z651⟩,⟨(R Z1444 u124 124),(R Z5007 u15 15),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u111 Z2234 111),Z5553,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2977 121),(R Z6650 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3373,Z7041,(R u68 (R u65 Z64 65) 68)⟩,⟨Z967,Z4281,(R Z7844 u110 110),Z967⟩,⟨(R u65 Z1700 65),Z5168,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2606,Z5855,Z2606,Z2606⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3613,(R Z7282 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨Z1182,Z4547,Z1182,Z1182⟩,⟨(R u117 Z1907 117),(R (R Z5283 u23 23) u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),Z6193,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z538,Z3823,Z7504,Z538⟩,⟨Z1344,(R (R Z4918 u15 15) u124 124),Z1344,Z1344⟩,⟨(R u112 Z2071 112),(R Z5409 u124 124),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2900,Z6493,Z2900,Z2900⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4118 u15 15),(R Z7683 u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1484,(R Z5035 u15 15),Z1484,Z1484⟩,⟨(R Z2318 u47 47),Z5655,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 Z3037 121),Z6725,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3422,Z7109,(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),Z4336,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1771,(R (R Z5197 u23 23) u87 87),Z1771,Z1771⟩,⟨Z2649,Z5914,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z352 4),Z3651,(R (R Z7394 u64 64) u110 110),(R u4 Z352 4)⟩,⟨Z1235,Z4632,Z1235,Z1235⟩,⟨Z1951,(R (R Z5306 u23 23) u87 87),Z1951,Z1951⟩,⟨(R u53 Z2755 53),Z6294,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3861,Z7555,(R u4 Z566 4)⟩,⟨Z1373,(R Z4937 u15 15),Z1373,Z1373⟩,⟨(R u42 Z2137 42),Z5453,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u57 Z2919 57),Z6538,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4180 u124 124),Z7710,(R u111 Z750 111)⟩,⟨(R u32 Z1513 32),(R (R Z5062 u23 23) u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z5699 u124 124),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3489,(R Z7157 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),Z4400,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1817,(R (R (R Z5219 u23 23) u87 87) u124 124),Z1817,Z1817⟩,⟨Z2677,Z6022,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),Z3718,Z7434,(R u1 Z398 1)⟩,⟨Z1290,Z4688,Z1290,Z1290⟩,⟨(R Z1998 u47 47),Z5332,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2787 117),Z6358,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3884,Z7618,(R (R Z622 u14 14) u15 15)⟩,⟨Z1396,(R Z4975 u15 15),Z1396,Z1396⟩,⟨(R Z2212 u47 47),(R Z5506 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2941 121),Z6578,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4200 u23 23) u87 87),(R Z7755 u110 110),(R u65 Z851 65)⟩,⟨(R u32 Z1557 32),(R Z5085 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z5741,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3211,Z6921,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u111 Z3247 111),Z6940,(R u1 Z12 1)⟩,⟨Z879,(R (R Z4212 u23 23) u87 87),(R Z7768 u64 64),Z879⟩,⟨Z1595,(R Z5099 u124 124),Z1595,Z1595⟩,⟨(R u112 Z2498 112),Z5749,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3500,(R Z7168 u110 110),(R u1 Z181 1)⟩,⟨Z1081,Z4419,Z1081,Z1081⟩,⟨(R u4 Z1828 4),(R (R Z5226 u23 23) u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2683,Z6054,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z422 65),Z3732,Z7442,(R u65 Z422 65)⟩,⟨Z1300,Z4704,Z1300,Z1300⟩,⟨(R u111 Z2005 111),Z5352,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2808 53),Z6378,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3930,Z7634,(R u78 Z629 78)⟩,⟨(R u32 Z1405 32),(R Z4993 u15 15),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 Z2220 111),Z5528,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z2946,Z6602,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,(R Z6997 u110 110),(R u65 Z31 65)⟩,⟨Z915,(R (R Z4246 u23 23) u87 87),(R (R Z7814 u64 64) u110 110),Z915⟩,⟨(R u32 Z1623 32),Z5142,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2575,(R Z5825 u124 124),Z2575,Z2575⟩⟩,⟨⟨(R Z250 u14 14),Z3575,Z7242,(R Z250 u14 14)⟩,⟨Z1115,Z4512,Z1115,Z1115⟩,⟨(R u68 Z1864 68),(R (R Z5260 u23 23) u87 87),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z6129,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3784,(R Z7473 u64 64),(R Z514 u15 15)⟩,⟨Z1330,Z4731,Z1330,Z1330⟩,⟨Z2053,Z5389,Z2053,Z2053⟩,⟨(R Z2881 u64 64),Z6456,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4088 u15 15),(R Z7656 u110 110),(R u78 Z684 78)⟩,⟨Z1452,(R Z5023 u15 15),Z1452,Z1452⟩,⟨(R u42 Z2245 42),(R Z5563 u124 124),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3000 57),(R Z6674 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3382,Z7076,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),Z4296,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u42 Z1726 42),Z5182,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2611,(R Z5861 u124 124),Z2611,Z2611⟩⟩,⟨⟨(R Z330 u87 87),Z3620,Z7332,(R Z330 u87 87)⟩,⟨Z1198,Z4598,Z1198,Z1198⟩,⟨(R u117 Z1917 117),(R (R (R Z5289 u23 23) u87 87) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),(R Z6218 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z545,Z3830,Z7516,Z545⟩,⟨Z1350,(R (R (R Z4923 u15 15) u23 23) u87 87),Z1350,Z1350⟩,⟨Z2083,(R Z5416 u124 124),Z2083,Z2083⟩,⟨Z2905,Z6510,Z2905,Z2905⟩⟩,⟨⟨Z739,Z4128,(R Z7693 u110 110),Z739⟩,⟨Z1497,(R (R Z5048 u15 15) u124 124),Z1497,Z1497⟩,⟨(R Z2346 u110 110),Z5678,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3060,Z6787,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3441,Z7123,(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),Z4356,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,(R (R (R Z5205 u23 23) u87 87) u124 124),Z1789,Z1789⟩,⟨Z2662,Z5970,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z367 68),Z3684,(R Z7410 u64 64),(R u68 Z367 68)⟩,⟨(R u57 Z1254 57),Z4644,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1966,(R (R (R Z5311 u23 23) u87 87) u124 124),Z1966,Z1966⟩,⟨(R u53 Z2760 53),Z6309,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3873,Z7567,(R u68 Z583 68)⟩,⟨Z1381,(R Z4946 u15 15),Z1381,Z1381⟩,⟨(R u42 Z2147 42),Z5479,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2929 57),Z6549,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z786 78),Z4187,(R Z7723 u110 110),(R u78 Z786 78)⟩,⟨Z1533,(R (R (R Z5070 u23 23) u87 87) u124 124),Z1533,Z1533⟩,⟨(R u111 Z2438 111),(R Z5706 u124 124),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R Z3179 u64 64),(R (R Z6880 u64 64) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3259,Z6964,(R u1 Z17 1)⟩,⟨Z888,(R (R Z4224 u23 23) u87 87),(R Z7790 u64 64),Z888⟩,⟨(R Z1602 u96 96),Z5111,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2507,Z5790,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z202 65),Z3506,Z7195,(R u65 Z202 65)⟩,⟨Z1090,Z4482,Z1090,Z1090⟩,⟨(R u4 Z1836 4),(R (R Z5231 u23 23) u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2693,Z6074,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z430 65),Z3738,(R Z7449 u110 110),(R u65 Z430 65)⟩,⟨Z1310,Z4708,Z1310,Z1310⟩,⟨Z2010,(R Z5360 u124 124),Z2010,Z2010⟩,⟨(R u53 Z2820 53),Z6402,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z634 78),(R Z3963 u124 124),Z7641,(R u78 Z634 78)⟩,⟨(R u32 Z1413 32),(R Z4998 u15 15),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2224,Z5534,Z2224,Z2224⟩,⟨(R u57 Z2950 57),Z6622,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R Z7015 u64 64),Z35⟩,⟨(R Z940 u23 23),(R (R Z4250 u23 23) u87 87),(R (R Z7829 u64 64) u110 110),(R Z940 u23 23)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5157,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2583,Z5833,Z2583,Z2583⟩⟩,⟨⟨(R u78 Z262 78),Z3587,(R Z7256 u64 64),(R u78 Z262 78)⟩,⟨Z1121,Z4532,Z1121,Z1121⟩,⟨(R u53 Z1879 53),(R (R (R Z5265 u23 23) u87 87) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z6146,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z519 u15 15),Z3797,(R Z7482 u64 64),(R Z519 u15 15)⟩,⟨Z1337,(R Z4907 u15 15),Z1337,Z1337⟩,⟨(R u112 Z2058 112),(R Z5394 u124 124),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2891,Z6474,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z692 78),(R Z4092 u15 15),(R Z7666 u64 64),(R u78 Z692 78)⟩,⟨Z1469,(R Z5027 u15 15),Z1469,Z1469⟩,⟨(R u112 Z2273 112),(R Z5574 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3010 57),(R Z6694 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3388,Z7083,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z4305,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1750,Z5189,Z1750,Z1750⟩,⟨Z2634,(R Z5866 u124 124),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z339 4),Z3639,Z7348,(R u4 Z339 4)⟩,⟨Z1224,Z4608,Z1224,Z1224⟩,⟨Z1935,(R (R Z5299 u23 23) u87 87),Z1935,Z1935⟩,⟨(R u117 Z2748 117),Z6250,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3839,(R Z7527 u110 110),(R u4 Z554 4)⟩,⟨Z1363,(R (R (R Z4929 u15 15) u23 23) u87 87),Z1363,Z1363⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5429,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2909,Z6526,Z2909,Z2909⟩⟩,⟨⟨Z743,Z4156,Z7699,Z743⟩,⟨(R u32 Z1501 32),(R Z5053 u15 15),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u42 Z2365 42),(R Z5684 u124 124),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3074 u64 64),(R Z6805 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3470,Z7131,(R u68 Z165 68)⟩,⟨(R u53 Z1030 53),Z4364,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1803,(R (R Z5210 u23 23) u87 87),Z1803,Z1803⟩,⟨Z2667,Z5989,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z377 68),Z3692,Z7424,(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),Z4648,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1973,Z5318,Z1973,Z1973⟩,⟨(R u117 Z2780 117),Z6322,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3877,(R Z7577 u64 64),(R u68 Z590 68)⟩,⟨Z1389,(R Z4951 u15 15),Z1389,Z1389⟩,⟨(R u42 Z2155 42),Z5487,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u121 Z2933 121),Z6561,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z811,(R (R Z4191 u23 23) u87 87),(R Z7732 u64 64),Z811⟩,⟨(R u78 Z1543 78),Z5074,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u111 Z2444 111),Z5723,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3183,Z6902,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3304 112),Z6976,(R u65 Z22 65)⟩,⟨Z899,(R (R Z4236 u23 23) u87 87),(R Z7802 u64 64),Z899⟩,⟨(R u32 Z1608 32),Z5127,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5802,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3534,(R Z7226 u64 64),(R u65 Z212 65)⟩,⟨Z1100,(R Z4501 u124 124),Z1100,Z1100⟩,⟨(R u68 Z1851 68),(R (R Z5249 u23 23) u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,Z6094,Z2705,Z2705⟩⟩,⟨⟨(R u42 Z450 42),Z3756,Z7455,(R u42 Z450 42)⟩,⟨Z1316,Z4720,Z1316,Z1316⟩,⟨(R u111 Z2020 111),Z5365,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2843 117),Z6422,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z641,(R (R (R Z4054 u15 15) u23 23) u87 87),Z7645,Z641⟩,⟨(R Z1441 u96 96),(R Z5003 u15 15),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2230,Z5540,Z2230,Z2230⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6638 u110 110),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3357,(R (R Z7033 u64 64) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z958,Z4268,(R Z7836 u64 64),Z958⟩,⟨(R u65 Z1692 65),Z5163,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2600,Z5837,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z274 78),Z3594,Z7273,(R u78 Z274 78)⟩,⟨Z1126,(R Z4541 u124 124),Z1126,Z1126⟩,⟨(R u117 Z1900 117),(R (R Z5279 u23 23) u87 87),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),(R Z6166 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z529,Z3803,(R Z7500 u64 64),Z529⟩,⟨Z1341,(R Z4913 u15 15),Z1341,Z1341⟩,⟨(R u112 Z2067 112),Z5404,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2897,(R Z6490 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4109 u15 15) u124 124),(R Z7678 u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1473,(R Z5032 u15 15),Z1473,Z1473⟩,⟨Z2302,(R Z5585 u124 124),Z2302,Z2302⟩,⟨(R u57 Z3014 57),(R Z6710 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3417,Z7093,(R u4 Z152 4)⟩,⟨(R u4 Z990 4),Z4311,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1763 u106 106),(R (R Z5193 u23 23) u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2646,(R Z5870 u124 124),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z346 4),Z3645,(R Z7369 u64 64),(R u4 Z346 4)⟩,⟨(R (R Z1232 u87 87) u96 96),Z4620,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1945,(R (R Z5303 u23 23) u87 87),Z1945,Z1945⟩,⟨(R u117 Z2752 117),Z6274,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3858,(R Z7545 u64 64),(R u4 Z561 4)⟩,⟨Z1368,(R (R (R (R Z4934 u15 15) u23 23) u87 87) u124 124),Z1368,Z1368⟩,⟨(R u121 Z2126 121),Z5450,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2916 57),Z6533,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u111 Z747 111),Z4175,(R Z7704 u64 64),(R u111 Z747 111)⟩,⟨Z1507,(R (R Z5058 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z5695 u124 124),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6830,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3477,(R Z7144 u64 64),(R u68 Z170 68)⟩,⟨(R u53 Z1043 53),Z4380,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1814,(R (R Z5216 u23 23) u87 87),Z1814,Z1814⟩,⟨Z2672,Z6006,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z389 1),Z3712,(R Z7430 u110 110),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z4683 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1977,Z5328,Z1977,Z1977⟩,⟨(R u117 Z2784 117),Z6342,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z618,Z3881,(R Z7596 u64 64),Z618⟩,⟨Z1393,(R Z4970 u15 15),Z1393,Z1393⟩,⟨Z2189,Z5501,Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R Z6567 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4195 u23 23) u87 87),(R Z7744 u110 110),(R u65 Z840 65)⟩,⟨(R Z1548 u96 96),Z5082,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2453 111),Z5730,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨(R Z3207 u110 110),Z6910,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,Z6986,(R u65 Z27 65)⟩,⟨Z908,(R (R Z4240 u23 23) u87 87),(R Z7807 u64 64),Z908⟩,⟨(R u32 Z1614 32),(R Z5135 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5810,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3566,Z7233,(R u65 Z219 65)⟩,⟨Z1105,Z4508,Z1105,Z1105⟩,⟨(R u68 Z1859 68),(R (R (R Z5255 u23 23) u87 87) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2716 u124 124),Z6110,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z472 78),Z3778,(R Z7464 u110 110),(R u78 Z472 78)⟩,⟨Z1325,(R Z4726 u124 124),Z1325,Z1325⟩,⟨Z2033,Z5372,Z2033,Z2033⟩,⟨Z2865,(R Z6446 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z679 78),(R Z4064 u15 15),Z7650,(R u78 Z679 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5008 u15 15),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2235,Z5557,Z2235,Z2235⟩,⟨(R u121 Z2979 121),Z6654,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3375,Z7042,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z968 u87 87),Z4283,(R (R Z7845 u64 64) u110 110),(R Z968 u87 87)⟩,⟨(R u65 Z1703 65),(R Z5169 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,Z5856,Z2607,Z2607⟩⟩,⟨⟨(R Z303 u15 15),Z3614,(R Z7286 u64 64),(R Z303 u15 15)⟩,⟨(R u32 Z1193 32),Z4548,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u117 Z1909 117),(R (R Z5284 u23 23) u87 87),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z6194,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z540,Z3826,(R Z7508 u110 110),Z540⟩,⟨Z1346,(R Z4919 u15 15),Z1346,Z1346⟩,⟨Z2072,Z5411,Z2072,Z2072⟩,⟨Z2901,Z6494,Z2901,Z2901⟩⟩,⟨⟨Z732,(R Z4120 u15 15),(R (R Z7684 u64 64) u110 110),Z732⟩,⟨Z1485,(R Z5042 u15 15),Z1485,Z1485⟩,⟨(R Z2319 u47 47),(R Z5660 u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 Z3038 121),(R Z6730 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3424,(R Z7114 u110 110),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z4338,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1777,(R (R Z5199 u23 23) u87 87),Z1777,Z1777⟩,⟨Z2658,Z5923,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z353 4),Z3671,(R Z7397 u64 64),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),Z4636,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1954,(R (R (R Z5307 u23 23) u87 87) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2756 53),Z6298,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3862,(R Z7556 u64 64),(R u68 Z574 68)⟩,⟨Z1374,(R Z4938 u15 15),Z1374,Z1374⟩,⟨(R u42 Z2138 42),Z5456,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2920 57),Z6541,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u111 Z751 111),Z4181,(R Z7711 u64 64),(R u111 Z751 111)⟩,⟨(R u32 Z1515 32),(R (R Z5064 u23 23) u87 87),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z5701,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6862 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3491,(R Z7159 u110 110),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z4409 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1818,(R (R Z5220 u23 23) u87 87),Z1818,Z1818⟩,⟨Z2678,Z6030,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z404 1),Z3719,Z7435,(R u1 Z404 1)⟩,⟨Z1291,Z4690,Z1291,Z1291⟩,⟨(R Z2001 u47 47),Z5334,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2788 117),Z6361,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3885,(R Z7622 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨Z1398,(R (R Z4976 u15 15) u124 124),Z1398,Z1398⟩,⟨Z2213,(R Z5507 u124 124),Z2213,Z2213⟩,⟨(R u121 Z2942 121),(R Z6585 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z859,(R (R Z4206 u23 23) u87 87),(R Z7758 u64 64),Z859⟩,⟨(R u32 Z1560 32),Z5086,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R u111 Z2488 111) 112),Z5742,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6931 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38089 ok38089)
