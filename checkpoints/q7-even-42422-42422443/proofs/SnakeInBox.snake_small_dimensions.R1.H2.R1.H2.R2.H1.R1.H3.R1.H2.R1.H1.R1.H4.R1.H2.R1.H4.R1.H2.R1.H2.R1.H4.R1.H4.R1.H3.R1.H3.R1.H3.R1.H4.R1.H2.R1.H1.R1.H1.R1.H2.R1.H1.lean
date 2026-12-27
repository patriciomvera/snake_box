import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s30379 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3506539) (lf 8191237164420267802660) (lf 155659)) (node (lf 8486285992611741450374) (lf 136347495350300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465414) (lf 1135032458745249870) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941709) (lf 6789122472035066576908) (lf 1941709) (lf 1941709))) (node (node (lf 9597722763) (lf 94566925910060) (lf 9597722763) (lf 9597722763)) (node (lf 130853629149350) (lf 8043618180232095678508) (lf 130853629149350) (lf 130853629149350)) (node (lf 8191327264458147414166) (lf 137998105280524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 7674539167076483022862) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 138547525812278) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 1135002772065714222) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909938767) (lf 1022408385615937568) (lf 52232909938767) (lf 52232909938767)) (node (lf 211114555015264) (lf 103364025614356) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 33537319477269) (lf 1035951068523839584) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466154191170060422) (lf 918836587021303866) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 1022435875286089788) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 999883785980215322) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3391869) (lf 13153894448) (lf 1335443)) (node (lf 12416524455) (lf 1135019264605519900) (lf 12416524455) (lf 12416524455)) (node (lf 15101206673) (lf 9298194958719975735382) (lf 15101206673) (lf 15101206673)) (node (lf 1958063) (lf 91268860657676) (lf 1958063) (lf 1958063))) (node (node (lf 112709673787531) (lf 810743599364210734) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824083) (lf 9150593961442522431532) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043033) (lf 1022435872199081998) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 101164599672846) (lf 16712130791) (lf 16712130791))) (node (node (lf 117657945956486) (lf 981896878013235276) (lf 117657945956486) (lf 117657945956486)) (node (lf 33538661785629) (lf 9150548929844295155764) (lf 33538661785629) (lf 33538661785629)) (node (lf 14967062742) (lf 1044959918857977888) (lf 14967062742) (lf 14967062742)) (node (lf 3195149) (lf 6936669408524805292054) (lf 3195149) (lf 3195149))) (node (node (lf 1812127759) (lf 1135033558861054054) (lf 1812127759) (lf 1812127759)) (node (lf 15638012103) (lf 8486511182484352008250) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 1044959921408114758) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195205) (lf 8191291202118238208026) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 95666437472284) (lf 114361826410556) (lf 581639)) (node (lf 12550791339) (lf 1008926169741606940) (lf 12550791339) (lf 12550791339)) (node (lf 14564352149) (lf 9298185957018279116896) (lf 14564352149) (lf 14564352149)) (node (lf 974899) (lf 7305793435686459179020) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1116988374160179246) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 1026916379263418414) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066907) (lf 1022408384944848918) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531563521933528) (lf 5903633724897170210836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563877015) (lf 136348368306254) (lf 14563877015) (lf 14563877015)) (node (lf 12685090977) (lf 1008908577555300406) (lf 12685090977) (lf 12685090977)) (node (lf 6510288929) (lf 137999849750566) (lf 6510288929) (lf 6510288929)) (node (lf 3408159) (lf 8191102048734865047574) (lf 3408159) (lf 3408159))) (node (node (lf 15100813465) (lf 1116987273641295900) (lf 15100813465) (lf 15100813465)) (node (lf 981896882577490058) (lf 1135019264605536332) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 892971) (lf 7969633027961332547596) (lf 892971) (lf 892971)) (node (lf 3424599) (lf 828750298540867616) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646727) (lf 123154362794012) (lf 122060286967896) (lf 1646727)) (node (lf 130304812884109) (lf 136347898544156) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038939215052822) (lf 1022398488668962828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056371) (lf 666610816350584846) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 1116991672695062580) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136297) (lf 1135002771931119662) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 1022407285701640218) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566525) (lf 7305631310497920057364) (lf 8389566525) (lf 8389566525))) (node (node (lf 102264984453258) (lf 1135024762768031830) (lf 102264984453258) (lf 102264984453258)) (node (lf 55530505183301) (lf 1135026961187029046) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 2056240) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 936831192039817238) (lf 3440941) (lf 3440941))) (node (node (lf 99517413499043) (lf 98959670804508) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724033677) (lf 1117004866230616140) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 5903633720499123699724) (lf 1958059) (lf 1958059)) (node (lf 3318163) (lf 8191327234213792120864) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 11140464678) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 102259816349724) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 136347898544206) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 7969714092754625363980) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403045515) (lf 963864887183458348) (lf 10403045515) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 9297996777246626889772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798001593970114710) (lf 1022399588314824718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 6125039686479826386958) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925139) (lf 1008908580038639674) (lf 12147925139) (lf 12147925139)) (node (lf 1126003273486450858) (lf 98964502659124) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6376087631) (lf 1022420480244023328) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 118757188632596) (lf 3416479) (lf 3416479))) (node (node (lf 51131384602653) (lf 1135030260326170720) (lf 51131384602653) (lf 51131384602653)) (node (lf 5436416071) (lf 102263037739066) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 16845946950) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277113) (lf 103364428267546) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106501) (lf 3506557) (lf 14898937904) (lf 106501)) (node (lf 15637881001) (lf 123151745400860) (lf 15637881001) (lf 15637881001)) (node (lf 6107586627) (lf 9150593986731289870426) (lf 6107586627) (lf 6107586627)) (node (lf 130857723298000) (lf 101164465455116) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 918813498284261508) (lf 918829990421299246) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661720085) (lf 9298185928430976794668) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711884953) (lf 1044959917650018318) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 107761669537806) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 1035940073407561804) (lf 2214797335) (lf 2214797335)) (node (lf 11658900734476825231388) (lf 9150593965840568942644) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6510338141) (lf 1022420480512458788) (lf 6510338141) (lf 6510338141)) (node (lf 3326221) (lf 8191048005539336503318) (lf 3326221) (lf 3326221))) (node (node (lf 10551960966120767406094) (lf 1135043454465704056) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 14564335817) (lf 8486529196882861523002) (lf 14564335817) (lf 14564335817)) (node (lf 15638257865) (lf 1044959922079203408) (lf 15638257865) (lf 15638257865)) (node (lf 3342661) (lf 1044919782925369370) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 8925921308) (lf 936852082760745020) (lf 1630343)) (node (lf 1417261) (lf 1026943867054456860) (lf 1417261) (lf 1417261)) (node (lf 134154915823812) (lf 1035951068054077536) (lf 134154915823812) (lf 134154915823812)) (node (lf 111830139851395718072385586) (lf 972854491500707852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957263) (lf 95666572345390) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 8264979110216524578862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126021967331868826) (lf 1022418280549646358) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1121531562716496056) (lf 5903651739295679725588) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416458905) (lf 138546787237895) (lf 12416458905) (lf 12416458905)) (node (lf 1540256) (lf 981896874993221686) (lf 1540256) (lf 1540256)) (node (lf 123710025113761) (lf 15235072038) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522847) (lf 103364159832086) (lf 3522847) (lf 3522847))) (node (node (lf 2617548835) (lf 95661135872028) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 963882478899740748) (lf 42336231399437) (lf 42336231399437)) (node (lf 811083) (lf 5903624713299868942348) (lf 811083) (lf 811083)) (node (lf 3227993) (lf 107762877497376) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646725) (lf 136348368306204) (lf 8191291225207982391364) (lf 1646725)) (node (lf 8707709974640019669132) (lf 783720901618548780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610110881991) (lf 1130491476795719692) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 6124994650483552600078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 102263507337270) (lf 1812111379) (lf 1812111379)) (node (lf 12416622761) (lf 9150566940944269787182) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441746460) (lf 846761398985261082) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 114852565098911132447113276) (lf 8191075026037589147668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 981886983751221386) (lf 1008926172224684122) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13758931139) (lf 1135030259721961526) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076773038304280644) (lf 138003205521456) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440943) (lf 720660605996105754) (lf 3440943) (lf 3440943))) (node (node (lf 8412490009117514285188) (lf 963869282075574300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 936861435992506508) (lf 1026938369496236110) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056363) (lf 7674521151578461880332) (lf 2056363) (lf 2056363)) (node (lf 3457381) (lf 7305658340891777351716) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 107763280150566) (lf 1597573)) (node (lf 7046766631) (lf 1135009369000722460) (lf 7046766631) (lf 7046766631)) (node (lf 12396644407632502259728) (lf 9298140915524447191126) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1957999) (lf 6789140486433576091660) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 1026915281966759980) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 9298077842039919706156) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498008) (lf 1130491476929937422) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147479) (lf 720654011879129102) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 1035930177937129530) (lf 3691192343) (lf 3691192343)) (node (lf 1126002723126591642) (lf 9150422829054728552500) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523604055) (lf 1022425977802244128) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 7305793440084505690132) (lf 3383707) (lf 3383707))) (node (node (lf 51131384569869) (lf 1035953267547095140) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973286981) (lf 9298122885732774887482) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 16846143582) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 114359544709146) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3408255) (lf 103366441533496) (lf 1155205)) (node (lf 3959808043) (lf 138546787237916) (lf 3959808043) (lf 3959808043)) (node (lf 1728707) (lf 1026940570264436826) (lf 1728707) (lf 1728707)) (node (lf 15973810384) (lf 846753701934104588) (lf 15973810384) (lf 15973810384))) (node (node (lf 1171471) (lf 981880385204600878) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 9298276000423524368428) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52233044189211) (lf 1022408384810631188) (lf 52233044189211) (lf 52233044189211)) (node (lf 8120901689) (lf 9530212366) (lf 8120901689) (lf 8120901689))) (node (node (lf 3825410069) (lf 1135019265209892940) (lf 3825410069) (lf 3825410069)) (node (lf 103916399665325) (lf 9298185932829023305780) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555800657) (lf 1022425978070679588) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195157) (lf 87970996813846) (lf 3195157) (lf 3195157))) (node (node (lf 1288081172219478030) (lf 138547391611004) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 5302231115) (lf 9150620990736868098106) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 1130525566756962392) (lf 15638241481) (lf 15638241481)) (node (lf 3457359) (lf 90170691190816) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335897) (lf 112159246352412) (lf 122058944790596) (lf 335897)) (node (lf 33538393350157) (lf 123153758814236) (lf 33538393350157) (lf 33538393350157)) (node (lf 134154513055892) (lf 9298194966416557129828) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007251) (lf 666610813397794830) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 963869285229969460) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796951) (lf 837765196658720814) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555817037) (lf 1022431474689376278) (lf 53332555817037) (lf 53332555817037)) (node (lf 1040507) (lf 7674539170375017906196) (lf 1040507) (lf 1040507))) (node (node (lf 1946378259) (lf 981902375571374166) (lf 1946378259) (lf 1946378259)) (node (lf 4765294659) (lf 112158642372662) (lf 4765294659) (lf 4765294659)) (node (lf 123709958062240) (lf 1022431475763118118) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227941) (lf 118757322850326) (lf 3227941) (lf 3227941))) (node (node (lf 11476983971) (lf 963865983540641820) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140365) (lf 981896877409255500) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958125) (lf 6936642381429482881036) (lf 1958125) (lf 1958125)) (node (lf 3359067) (lf 10738171936) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384601) (lf 138546786828295) (lf 972891874896052304) (lf 1384601)) (node (lf 26941189316623) (lf 9150395803058917769260) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 1022418279878557708) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 675618015605342222) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013707411) (lf 119855693643830) (lf 12013707411) (lf 12013707411)) (node (lf 136901614280857) (lf 9150593962542034059310) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825498701915) (lf 1022431474957811738) (lf 69825498701915) (lf 69825498701915)) (node (lf 139105000063164) (lf 7231871355800711905300) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 51129505521691) (lf 1117012563281772634) (lf 51129505521691) (lf 51129505521691)) (node (lf 1630279) (lf 125352782102582) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 15235219512) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244337) (lf 7674566195271317061658) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 1035926877187244060) (lf 1368103) (lf 1368103)) (node (lf 52232238784583) (lf 117656200593486) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 5903651734897633214476) (lf 8389501029) (lf 8389501029)) (node (lf 3408231) (lf 828752497564123172) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 12348489776) (lf 1597575)) (node (lf 3825606697) (lf 1008918473160097820) (lf 3825606697) (lf 3825606697)) (node (lf 15101206733) (lf 9298167937122211463254) (lf 15101206733) (lf 15101206733)) (node (lf 8523735119) (lf 7674584201973245181964) (lf 8523735119) (lf 8523735119))) (node (node (lf 80999653353768227677749252) (lf 1116987274514333740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550840499) (lf 9298122878036193493036) (lf 12550840499) (lf 12550840499)) (node (lf 15101272279) (lf 15234875406) (lf 15101272279) (lf 15101272279)) (node (lf 8523800631) (lf 8191093037137563779086) (lf 8523800631) (lf 8523800631))) (node (node (lf 118207768879251) (lf 1135009369739460666) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570860085) (lf 9150503893848021368884) (lf 68723570860085) (lf 68723570860085)) (node (lf 123160269373654) (lf 124805307924512) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260681) (lf 999880487445692436) (lf 3260681) (lf 3260681))) (node (node (lf 6375612443) (lf 1135032459483644004) (lf 6375612443) (lf 6375612443)) (node (lf 7047159881) (lf 9150566947541339553850) (lf 7047159881) (lf 7047159881)) (node (lf 8781695141208057757862) (lf 124807858061382) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 882790195534528538) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3539327) (lf 936849883737489464) (lf 1105927)) (node (lf 11611234467) (lf 1035945568885194780) (lf 11611234467) (lf 11611234467)) (node (lf 14430134419) (lf 1117012562812010586) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 118756651761676) (lf 958547) (lf 958547))) (node (node (lf 79174434898054) (lf 1026916381612605486) (lf 79174434898054) (lf 79174434898054)) (node (lf 103915996995733) (lf 9150395804158429397038) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357961242) (lf 1044959918052671508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 936826793993306126) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5973155865) (lf 117656804573262) (lf 5973155865) (lf 5973155865)) (node (lf 16980091061) (lf 1035926878798266420) (lf 16980091061) (lf 16980091061)) (node (lf 53332555735073) (lf 124805576359972) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162391) (lf 6936714444521079078934) (lf 3162391) (lf 3162391))) (node (node (lf 6509830173) (lf 837764092583575580) (lf 6509830173) (lf 6509830173)) (node (lf 14698520779) (lf 1116994970625966138) (lf 14698520779) (lf 14698520779)) (node (lf 9150634525732254580904) (lf 5460875833932270125068) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244369) (lf 10737811488) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1106053) (lf 117656804573212) (lf 118761215164496) (lf 1106053)) (node (lf 103915460059301) (lf 1117019159478976540) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232775720983) (lf 1117019159881777254) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 7231790287708884205582) (lf 2023635) (lf 2023635))) (node (node (lf 10805715087) (lf 1026919680013271092) (lf 10805715087) (lf 10805715087)) (node (lf 11437512781245968695318) (lf 9298077843139431333934) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398229021) (lf 1130525562327777302) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056411) (lf 6051252713483388846100) (lf 2056411) (lf 2056411))) (node (node (lf 3959644171) (lf 1117010363385823237) (lf 3959644171) (lf 3959644171)) (node (lf 14161600707) (lf 1117010363385823286) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1044959919260631078) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 7674728322658879438870) (lf 3211559) (lf 3211559))) (node (node (lf 55528894341157) (lf 1035923578652311580) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 9298185946023162839116) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941675) (lf 7969660049559096819724) (lf 1941675) (lf 1941675)) (node (lf 3490139) (lf 8191246169420499304480) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 9060728860) (lf 1138699) (lf 1138699)) (node (lf 11142328842320922066958) (lf 1008900880973873196) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122609976533143) (lf 1022425976460066828) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 6789095451536813932558) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 125353386082358) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 9298185929530488422446) (lf 1531963) (lf 1531963)) (node (lf 6510338135) (lf 1130525562596212762) (lf 6510338135) (lf 6510338135)) (node (lf 8523849849) (lf 999880487445331988) (lf 8523849849) (lf 8523849849))) (node (node (lf 33537051025421) (lf 119855693938778) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023060679) (lf 138546921832502) (lf 127008023060679) (lf 127008023060679)) (node (lf 8707908163813707907236) (lf 1130525564609478712) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391797) (lf 90170288537626) (lf 3391797) (lf 3391797))) (node (node (lf 88859811084653856798556166) (lf 102258474139676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232104534087) (lf 119855223881806) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389500973) (lf 84671790792716) (lf 8389500973) (lf 8389500973)) (node (lf 3539303) (lf 118758262374436) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 286731) (lf 3539307) (lf 8191246171619522560036) (lf 286731)) (node (lf 1035920284480454790) (lf 138546787041308) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465358) (lf 125352782102606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941677) (lf 6936696424625011425292) (lf 1941677) (lf 1941677))) (node (node (lf 10403029131) (lf 837764097616855084) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 8264979109117012951084) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571222) (lf 1022439170599796748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072821) (lf 7969687072256372719630) (lf 2072821) (lf 2072821))) (node (node (lf 10182728842672787832836) (lf 8926511158) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104749883086422042) (lf 1008905279020384308) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 124805307564064) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 846758099980615700) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521685) (lf 1035951068658057312) (lf 51129505521685) (lf 51129505521685)) (node (lf 1035945575462789254) (lf 981886979388588090) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563847118798918) (lf 1130522266342981692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 101165404979226) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3416479) (lf 13959299120) (lf 1597587)) (node (lf 15637749927) (lf 112158642372636) (lf 15637749927) (lf 15637749927)) (node (lf 1008921229187940496) (lf 9298276023513268551766) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040911023) (lf 828739301008605196) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 95666437537838) (lf 112711552835723) (lf 112711552835723)) (node (lf 837768498751226002) (lf 9298167914032467279916) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272265) (lf 1130522263255973902) (lf 15101272265) (lf 15101272265)) (node (lf 16712130775) (lf 828740402936217614) (lf 16712130775) (lf 16712130775))) (node (node (lf 117657878806662) (lf 1008918475643289676) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570810925) (lf 9150566944242804670516) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 1022408385884373028) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 84672461881366) (lf 3244301) (lf 3244301))) (node (node (lf 6375563287) (lf 1135033558995271782) (lf 6375563287) (lf 6375563287)) (node (lf 14027399365) (lf 9150593969139103825978) (lf 14027399365) (lf 14027399365)) (node (lf 15638257893) (lf 1022435876628267088) (lf 15638257893) (lf 15638257893)) (node (lf 3227973) (lf 972862188082102298) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 95666571690012) (lf 12617220156) (lf 1171591)) (node (lf 11745452171) (lf 1117012562409111580) (lf 11745452171) (lf 11745452171)) (node (lf 16443449541) (lf 1026943868799320160) (lf 16443449541) (lf 16443449541)) (node (lf 811091) (lf 8191237151226128269324) (lf 811091) (lf 811091))) (node (node (lf 1140973581) (lf 1135002772535476270) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 1116988373153005614) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610245001371) (lf 1130494776001740822) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521933496) (lf 6789077440436839301140) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805780629) (lf 136348502523982) (lf 10805780629) (lf 10805780629)) (node (lf 12617973920) (lf 1035930175722176566) (lf 12617973920) (lf 12617973920)) (node (lf 6510223393) (lf 1130504672680280102) (lf 6510223393) (lf 6510223393)) (node (lf 3440927) (lf 10066722838) (lf 3440927) (lf 3440927))) (node (node (lf 15100813457) (lf 1135001672419213340) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 639588119074684940) (lf 909411) (lf 909411)) (node (lf 3473751) (lf 103364830920736) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1187973) (lf 125353251864604) (lf 14898937948) (lf 1187973)) (node (lf 1062952877763674276) (lf 138546921832476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 103367511432038389123694614) (lf 1022399588180606988) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 8191020979543525720078) (lf 1859795) (lf 1859795))) (node (node (lf 936836693155233932) (lf 1135006071070359604) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136281) (lf 95665967972398) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718491165) (lf 1022408385213284378) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389501021) (lf 7674566191972782178324) (lf 8389501021) (lf 8389501021))) (node (node (lf 119857170497674) (lf 1135024762902249558) (lf 119857170497674) (lf 119857170497674)) (node (lf 11953832472922519257092) (lf 119855223881782) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859747) (lf 138001997414448) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 8191291199919214952470) (lf 3457325) (lf 3457325))) (node (node (lf 99517413531813) (lf 837768490630152220) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323533) (lf 1135019264740130892) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859787) (lf 6936651388628737638412) (lf 1859787) (lf 1859787)) (node (lf 3514795) (lf 999887084515459104) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 6936804525309719674918) (lf 1138821)) (node (lf 2751782949) (lf 1008908577555300380) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412365) (lf 138546921832526) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 720652912367501324) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 981879285692973100) (lf 11476787339) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 837764097147093036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1130485979371716622) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 6789122473134578204686) (lf 2007221) (lf 2007221))) (node (node (lf 12147957909) (lf 1026922978548154426) (lf 12147957909) (lf 12147957909)) (node (lf 1126003273486450842) (lf 8264979113515059462196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523604059) (lf 1130506871300915232) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 9932865556) (lf 3482023) (lf 3482023))) (node (node (lf 33537050976269) (lf 1135030260460388448) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973286983) (lf 8265105217603160948794) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 15235481688) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309881) (lf 846761398515499034) (lf 3309881) (lf 3309881)))) (node (node (node (lf 172037) (lf 3539325) (lf 15570108464) (lf 172037)) (node (lf 1400875) (lf 125351037091868) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 9298167939321234718810) (lf 6107586579) (lf 6107586579)) (node (lf 15973843176) (lf 828739303424589836) (lf 15973843176) (lf 15973843176))) (node (node (lf 7527046280383705464964) (lf 95666571952174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337380) (lf 1026915281496997932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136904298930329) (lf 1022399588717477908) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131065) (lf 108861181181966) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825410071) (lf 1035940073541779532) (lf 3825410071) (lf 3825410071)) (node (lf 12685107381) (lf 9298167918430513791028) (lf 12685107381) (lf 12685107381)) (node (lf 53332690051105) (lf 1130506871569350692) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162383) (lf 720658406972850198) (lf 3162383) (lf 3162383))) (node (node (lf 1288081172622163990) (lf 1135043454599921784) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 15638077641) (lf 9150611983537613340730) (lf 15638077641) (lf 15638077641)) (node (lf 15638257833) (lf 124809066020952) (lf 15638257833) (lf 15638257833)) (node (lf 3375437) (lf 6125057710773940551712) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598023) (lf 9060139036) (lf 999902477678247996) (lf 598023)) (node (lf 26941055131661) (lf 1035951066443415580) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761350267028) (lf 9298276029010826690656) (lf 118761350267028) (lf 118761350267028)) (node (lf 2023669) (lf 999876089399181324) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 98964972421172) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 8412553062806469427246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126021967331803290) (lf 15234940950) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1121530463204868280) (lf 6789095454835348815892) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563942553) (lf 138547525812302) (lf 14563942553) (lf 14563942553)) (node (lf 1507488) (lf 1008918473160097846) (lf 1507488) (lf 1507488)) (node (lf 123709622460577) (lf 16845684774) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211553) (lf 8191201127926667378710) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 837765192095219740) (lf 11208532131) (lf 11208532131)) (node (lf 51132458688525) (lf 8265123241897275113548) (lf 51132458688525) (lf 51132458688525)) (node (lf 811051) (lf 6051198665889813790732) (lf 811051) (lf 811051)) (node (lf 3277145) (lf 108862389141536) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253521) (lf 136348502523932) (lf 999906875724759108) (lf 1253521)) (node (lf 1062952877763625100) (lf 6862999537914772619308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804653084887) (lf 1022407284762116108) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 6789077437138304417806) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 112159112134710) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 9298140893534214635566) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1022420479841370138) (lf 1826911) (lf 1826911)) (node (lf 139105000128748) (lf 6125057704176870785044) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 18143888236565) (lf 1008926172358901850) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758963909) (lf 123153758814262) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076773038304280612) (lf 15234465840) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457327) (lf 6789122479731647971354) (lf 3457327) (lf 3457327))) (node (node (lf 8412526037914533249156) (lf 981883680853491740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062963875027697804) (lf 1035945568885194830) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1663147) (lf 7969669056758351577100) (lf 1663147) (lf 1663147)) (node (lf 3506533) (lf 11006246948) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 118758396592166) (lf 1138823)) (node (lf 3288670245) (lf 102263037575196) (lf 3288670245) (lf 3288670245)) (node (lf 12396644407632368042000) (lf 981902374967394390) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523735143) (lf 6936714439023520940044) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 1026915279751708679) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 918828890439909420) (lf 3691421747) (lf 3691421747)) (node (lf 12691900403601495359512) (lf 1022407284896333838) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147447) (lf 8191075022739054264334) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 1116994971095728186) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 9297996781644673400884) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 1022431475360464928) (lf 8523604047) (lf 8523604047)) (node (lf 3178761) (lf 8560172037099036901396) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 1035953267681312868) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047028805) (lf 963872583295090746) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 15571116136) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 118757591285786) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3441023) (lf 8191201146618365050936) (lf 1220741)) (node (lf 3959775267) (lf 8456355868) (lf 3959775267) (lf 3959775267)) (node (lf 1728659) (lf 9298194960918998990938) (lf 1728659) (lf 1728659)) (node (lf 15839592656) (lf 8191201122429109239820) (lf 15839592656) (lf 15839592656))) (node (node (lf 5301985295) (lf 1008901982968873006) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447603) (lf 1116987274044571692) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232909905995) (lf 1022418280415428628) (lf 52232909905995) (lf 52232909905995)) (node (lf 66527500640313) (lf 122055320911886) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893717) (lf 1135019265344110668) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021045) (lf 1026919679543509044) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321753) (lf 1022431475628900388) (lf 6510321753) (lf 6510321753)) (node (lf 3227925) (lf 7969714098252183502870) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 138547525828732) (lf 1318945) (lf 1318945)) (node (lf 6107537483) (lf 9298194943326812946490) (lf 6107537483) (lf 6107537483)) (node (lf 15638241449) (lf 1044959922616074328) (lf 15638241449) (lf 15638241449)) (node (lf 3490127) (lf 738678305993293856) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598041) (lf 5234720773) (lf 114362497499206) (lf 598041)) (node (lf 33538124849165) (lf 1117018059967332380) (lf 33538124849165) (lf 33538124849165)) (node (lf 134154915709076) (lf 1035953267077333092) (lf 134154915709076) (lf 134154915709076)) (node (lf 2007219) (lf 6789068429939049660430) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 981883683739484212) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 918829986730311726) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057755) (lf 1022435872735952918) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007707) (lf 7969687075554907602964) (lf 1007707) (lf 1007707))) (node (node (lf 3959660571) (lf 1008923973201428566) (lf 3959660571) (lf 3959660571)) (node (lf 13356277955) (lf 138546787237942) (lf 13356277955) (lf 13356277955)) (node (lf 123709957996704) (lf 1022435873809694758) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260709) (lf 10067083286) (lf 3260709) (lf 3260709))) (node (node (lf 12013854883) (lf 981880382318559260) (lf 12013854883) (lf 12013854883)) (node (lf 51132458639373) (lf 9150593979034708475980) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941731) (lf 81373255860236) (lf 1941731) (lf 1941731)) (node (lf 3391835) (lf 122056528871456) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646745) (lf 138547525812252) (lf 999913472794525776) (lf 1646745)) (node (lf 11142328842871013457958) (lf 9297969755648862617644) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 135804250415255) (lf 846753702403866636) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 8191029986742780477454) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161191059) (lf 123154228576310) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 9298167915131978907694) (lf 16711622825) (lf 16711622825)) (node (lf 6510338139) (lf 1022435873004388378) (lf 6510338139) (lf 6510338139)) (node (lf 1139548161054703804) (lf 828743699055116308) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15944730714125) (lf 1117012563415990362) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 126452293746742) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474179749) (lf 1130512370469748792) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260721) (lf 7969714100451206758426) (lf 3260721) (lf 3260721))) (node (node (lf 56628540153895) (lf 1116991671687872540) (lf 56628540153895) (lf 56628540153895)) (node (lf 61028331806791) (lf 1008926169741606990) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315693645) (lf 6051225687487578062860) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 103365099356196) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 101161244229680) (lf 1204363)) (node (lf 7046832169) (lf 1026932871938015260) (lf 7046832169) (lf 7046832169)) (node (lf 123709085556881) (lf 1008923972731666518) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 738667310877016076) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000833945388945089052676) (lf 1135001673023848492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 9298140892434703007788) (lf 12148170915) (lf 12148170915)) (node (lf 16711885015) (lf 16845488142) (lf 16711885015) (lf 16711885015)) (node (lf 7986798679) (lf 91268994875406) (lf 7986798679) (lf 7986798679))) (node (node (lf 83573018345606) (lf 102263507894330) (lf 83573018345606) (lf 83573018345606)) (node (lf 33539064438813) (lf 9298077846437966217268) (lf 33539064438813) (lf 33539064438813)) (node (lf 123160269373654) (lf 137999447457824) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293449) (lf 5903651740395191353366) (lf 3293449) (lf 3293449))) (node (node (lf 2214780943) (lf 125353252077668) (lf 2214780943) (lf 2214780943)) (node (lf 13490512069) (lf 9298140900131284402234) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 138001997594694) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309885) (lf 8191237158922709663770) (lf 3309885) (lf 3309885)))) (node (node (node (lf 122887) (lf 3309953) (lf 999900278654992440) (lf 122887)) (node (lf 12550774955) (lf 1117010363385823260) (lf 12550774955) (lf 12550774955)) (node (lf 14698569923) (lf 1135026961321525338) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 9395994636) (lf 958515) (lf 958515))) (node (node (lf 783705509597364358) (lf 1035923580733145134) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 99517816152213) (lf 9297969756748374245422) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608357357895706) (lf 1022401787874983958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238745) (lf 8191291195521168441358) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10268893333) (lf 119855827861582) (lf 10268893333) (lf 10268893333)) (node (lf 16980091053) (lf 9298276004821570879540) (lf 16980091053) (lf 16980091053)) (node (lf 6510321697) (lf 1130525563267301412) (lf 6510321697) (lf 6510321697)) (node (lf 3277079) (lf 90170020102166) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777241) (lf 918828887084204060) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758980235) (lf 1135009369135480890) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 5903597691702104670220) (lf 909421) (lf 909421)) (node (lf 3260753) (lf 87967104630816) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187975) (lf 119855693643804) (lf 13959397456) (lf 1187975)) (node (lf 103915460059277) (lf 1135033558256893980) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 1135033558391292006) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 7305577264003856629774) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 1026919680147488820) (lf 14026940559) (lf 14026940559)) (node (lf 11437512780695877238806) (lf 918829989951537198) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 68725718605853) (lf 1044959918186889238) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056379) (lf 6789122476433113088020) (lf 2056379) (lf 2056379))) (node (node (lf 6107389979) (lf 1117010364258517078) (lf 6107389979) (lf 6107389979)) (node (lf 8338874188302428700867) (lf 1135024762163740726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 124806918242352) (lf 843875) (lf 843875)) (node (lf 3227943) (lf 882787996511272982) (lf 3227943) (lf 3227943))) (node (node (lf 88253503491431971867082756) (lf 1116988373152940060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082829) (lf 1026932873683042380) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 666609716838957068) (lf 1958115) (lf 1958115)) (node (lf 3539291) (lf 936836689597956128) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1006739467) (lf 783720902088310828) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 1026915279751790636) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804653068439) (lf 1022431474018287628) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114405) (lf 6936669404126758780942) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 126452763508790) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281258) (lf 1026916381008625710) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 69825498701903) (lf 1044959918455324698) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523849825) (lf 101165002326036) (lf 8523849825) (lf 8523849825))) (node (node (lf 51129237069837) (lf 119855828156506) (lf 51129237069837) (lf 51129237069837)) (node (lf 127008023044291) (lf 8265060181606887161914) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1044959920468590648) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 91269800181786) (lf 3424565) (lf 3424565))) (node (node (lf 127005338443943) (lf 112155286749212) (lf 127005338443943) (lf 127005338443943)) (node (lf 43435743043599) (lf 1117015860944044110) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315497005) (lf 7969687071156861091852) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 11006607396) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286739) (lf 3285391) (lf 8191291207615796346916) (lf 286739)) (node (lf 1035923583082487942) (lf 8456159260) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644900102929432590) (lf 1135033558256894030) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484325) (lf 87970325725196) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 918828890909671468) (lf 11476770955) (lf 11476770955)) (node (lf 130853629149326) (lf 8412553061706957799468) (lf 130853629149326) (lf 130853629149326)) (node (lf 9076770979996205891734) (lf 1130525561656688652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 693632414114856974) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 9060728886) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648923) (lf 1116991671687888948) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376087639) (lf 137999447097376) (lf 6376087639) (lf 6376087639)) (node (lf 3260675) (lf 108861583835156) (lf 3260675) (lf 3260675))) (node (node (lf 33537319477261) (lf 1117015861816655968) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646665) (lf 1008908577555464250) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 124807186972732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 828747000005984282) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3441021) (lf 14496235568) (lf 1597603)) (node (lf 12416524453) (lf 117653516173340) (lf 12416524453) (lf 12416524453)) (node (lf 1728595) (lf 1117010363788755030) (lf 1728595) (lf 1728595)) (node (lf 16040927441) (lf 9395634188) (lf 16040927441) (lf 16040927441))) (node (node (lf 112711552868493) (lf 95666571755566) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 1008900882987483180) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 124804099964942) (lf 16711950553) (lf 16711950553)) (node (lf 16577781975) (lf 103363622961166) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1008918475777507404) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 9298140896832749518900) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051161) (lf 124805575999524) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260685) (lf 7969687076654419230742) (lf 3260685) (lf 3260685))) (node (node (lf 6375563279) (lf 126452763705446) (lf 6375563279) (lf 6375563279)) (node (lf 14564270277) (lf 9298167921729048674362) (lf 14564270277) (lf 14564270277)) (node (lf 136904835916005) (lf 124808529150032) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260741) (lf 8191327230915257237530) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 98964972404764) (lf 122058407919676) (lf 1237127)) (node (lf 12550758563) (lf 1135026961187029020) (lf 12550758563) (lf 12550758563)) (node (lf 14564237461) (lf 9150621011627589025888) (lf 14564237461) (lf 14564237461)) (node (lf 811059) (lf 891789698207891468) (lf 811059) (lf 811059))) (node (node (lf 2214731791) (lf 1135002772669693998) (lf 2214731791) (lf 2214731791)) (node (lf 6936804533563976614036) (lf 1135002771930923054) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120410684874907) (lf 124804636475414) (lf 120410684874907) (lf 120410684874907)) (node (lf 1121531563521802424) (lf 82473304375316) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416393365) (lf 138546787237893) (lf 12416393365) (lf 12416393365)) (node (lf 1540280) (lf 1135009369000722486) (lf 1540280) (lf 1540280)) (node (lf 123710025179345) (lf 1022420480646676518) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473695) (lf 999881586956959766) (lf 3473695) (lf 3473695))) (node (node (lf 123156108083344) (lf 94566456066076) (lf 123156108083344) (lf 123156108083344)) (node (lf 51132727140427) (lf 9150548943038434689100) (lf 51132727140427) (lf 51132727140427)) (node (lf 909387) (lf 8190993956846249820172) (lf 909387) (lf 909387)) (node (lf 3490135) (lf 846764697050382368) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253509) (lf 126452763508764) (lf 15570108508) (lf 1253509)) (node (lf 1062944631225090188) (lf 7527055302971760164908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110882003) (lf 1022401787203895308) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 5682272792713718054926) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 1135006071204577332) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750265880) (lf 9150548926545760272430) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12839366271999406604316) (lf 124804904910874) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8389369917) (lf 7969714097152671875092) (lf 8389369917) (lf 8389369917))) (node (node (lf 119859250946194) (lf 117656670683222) (lf 119859250946194) (lf 119859250946194)) (node (lf 11953940561512599404548) (lf 1026943867054456886) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 124808529051696) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 999881586957320214) (lf 3522861) (lf 3522861))) (node (node (lf 125906229502117) (lf 918833285130780700) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886822541) (lf 981902372551442510) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859755) (lf 82472767504396) (lf 1859755) (lf 1859755)) (node (lf 3375461) (lf 6936723459416915230756) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 101166210285606) (lf 1204357)) (node (lf 3288670247) (lf 1035930175722176540) (lf 3288670247) (lf 3288670247)) (node (lf 101553310987325458780586000) (lf 8265123247394833252438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484269) (lf 8191075021639542636556) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 1008900883457245228) (lf 13624270987) (lf 13624270987)) (node (lf 1369121227842846736) (lf 918828887218683948) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12691900407449987498056) (lf 1130488178395004942) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023543) (lf 6936696425724523053070) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 1026922978682372154) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126003273486385306) (lf 8412553066105004310580) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 69825364418639) (lf 15235022880) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 122055723565076) (lf 3514795) (lf 3514795))) (node (node (lf 51129237020685) (lf 123154228822112) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047028807) (lf 8486466146488078221370) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288199) (lf 16846094424) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326265) (lf 8191201130125690634266) (lf 3326265) (lf 3326265)))) (node (node (node (lf 303109) (lf 3359103) (lf 114355383959600) (lf 303109)) (node (lf 3154485291) (lf 126450682937372) (lf 3154485291) (lf 3154485291)) (node (lf 1761491) (lf 1008926171754922074) (lf 1761491) (lf 1761491)) (node (lf 130857723298000) (lf 8191183108030599725068) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 918828891447050372) (lf 963865986695086126) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 9298194935630231552044) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9150593986187843141784) (lf 1022401787740766228) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121032793) (lf 114358739402766) (lf 8121032793) (lf 8121032793))) (node (node (lf 5972893719) (lf 1117004866700378188) (lf 5972893719) (lf 5972893719)) (node (lf 12685107373) (lf 1008905281033994292) (lf 12685107373) (lf 12685107373)) (node (lf 6510338137) (lf 15235055652) (lf 6510338137) (lf 6510338137)) (node (lf 3211535) (lf 6789122477532624715798) (lf 3211535) (lf 3211535))) (node (node (lf 1288081172622163982) (lf 136348368355448) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 15638143177) (lf 9298185936127558189114) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915977) (lf 138003205554264) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440973) (lf 738678303040503840) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598021) (lf 102263507337244) (lf 8560289152679581302844) (lf 598021)) (node (lf 33538393350181) (lf 1117015860944044060) (lf 33538393350181) (lf 33538393350181)) (node (lf 134154915823764) (lf 1117015861346893920) (lf 134154915823764) (lf 134154915823764)) (node (lf 2056437) (lf 5682263785514463297550) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 837768495663366196) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 9150422825756193669166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020317460381850) (lf 1022425977131155478) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056315) (lf 6936669407425293664276) (lf 2056315) (lf 2056315))) (node (node (lf 14564139161) (lf 9060728910) (lf 14564139161) (lf 14564139161)) (node (lf 12617973920) (lf 1117004865827602486) (lf 12617973920) (lf 12617973920)) (node (lf 123709958062288) (lf 1022425978204897318) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244321) (lf 107762206408726) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 918829986595848220) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140421) (lf 9150566957436944203852) (lf 51132727140421) (lf 51132727140421)) (node (lf 614443) (lf 666609713886167052) (lf 614443) (lf 614443)) (node (lf 3293529) (lf 114359947362336) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1384593) (lf 138546786828293) (lf 936857580318883910) (lf 1384593)) (node (lf 1433647) (lf 7527082324569524437036) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 1022408384273760268) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389599349) (lf 6936651389728249266190) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 117656670355510) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 981880384734838830) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 16845586458) (lf 53332690034775) (lf 53332690034775)) (node (lf 1139548161054703804) (lf 6789149498030877360148) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18143888236557) (lf 1026940570734198874) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369609413) (lf 1117018059967332406) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076771388835266596) (lf 138003608223792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522863) (lf 6936696432321592819738) (lf 3522863) (lf 3522863))) (node (node (lf 8412526040113556504708) (lf 1008905279020367900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062962225558880396) (lf 1117010363385823310) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023323630321834) (lf 675616916093714444) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539301) (lf 90166127886372) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 11140825126) (lf 1204359)) (node (lf 3825541157) (lf 112155421147164) (lf 3825541157) (lf 3825541157)) (node (lf 123709085556937) (lf 8412724221582542372950) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927759) (lf 90169349013516) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 1026915282100977708) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 1135001672419491884) (lf 3959857203) (lf 3959857203)) (node (lf 103972048137830297584074776) (lf 1130494775464869902) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800679) (lf 6125057700878335901710) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838921751) (lf 1116994971229945914) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504365) (lf 837768495193604148) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195735) (lf 1022435873407041568) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 891794096254402580) (lf 3211529) (lf 3211529))) (node (node (lf 2214813719) (lf 1117018060839911524) (lf 2214813719) (lf 2214813719)) (node (lf 5973352521) (lf 8265123232001670463546) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 1022431477910601798) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 10335518746) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3473791) (lf 12348784696) (lf 1351813)) (node (lf 3959775243) (lf 981902372551442460) (lf 3959775243) (lf 3959775243)) (node (lf 14698602707) (lf 1035947769519194202) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 107761535320076) (lf 974965) (lf 974965))) (node (node (lf 81605370723237347941498886) (lf 1008901983103090734) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740181) (lf 1135001672554086444) (lf 101716973740181) (lf 101716973740181)) (node (lf 50033349713947) (lf 15234924564) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643491687329514818043960) (lf 891790797719519246) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825475609) (lf 112159112544332) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021037) (lf 9150620987438333214772) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800609) (lf 1022435873675477028) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277077) (lf 720658409925640214) (lf 3277077) (lf 3277077))) (node (node (lf 2214830105) (lf 783720896249823260) (lf 2214830105) (lf 2214830105)) (node (lf 6107553867) (lf 1035930177333149754) (lf 6107553867) (lf 6107553867)) (node (lf 16712016073) (lf 124809468690524) (lf 16712016073) (lf 16712016073)) (node (lf 3539279) (lf 91270202834976) (lf 3539279) (lf 3539279)))) (node (node (node (lf 598057) (lf 9060335644) (lf 13288308806) (lf 598057)) (node (lf 90673421238059478307651620) (lf 1135032458745249820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761367) (lf 1135032458879664228) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 6936642382528994508814) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 1008905281503756340) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 8043699246124900122670) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 124804636835862) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007675) (lf 693635712649740308) (lf 1007675) (lf 1007675))) (node (node (lf 6107144219) (lf 1008923973335646294) (lf 6107144219) (lf 6107144219)) (node (lf 13624713411) (lf 8456355894) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976446263456) (lf 124805710577702) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309861) (lf 122055857782806) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 1008901980485435420) (lf 1351717) (lf 1351717)) (node (lf 100344827885064449117683724) (lf 9298167931624653324364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056429) (lf 7305577262904345001996) (lf 2056429) (lf 2056429)) (node (lf 3440987) (lf 127554087092256) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646761) (lf 8926511132) (lf 999917870841036888) (lf 1646761)) (node (lf 11142328842871013457934) (lf 810742499382820908) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 122609976631447) (lf 1022420478901846028) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 5903651735997144842254) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 123154362794038) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 1008901982499110958) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001999) (lf 124804905271322) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523735135) (lf 9932505108) (lf 8523735135) (lf 8523735135))) (node (node (lf 33537051025429) (lf 1135026961187028997) (lf 33537051025429) (lf 33537051025429)) (node (lf 56630151028807) (lf 1135043453861691446) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074085041039229124) (lf 1022431476971077688) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 720660608948895770) (lf 3309873) (lf 3309873))) (node (node (lf 56628540203047) (lf 1135006070465789980) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523106831) (lf 1117012562409111630) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 6789095450437302304780) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 8191201135623248773156) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 12616958000) (lf 1335435)) (node (lf 7046897705) (lf 1035940071326973980) (lf 7046897705) (lf 7046897705)) (node (lf 14027432081) (lf 9150611998930776129622) (lf 14027432081) (lf 14027432081)) (node (lf 7449731119) (lf 8191093036038052151308) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017446539126980612) (lf 1135001673158066220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 981879285223211052) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 1022425976594284558) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798647) (lf 9529851918) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 112159246368844) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860077) (lf 1116991671688085556) (lf 68723570860077) (lf 68723570860077)) (node (lf 15034212570) (lf 1022439171941974048) (lf 15034212570) (lf 15034212570)) (node (lf 3326217) (lf 693636809208578070) (lf 3326217) (lf 3326217))) (node (node (lf 6375612439) (lf 125353386295396) (lf 6375612439) (lf 6375612439)) (node (lf 14027399367) (lf 981886981804605498) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1022439174492110918) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 891797394789285914) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 138547525812229) (lf 107764756545596) (lf 188423)) (node (lf 11611234443) (lf 1135024762163740700) (lf 11611234443) (lf 11611234443)) (node (lf 14698569875) (lf 8486529217773582450784) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 122055186694156) (lf 974947) (lf 974947))) (node (node (lf 95667176464518) (lf 1035923580867362862) (lf 95667176464518) (lf 95667176464518)) (node (lf 103916265447573) (lf 810743598894448686) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584816600607743361050) (lf 1022405086409916438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641238713) (lf 972855591012335630) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805780631) (lf 123154362794062) (lf 10805780631) (lf 10805780631)) (node (lf 139100905971885) (lf 1116991672091082804) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510288977) (lf 1044959919126413348) (lf 6510288977) (lf 6510288977)) (node (lf 3375389) (lf 8191093041535610290198) (lf 3375389) (lf 3375389))) (node (node (lf 53328528777233) (lf 981879282806915100) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698504387) (lf 981896874993238092) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 639588116121894924) (lf 893027) (lf 893027)) (node (lf 3293521) (lf 999887084515098656) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1253511) (lf 119855827861532) (lf 122059750096976) (lf 1253511)) (node (lf 103915460010125) (lf 126452293746716) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641372183) (lf 1135043453995942008) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 7674512145478718750734) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 1035926879268028468) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 1008901980485697582) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 1022405086678351898) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 6936696429023057936404) (lf 2072701) (lf 2072701))) (node (node (lf 120409073868947) (lf 1117010363385823239) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 117656200593462) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 138001326243888) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 8191237156723686408214) (lf 3309863) (lf 3309863))) (node (node (lf 88255274378863047984037892) (lf 1135002771930857500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 1035940072937799756) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056431) (lf 8191020978444014092300) (lf 2056431) (lf 2056431)) (node (lf 3195229) (lf 8191291205416773091360) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1812045835) (lf 783720902222528556) (lf 1812045835) (lf 1812045835)) (node (lf 131403384938639) (lf 1135001672419295276) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 1022435872064864268) (lf 135804116066455) (lf 135804116066455)) (node (lf 2040053) (lf 84671925010446) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 136348368306230) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446281242) (lf 9298276001523035996206) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6510338127) (lf 1022407286104293408) (lf 6510338127) (lf 6510338127)) (node (lf 8523817057) (lf 828743701471100948) (lf 8523817057) (lf 8523817057))) (node (node (lf 51131384569883) (lf 1026943869269082208) (lf 51131384569883) (lf 51131384569883)) (node (lf 963880284776317062) (lf 8486421110491804434490) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074083391570215076) (lf 15235252284) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 10335158298) (lf 3473717) (lf 3473717))) (node (node (lf 127005338427555) (lf 5234933788) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232104501263) (lf 1135030259721961550) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941733) (lf 693631314603229196) (lf 1941733) (lf 1941733)) (node (lf 3391851) (lf 122056797306916) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 999889283538714660) (lf 548883)) (node (lf 1035923583015338118) (lf 918836583665713180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644899552838074382) (lf 1135043453861691470) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 7305631306099873546252) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 918828887084204039) (lf 13624254603) (lf 13624254603)) (node (lf 130853629116558) (lf 8486340038001930223660) (lf 130853629116558) (lf 130853629116558)) (node (lf 9076798002144061472918) (lf 1044959917515800588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007269) (lf 8191048001141289992206) (lf 2007269) (lf 2007269))) (node (node (lf 10182836931263069331460) (lf 963872583899070522) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916399583387) (lf 1135006070465806388) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451407) (lf 1022418281220735008) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293443) (lf 114359142055956) (lf 3293443) (lf 3293443))) (node (node (lf 51129505521677) (lf 1117015861950873696) (lf 51129505521677) (lf 51129505521677)) (node (lf 4899528773) (lf 1035930175722340410) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 15235317828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522871) (lf 8191183115727181119514) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 753712) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 119852807864348) (lf 15637749925) (lf 15637749925)) (node (lf 6107619411) (lf 1135024762298269782) (lf 6107619411) (lf 6107619411)) (node (lf 15906709713) (lf 999876089398820876) (lf 15906709713) (lf 15906709713))) (node (node (lf 774698310208405636) (lf 837765197128482862) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638464533) (lf 9150611975841031946284) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 1130525561790906382) (lf 16711885001) (lf 16711885001)) (node (lf 136356019618006) (lf 846754801445732366) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1677910037) (lf 1026932874152804428) (lf 1677910037) (lf 1677910037)) (node (lf 68723570745373) (lf 981883683269722164) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051153) (lf 1022418281489170468) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293453) (lf 693636812161368086) (lf 3293453) (lf 3293453))) (node (node (lf 6375530511) (lf 126452897923174) (lf 6375530511) (lf 6375530511)) (node (lf 15638012101) (lf 1008908579568877626) (lf 15638012101) (lf 15638012101)) (node (lf 16712016103) (lf 1022439175163199568) (lf 16712016103) (lf 16712016103)) (node (lf 3293509) (lf 999883785980575770) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 98965106622492) (lf 8191237177614407335996) (lf 1368199)) (node (lf 12550758539) (lf 119855223881756) (lf 12550758539) (lf 12550758539)) (node (lf 16443449493) (lf 9298194964217533874272) (lf 16443449493) (lf 16443449493)) (node (lf 679987) (lf 8191291194421656813580) (lf 679987) (lf 679987))) (node (node (lf 3288473615) (lf 95666438127662) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 95665967775790) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967331868874) (lf 137998776008726) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9187586568371679461560) (lf 7969669061156398088212) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563877013) (lf 138547391594574) (lf 14563877013) (lf 14563877013)) (node (lf 12617973920) (lf 102263037575222) (lf 12617973920) (lf 12617973920)) (node (lf 123710025179297) (lf 1130506871703568422) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490079) (lf 101165136543766) (lf 3490079) (lf 3490079))) (node (node (lf 1335331) (lf 810743593928343580) (lf 1335331) (lf 1335331)) (node (lf 51132458688581) (lf 9298122895628379537484) (lf 51132458688581) (lf 51132458688581)) (node (lf 909355) (lf 5682263784414951669772) (lf 909355) (lf 909355)) (node (lf 3211609) (lf 8191201133424225517600) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384581) (lf 126452897726492) (lf 891820484533469252) (lf 1384581)) (node (lf 1062952877763674252) (lf 9297942734051098345516) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311441748167) (lf 1022405085738827788) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 5903633721598635327502) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 98964973010996) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 963865986225324078) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 105181121531399715726917660) (lf 1022418280818081818) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68726792364093) (lf 720657310414012436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 119859250946186) (lf 117656804900950) (lf 119859250946186) (lf 119859250946186)) (node (lf 11953940561512800755716) (lf 1117015860944044086) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731139018789) (lf 124809065988144) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408175) (lf 8560289131788860375062) (lf 3408175) (lf 3408175))) (node (node (lf 6641602578041397330052) (lf 98961281417244) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062963875027697860) (lf 1008923970718318670) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056395) (lf 7231799293808627335180) (lf 2056395) (lf 2056395)) (node (lf 3424613) (lf 91270471270436) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 103365233573926) (lf 1335429)) (node (lf 3825541159) (lf 1116994970222805020) (lf 3825541159) (lf 3825541159)) (node (lf 12396576851988690042896) (lf 9150566962934502342742) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906480301) (lf 6125057699778824273932) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476885643) (lf 1008900883591462956) (lf 11476885643) (lf 11476885643)) (node (lf 1369121227708629008) (lf 8486421102795223040044) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12691792317210438467608) (lf 1022405085873045518) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523817079) (lf 87970459942926) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 1035930177802911802) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 8486340042399976734772) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376054863) (lf 16845635616) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 127553281785876) (lf 3547567) (lf 3547567))) (node (node (lf 51131384569877) (lf 123154363039840) (lf 51131384569877) (lf 51131384569877)) (node (lf 5436416069) (lf 9150548933142830039098) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 2056284) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359035) (lf 108861986488346) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3383707) (lf 122052099670064) (lf 565253)) (node (lf 3959791659) (lf 136347495546908) (lf 3959791659) (lf 3959791659)) (node (lf 1794259) (lf 9298185953719744233562) (lf 1794259) (lf 1794259)) (node (lf 15973843152) (lf 103363488743436) (lf 15973843152) (lf 15973843152))) (node (node (lf 918828891648401540) (lf 963865986829303854) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568007182266614972436) (lf 1035922480751755308) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 1022405086275698708) (lf 1794139) (lf 1794139)) (node (lf 8121032761) (lf 118756785979406) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214797333) (lf 1117004866834595916) (lf 2214797333) (lf 2214797333)) (node (lf 16980091067) (lf 9150611980239078457396) (lf 16980091067) (lf 16980091067)) (node (lf 6510338081) (lf 16845668388) (lf 6510338081) (lf 6510338081)) (node (lf 3293455) (lf 6936696430122569564182) (lf 3293455) (lf 3293455))) (node (node (lf 1288081172622131214) (lf 136348502573176) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1663051) (lf 1026922978078392378) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1022439175700070488) (lf 16712016101) (lf 16712016101)) (node (lf 3440975) (lf 6789140497428692369440) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598033) (lf 112159112134684) (lf 13154091076) (lf 598033)) (node (lf 26941055082509) (lf 1135030259721961500) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070428668052) (lf 1135030259856408672) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007267) (lf 5903624714399380570126) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 918833288956182580) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 9297996778346138517550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956382669815962) (lf 1130512368188047382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024123) (lf 84672327663636) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 981902375437156438) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1135019264605519926) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 1130512369261789222) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277089) (lf 114359276273686) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 95662746484764) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 9298140910026889052236) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 6789068428839538032652) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342681) (lf 118757993938976) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646737) (lf 138547391594524) (lf 999907975236386886) (lf 1646737)) (node (lf 26941189349391) (lf 8264952087519248678956) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804250415303) (lf 124803965386764) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 82472901722126) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403094675) (lf 117656804573238) (lf 10403094675) (lf 10403094675)) (node (lf 136901614280873) (lf 8412724199592309817390) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690034767) (lf 1022425977399590938) (lf 53332690034767) (lf 53332690034767)) (node (lf 139105000128700) (lf 91269397528596) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 33537319477275) (lf 1026940570868416602) (lf 33537319477275) (lf 33537319477275)) (node (lf 8412634141899923931268) (lf 1135032458745249846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 127558583386160) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211569) (lf 87971265249306) (lf 3211569) (lf 3211569))) (node (node (lf 8412526040113757855876) (lf 1026919677798285340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1062963875027648652) (lf 1135024762163740750) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941613) (lf 8191029985643268849676) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 6936804524210208047140) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 122056931524646) (lf 1335431)) (node (lf 7046766629) (lf 981896874993221660) (lf 7046766629) (lf 7046766629)) (node (lf 14027432137) (lf 9150593984532266614870) (lf 14027432137) (lf 14027432137)) (node (lf 7449927727) (lf 7231862344203410636812) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 1035922481221517356) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 9150548925446248644652) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987383320) (lf 124804099604494) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800663) (lf 90169483231246) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546404981246148614) (lf 1135009369605242938) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504349) (lf 8265060178308352278580) (lf 33539064504349) (lf 33539064504349)) (node (lf 123160269373654) (lf 1130522264463933472) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227913) (lf 936830092528189460) (lf 3227913) (lf 3227913))) (node (node (lf 2214813711) (lf 1135032459349426276) (lf 2214813711) (lf 2214813711)) (node (lf 7047094345) (lf 8486484160886587736122) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 1022435875957178438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 122056126218266) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3506559) (lf 122058139484216) (lf 1613957)) (node (lf 11745468587) (lf 1008923970718318620) (lf 11745468587) (lf 11745468587)) (node (lf 14430134467) (lf 9298276025712291807322) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 114358605185036) (lf 958563) (lf 958563))) (node (node (lf 783705509597364358) (lf 1026916381478387758) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996995749) (lf 810743594062610478) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825608357357961290) (lf 124804502618132) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456473) (lf 8191246159524894654478) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972959257) (lf 112159246762060) (lf 5972959257) (lf 5972959257)) (node (lf 12685058221) (lf 9298194940028278063156) (lf 12685058221) (lf 12685058221)) (node (lf 6510321745) (lf 1130522264732368932) (lf 6510321745) (lf 6510321745)) (node (lf 3293461) (lf 8191075027137100775446) (lf 3293461) (lf 3293461))) (node (node (lf 2214830097) (lf 810742494416699420) (lf 2214830097) (lf 2214830097)) (node (lf 13758980291) (lf 9298276008120105762874) (lf 13758980291) (lf 13758980291)) (node (lf 16712016041) (lf 127558583386204) (lf 16712016041) (lf 16712016041)) (node (lf 3211601) (lf 828750296124882976) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869320014184452) (lf 117656670355484) (lf 122059079008326) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 125352782102556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232775721031) (lf 9298276032309361573990) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 81373390077966) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 1008905281637974068) (lf 9731956877) (lf 9731956877)) (node (lf 11437512781245968695334) (lf 8486421103894734667822) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 68725718605901) (lf 1022439171270885398) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072827) (lf 8191048004439824875540) (lf 2072827) (lf 2072827))) (node (node (lf 50031738724379) (lf 1026938371710943318) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 1035945568885194806) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 1130525563401519142) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162407) (lf 127553416003606) (lf 3162407) (lf 3162407))) (node (node (lf 55528357404707) (lf 1026916379263352860) (lf 55528357404707) (lf 55528357404707)) (node (lf 100344827939109294114947084) (lf 1008918475173527628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941707) (lf 7674512144379207122956) (lf 1941707) (lf 1941707)) (node (lf 3473755) (lf 891800693324169248) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7379454317793767374980) (lf 8455946247) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11142328842871013425166) (lf 918828887084285996) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 118211661586583) (lf 15234859020) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 693632411162066958) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013723795) (lf 125353251864630) (lf 12013723795) (lf 12013723795)) (node (lf 1116994424494424216) (lf 9150611976940543574062) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825498701911) (lf 1022439171539320858) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902529118) (lf 936830091722620948) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 51129237069845) (lf 1135026961791287386) (lf 51129237069845) (lf 51129237069845)) (node (lf 56630687948871) (lf 136347898544182) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229092) (lf 124806918537272) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 8191075029336124031002) (lf 3375413) (lf 3375413))) (node (node (lf 88858040197222780681601030) (lf 98964502642716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232238784527) (lf 1135026961187029070) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 6936669403027247153164) (lf 8389501005) (lf 8389501005)) (node (lf 3506535) (lf 114360215797796) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 999902477677985840) (lf 1597579)) (node (lf 11342766245) (lf 1117004865827602460) (lf 11342766245) (lf 11342766245)) (node (lf 15101206729) (lf 9150621006130030886998) (lf 15101206729) (lf 15101206729)) (node (lf 1958119) (lf 6936723446222775697420) (lf 1958119) (lf 1958119))) (node (node (lf 81000834017453136398098436) (lf 94566926499884) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550824099) (lf 8412724198492798189612) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509721) (lf 1130512367651176462) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 78071499980814) (lf 7986667575) (lf 7986667575))) (node (node (lf 963853893275631750) (lf 963882479503720524) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860061) (lf 1135006070466002996) (lf 68723570860061) (lf 68723570860061)) (node (lf 15034212566) (lf 1130525562998865952) (lf 15034212566) (lf 15034212566)) (node (lf 3178765) (lf 6789095455934860443670) (lf 3178765) (lf 3178765))) (node (node (lf 6375612431) (lf 1117019160485757030) (lf 6375612431) (lf 6375612431)) (node (lf 14564270279) (lf 8412724206189379584058) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 1130525565549002822) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 936833391063072794) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 94566925828124) (lf 108864268189756) (lf 319495)) (node (lf 11745452195) (lf 117656200593436) (lf 11745452195) (lf 11745452195)) (node (lf 14564352197) (lf 9150612004428334268512) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 127552744914956) (lf 974931) (lf 974931))) (node (node (lf 95667109314694) (lf 1116988374025961518) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 95662746550318) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825607806998102042) (lf 1022407285433204758) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136904835801273) (lf 999877188910809102) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416393367) (lf 125353251864654) (lf 12416393367) (lf 12416393367)) (node (lf 1135011022429913260) (lf 1135006070600597556) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332287299617) (lf 124805710217254) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490077) (lf 6789149499130388987926) (lf 3490077) (lf 3490077))) (node (node (lf 10625756950164750401552) (lf 1008900880973791260) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14698504331) (lf 1117004865827618892) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 78074720927756) (lf 893003) (lf 893003)) (node (lf 3342673) (lf 101165807632416) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384583) (lf 123154228576284) (lf 14496268376) (lf 1384583)) (node (lf 130304812884133) (lf 1135043453861691420) (lf 130304812884133) (lf 130304812884133)) (node (lf 103367511432038939215151126) (lf 1022395190134030348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 7969660050658608447502) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 1116991672560844852) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 1116988373153202222) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555702301) (lf 1130491477735243802) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389566557) (lf 87970862596116) (lf 8389566557) (lf 8389566557))) (node (node (lf 120409073868939) (lf 1117010364392734806) (lf 120409073868939) (lf 120409073868939)) (node (lf 55530236715075) (lf 1117012562409111606) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892579) (lf 1859632) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 8191246163922941165590) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414894044227608580) (lf 95665967710236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 130306155323589) (lf 9298276018015710412876) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958091) (lf 5682272791614206427148) (lf 1958091) (lf 1958091)) (node (lf 3342685) (lf 972865486616985632) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1812062219) (lf 810742499852582956) (lf 1812062219) (lf 1812062219)) (node (lf 96218677297294) (lf 94566456148012) (lf 96218677297294) (lf 96218677297294)) (node (lf 9076798002144061571270) (lf 124803965747212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114357) (lf 7305604285601620901902) (lf 16712114357) (lf 16712114357))) (node (node (lf 7748434236364146507923) (lf 138547391594550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446215706) (lf 1116988373556199470) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8523620447) (lf 1130493677161185312) (lf 8523620447) (lf 8523620447)) (node (lf 8389599329) (lf 8191183112428646236180) (lf 8389599329) (lf 8389599329))) (node (node (lf 18143888187405) (lf 1026943869403299936) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035937878814244998) (lf 9298077849736501100602) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 1022431477239513148) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 84668569747482) (lf 3522869) (lf 3522869))) (node (node (lf 783718705347707014) (lf 123151745204252) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 61028197523471) (lf 123153758814286) (lf 61028197523471) (lf 61028197523471)) (node (lf 2072813) (lf 8191048000041778364428) (lf 2072813) (lf 2072813)) (node (lf 3457387) (lf 7674728330355460833316) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p30379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ca2379d0b3163a02cc28a8b2121d22cec37988370e1a1d1c24383130c3609b436888e111be0cb4538822d0bf244540d9882102be0d2c05f90e11d62060c72b4821a22a20843fe914b0db62c1408a81b102e21ba431b85cf075e425a88ad14b035e045458250e9865e121a379c4870c361b44859914b0dee1a5c590851522a1121e30d914b0de6121c59191150e1243a489587470e1a20dc8c4512b829e27cc0af826d2296238458e80bf016606b40c48ea4a22b1bcc2438b2313e6053c30d86d122961d04418918722561bda874c6f3090e2c8c4f9815f11be208487491531676463c3398b2f0c0e182458c80ad14e2025c1938e30a1d31bcc2438b2302ba057c85984c30db643a42438b230de6186c368914b222a187c3a38b350e1a1a5441b86f6a1d3457c46f88e1225a27cc8748a71064e410a88ac14f13e6461c590914b163a4454582518f8da217bc37483272317180c5385187a166452c28a8b29163a06e48624487890e1bcc0a7861b0da2452c8a087d323071c244189188a283452c3b684ba890f45048c18b3b09ae121a8c1d1410c16460a8a0c6db2282457e3788b3a8de71bcc8af8b3a8de7461c59191410db6462c3798b3aa317461c591861b0da2452c8578a71045a17e48c588310e121db43d5518d874e01da8c5c61b2296462685e8b048f571f4c3fe87aaa30f238446f907ea2730ee484b507f8db641ec187907f053e0a8489c51858e32015a83dc6db0bd60914123907aa3072c6426c89f2a167452c8319127167642cc8c0d141164545fe3e6878b8fc21e2a8bec4990aa145ee20c91798c0218ba8bbc14905ed45ce310862ea26f1ffc2e750b3a2e627cc8a586db11c2237c89b8b3b2166418a8bac621050144de36d832f226e45d42f58308a2eb1bbc32884c6a2e71b6c8b983bf099545ce36d88e111be45c48b983109d6f0ddc75b51738db617ac1229078a2e31b6c333829f05420eec267516f8876009a89bc6db0cce0a7c89b84c6a2db1b6c2648667062142ce2718b19077242ca8b5c70910410c3636d8241061945a612085eca2cf0db41f35149a2921f028b2c6530cce11323e8c82f0fa1454e36d868322a5458e30d90bca2c301bc03981c4a2bf1b6c379515d9676456e59486fb1679456608a8f54a207015c88182e6a2af03d40915155865e1b6c184865322a717fc376515196520cbc37d8b3aa29f10c42198026a29b1b6c188514ba2962cf2243c6011631120624386590901452e2898b1ca293206441951478ab6161a893c5ff224d45162af856304011eae25b86430b9d0f5e1eb910f0f56190c3fdc7110ff6173a8a1cb3b2283136c4f9513f8b4618aa89ec6db06191f6638687d8a277208c3e95139877e0eea89bc09102ba0eee1de8026876f0eec1db8026a26b42c43e951338046058a898c3350c1a098a897d121106544b62b08563004d44ae34b8b20a253183c87451278db61a0c19786eca24b05544f9512384820a123b6c3b516391d9e2ad85cf0ffa1c243b387f1106209e42c383fd0ded1c2e2ad87910f2a1c2438587670fe21ffc13c858707f6173a387c70f0ed91da63b4912190321fca843d0870b9d447e1bb8586a23b1bdc8858272a237201c3ff5119852e0bea88bc2790b9a100a88ac14f016604540d8511384620a5c18151118d061baa887c4b707ae1f4441787aaa21b1f44417881e84ef1b4437b910b04ed1dae403876aa2171dac4038834823b02fc05e801b00d60472884c1ff0c46080a883c04703fe188c8685105806243f408642e585ca015c881c7890e33201438c510186a60dfa167c035043e072c0f542c5858a194c16750ff886a132287ec0f301e219a287dc299061143e62a4862e88cb11942358668a1ef00cc0a28076a1eb157c2c985eca1e7072c0f450f18d160b22877c545084543b67e5838d1fa943ae68883891a2543a636d823b0bd9439e023822100ed4396077810ca1c7130c2f650e181de051408650df846e183c86ec3b90bd9436e037806d00b6080c0128380a1b301241d08076a1af097405350d581de0afc08640a78062029a866c0472199434610f90d0a1a70d0480e50d1808e072c10150cf808e0884866c203001e01da20ac41500ed432e3c888230e81432636790c709760bf43e8863b0e22207c37450c78d9e1e3c3cb87110e1a207c3ec84b9097618e42df86e8a18b02cc0d650ab8daa0ecc0ab90ab0e221e3c3e890c38602191c25e50ab8e7a1eac8558192a1831b5c30286810dd942fe17982f500ed42f636886990ded16f62de86e9103e1c443c7880905f6172c32445bd8b7a170432482fb2177203440c8792a17312942a850a38da2428c84a86f6a16f20bc3c750b58db242ce21784c6a1631c244185079a0f2133a857c6db04760cb418650918bf64242856c60d0676099a846c5590cee17d484650ab8a860f5a854c2990599429e2ae85748de70c2c18686530bb21bca852c6d907721332851c6d102a60c6c11782fea1430bb4164509f874a1b0284ec15b0605426e08a81aaa13315741b6857ca12f10bc26650959062424e4118790a123025c12b508f852a0bea846c1d90ad9422e0ad82310972191c18150898b9e20c4843c8230ff94216369815b05fd420e417882ca1031c3441b507f899a199c187507d812e064a83dc4cd20f310ec21e8026a0ef13d41d883770801) (ReplayFast.packedGroup 6 0x35ca259c6d91272259c283895085a3011c0218045192a330c6a78d5708ba0ff449c426f8ce617c42ac86cd0bd2177424d84a900ee0114021804722960a0c6b0918f2326185c34e81f50b0a32546a18d4119861fc43f9826f05a2208c40c87fd101620cc2e78649084e12cc37b8966a327269c37d8982a31f23d437d8904a2a7135c2698924a2971b644b586fb12f5229616982711149358646486fb116934ee69d8d4b9a9613b427784f117e1352e6a58bff0a02306a6a5c5030a0e2f9a69dc6d91a7630b4606cbf30a1a303269dc6d9132613d660984f517f1264e27b84fb17c91e468aa85b711b617743178791132534ae0a0811a993712ac556c42100ed264e32a864d0d8a17a42ee8d610696052c07080770086011c1428c9b1a9609c44624791a2aa1afc2ee862f0b4e16dc2ce83d70aca236c2f482ed05ea1e444c990bf21ce010c4d18901050623e446249938bba18bc2f480df01c2108406d8265059e35841408d8d1a96343c64d854104e22bca3c8c56503de264c03b80e10f21264e44e899311c91e462b281ef0ab21b3432f865500ee037c210841d1a560e0c69d8791021e2ab44c98b3f17b22cda556caad17b22ad269dc6d91a76264c54d8ab50a0e2a5269dc6d9167e2c942838b1e9a57197c32a8d3b021e1e44275847f1a551e4616e86cd0db6452c2fa915313262cfc59b86950f21454e36d8b13174a076469b854119fd1eae34a869d16f11e468a8822f0d9a1eac16c87810f0e208c3cf879110720bec18a8b3f0c261bda3d5c6d90d9a2d845bc8b69169e184c37b84d107661eaa8a8c295052e2c1a8a5ca89155a29f455a8699052e184c37b82d9106636c640c87829a771b6432f86552296121428b8d3b1ada36c468f8c85049e1504551514b8cbe195427584831a55450633b90cf9032203640686489abb20c4155877990461de26a3c8150f911cae40d872a9a5f1f2440a874c9a571b646288c3b181614046134c5198a245046084c518a0614345fb4bd98d2a184c242848309d60dc437b912f0b052eb6416879493df2074390499383b234ba486c31d063221fa47cc1f51a950f5e2ee915111b617741eb85b70c55236e32a85dd0c9a16d431488b987521b021ebd18f2296433c2f485dd0db618bc31585a70d7e0f5c45c88db01be099c17688f922a62c3247cc31913dd236e17688db217e242c18c88d891b7243418c88da917317a42ee8b31219a351c5d68043132623e414181f511712eb632f864d217e43dc01b844e966303841a443d788121b6436685e90db631546178bad132e2664628807705da184c06f8421083a2cc41338c4118022f6455481ef09e20ed426885fb045e0c5469583d7049e35728c8c0e100ed463e867914b0c9a195436185b70b6a17743179191231e06cc1a65191932e266403b80e1069927be598831f13dd452e867914aa2a70c8c542514b85ea195432686c502960d32867c6550c9a433c36284a92322433c8a9914b0bba18bc8c7c64d0caa1b0c2da85b70d8a463c070834aa31f1b644ce896d0df6462c24e854b0a8a463c68f51918366433c1a5496f8bba18ba4b6c96f12da01da8c7c5030a0e2fa28c5c97d12fe01da867d1532296455411485b50b4e1afc17a91910db21b342f485dd0db618bc8c986fb232a433c8c5828112da242c4c8897d11ee22dc11881f5231d46562f485dd00b6108406d82851ac2326c1028aef04e2352a8c9c99d0842310c2a08d8ca3230d04687518f8d2a184c20c8927127e17dc1d98766a31717742f4828100ee010c45c91899ac2352c1388c9aa30f424c3c05183892e1c6602b87190f95457e8af87168a7f0e5409b853f092e460620987c922bf20543dc51558bba18aa3a8c8150ea126764cd899d00ed454e2ee91518b5e18aa8a5d1430db230bc36d8bad14aa055c67651438db21b6c0b241678936120a0b2c167003605928a0c50717dd44963108284a2330bfc88c84be88a7084c0ed444b88961944229511f86b20d4c224511b85420a7c1db51198f321e7c3ed51158d3e4452888c6d9222142c636b91108f8320643e047118e222c44188c31116791eae85887aaa1871f8c3d950b38daa055c26c90c28e231c442ff8b3aa12f1e7c3cc47118e22462a582c785105b201c3fa4711967a1c44417881f045e0c7436a85ef0bae175430085fd16322cbc2ac86730dd2135c591842f099a2c740a7861907620bfc3b6c5cf22361e52388c31d0f1e08bc582870d8daa4462384d0b7103d121e21384ed096d0c4618887d30e1220c48a58b1d0c3246221ddc55b223d0c463868b3b062217f459786730c022c64368914b160a27cc34c84e3231e207c388882d0dee186458e4311890e2ae412086db212e0eec33283108777425c85986d122960eec591876d224a12ea1ddc4871572090436d88e111be0eea859c4871572090436d88e111be42cc591912b0777188418882850bda0a7c150808d077544ae2f186630999445608a82daa1d30ddc2c150b38e1a450a84bc70d167643a48c084871572090485986db11c2237c84b50e9829e121c55c82410da242cc36d88e111be450459190978986057c0ae912d0c4217b2410c653053e11241b480268e1b121c55c824122a91bce0b881831d9d121e30d914b230627cc3e984870da21bcc5918155065e2cec26d91408de743a459d86f30df6)) (q (ReplayFast.packedGroup 6 0xaac2ac86cf006600dc3bf879f10261924212867d08a1341601a88c711ce266c4d288cb83b234122c3c6cf006600c401a887b113e21fc44888970c361a6433a85f103ea3f9c7108eef0b0e1ba40c6883e8ec300d40188d3700b2019c00781ff00c6002c47b88cb1206228c44085f103b2186c11683230ec2095405b8fe704e23a5a3b0c32303b219cc2f885590d9e1d843b288190f3e1f9c41588030ada1ba42e786fb078e23cc68588ea927315643f287770ad60aac2ce82dd0d851e0e68b880a8b0f0a4c2ac8827104a201c40c87f50f06161c2c282d706e216742b382a71271327e2af8c9e9a6f08ec1324d2f8ab21f942b58d298b3a18aa68dcfef1e720b4c7f24763900e1d8a68bc4a50895342e018803708320fba67fc231211d327e2d386a10ecd2c5e2d388f98c3e18aa3d8c67d0d851df640387b08edb17c42ac86750d9e00c401b891b0eda231c118829505f60ebc3c7882f0fca207c2b486e9078e0fb449a476d9236231c118829505f6185c3b644fb806600d447c40bb8176169c4d0859d006e179c4cb806500c600cc01a8b17193e1884651889b0c5e26c427d877d11c619fc17682cb0cb61b143f4c54b03891df630986950da217d42ac86770ad61f943f387e9105e2064403878f0fde1d843be858503e20a041158241122e0a5418a8cfe89f726844d886130d2a1b440328063006600d4033806903b2238c33f82ed058a0b2c47f90cd06260cac32d8281122e1b14115870d0a961e644c4879f1072251c27d86f6993f02ec2d389a100b2003c01a80671186080464f88ff1a0b07d47f34cff8602095c158817310dd327e05d85a7193e2682667c6d504620bea58bc0bb0b4e26842ce80370bce265c2ac8b170c42328c44d85f513621a543098cc711c619dc0ec856b0fca1fa441788070fde1df42c281f106920d2c140831305ba09041559151122d331e176834a99870aac3f488070ef9328e0188035046e099258bc0bb0b4e016400780671186080465180bb0b4e26840198031006a23fc0fa8eeb1c1e2c5c7d54ca38176169c4d088c3193f185c2ce80370bce265c2ac8033006a328c471867f05da0b1416588ff06260cdc19582910d3a07d444d89170b0a08b436a8c9e994702ec2d389a10c2e167401b85e7132e1564018803503b2226c132826b045608ec18989170daa0a5447f869d03ea161464fcbad05f532562f0862e99171dac3ca480d903210944064c81a1761922634c1d91a5102ee05d85db0c552c5e0bf886e92df082c6ac44ab80ae12ac04f4939806600dc7788f110b023c4a46dc82f0f1e0bea45ec031006a18ac2f08264817719f405d47678c3e165a05dc9b1128e02ec27d850d13122584385c6a3093a1b0205dc0bb07f7188431540bb8c3202ec47f8699117902ee01b85e7132e01640078067113602ec4d086a10c3e07fc2cb40bb8bea002c02c80630176230c00780670afe080438588ff00d2004402c857f06fe1a5411686190da200c401a81f507f64474126824f1c3d1c2e0338059001e15fc100806900220dfc34a85f5118608b40058063017618643688035062623fc0fa83fb0e16076438688e30656245a1fdc6950c321b440fa8e951fd20fec3b345e78aba179a45ec031006a09ac189833711c60994368822b0476245c37b82951062424c17d47f38fe620643d745e78cf616bc2ba426f84de00c401b88db0bce25bc1f688bc91f30bb416548bd806600dc32f864d0f5a018c21148af893611fa455c8070fd1202e44f86fb11191f2647386fb11a91eb6252844e8f23184c2c147398a42154a38bc8150e2e015a208c4110e63457c02b426f84de25ba366c4a90d89195640d873887af208c405864887ab0fd422d893884df0f5c3c891550b4e236c13783d50e62177402385e900860a0c32a9189117919562ee80470bd2010c141865f008a195402484850f5a36343668d888f5b011c47788f9115d1cc632a864d217e1b12259c4b302061f1c390c81d0e611b362ee80430bd20a0c022845b06ee331c6458cc304e222aa1eac8db07ae45543c8826f0812169c2db859d00b6030406f80e10842036c20e86a90caa193436282dd0ce617c42b285590cbe17a436d86cd0dca1134224810106ba0dbc8808569004a1f9c3f48819100e1eb43be83d51a2e34146348d0b0a660af40f58cff04ca32021eac1010dca0b7436d86a90a760f545bd82ed0f922c5a1eac6d909ae138c5f9872107620f52452c4d717ad1c863908d69026e229469781be8e43040416e85e90db61c8409b8d83057a07ac1328d371903093c5378a830f930a541564721805206fc3a5874d103a205439087c9114a328c6c1807b057a02640f5824f1a6d229636c8491092e11541c588a48d9b19cc2f885590d9a197c3268dad0892346c64081370a820d7488085691b361f9c1c58819092e20943e486e9102a061416848a58a2e34ec6cf47fd94ea0c6454544b38722125a255c9ef0e290b463a681be84df09bc070842101b6126c36c85171a76347c65382d103363362168c06b00b60482137c6bf0b4e16dc2ce85e90bba09bc2558545093a326c86c80450086011c14182d10966331c66c8c8b199e09c41fe88aa8967010c3fe8c9f0966329a3fec2d1008e17742f4804305061ff42598d79114a35b2259c45d09651ff602385dd0bd2010c1418d63114a) (ReplayFast.packedGroup 6 0x7e601f81f883ef00fc0fb41078056041a1b3c02f06cd077e01681de820700ac08145858ab6161238ec82f0e391eee41787ee8013201400447a5900a1e923a9c8050ea51c9640287248ee720143b947a3900a1eea3cfc8150f451d6e40a875a8e67205439947878f3e1e1a3b2c79f0ec91d263cf87488f8b1f8c3e247478fc61d1a39fc7e30e7d1f9e40391368fc3206440b477b90321dea3efc8190fcd1e763ce87de8f531e743d447cf8f3a1f3a3dfc79d0f7d1e6e3f0879a8eeb1f843ba475d8fc21d723aac7e10ea9200e3f0883a8fbb20743ee47a1903a1e82381c81b0e051d5e40d87568c9320443244801901e192238ec8090c91173e40185ce8e3720042e740578e3a015a38ac71b00ad1c4e38a80568e0b1c4c02b40098e0a0022383c70700111e663cc879f10721bda411c50b02b60bf432386d105fe173432085c70dee1f4e41888230fa612fa17dc6d505f50c0e36a830285fb1b5417e43018daa0c02374c6cf0dd11bde36886f689771b4c25d44bf8da612fa25bc6d3096d12e636984b8897b1b4c25e456b8ab215aa2b6c5590ad90d5e02483569303010c4c04d2b808a34aa27dc67f09f51d9e2af87669a171804685426f8dae09ba775c23722493a5610f91069c3f011c8844e0f809244026d6c23b2261367e02291569b371b6487f4d8d8db643ea6c4c21f21e5360e01990e09af300cc8724d738106435a0ffc04703fd080602382008407011c1014207808e081a1c0c04907010dfe024837e86fb01241be438380920e0a102c047040907a601a81e889971b6426544c98db21322267c6d9099d131e36c84c6899b1b6426646ef8dae1bba056c031015902a601880a886b715841ad410d8066043205fc043017d166e2af859a823f011408f4123808a048a090c045024102f602180bc816f010c05b40b9808602e2055c031015502be01880ae8237011408d45778aba15da2bdc55d0af516662af85988b2f157c2cb45958abe16520f3c03503cd07be01a81ee83d700d40f541ed806a07b21b7c03706dd0c2636d830886171b6c185430f8db60c3a2bcc55d0af115f62ae857c8de31b5c37846ed8dae1bb2375c6d70dd5345e0218d169adb1b6489c4791806a1e422f3c5fd0bcd328e3018ca29ad31b648954d63808e45126abc4a50aad353e25286c88e071c0c004441181aa0e242084d43811a17b26a0c5e5048e09143348d3b886e10e401340938bca024a259c133005e12ca049c5e3012644b2697c6130b091ece368861908061bdc84087b29a2f036c4c04d05846e036c06f828321a209921abc35706fd264632786570d81260604680b8927f010c0238282921b186c28980b3217a442c13c490b8a2614445f748dd8cf616bc36048db80921202466c5630bca07ac13248bd8762102c20146cd8cfa1b3245dc6950d2e30822bac67b213e15d245bc6a30cfa22ce24d86c4914f126c24047ad885a113a365c67d0f591b26364864b0d95225e71d8f0b02fe3f42441c16b02fe37f23ffc67d085e19a23fac7f50306061c6ee47f59e3205fc725479180be005c0f5478f9c0a3b7c0c68fd08f07395c78383f51e091dfe759905d07ea415a3b0cfcb1d1e0fd47e644a79eea3cd40d08e9087f3004c00a8162817719f425386c080b301a403380350066018c03280bb00b20fec2d3878f07f20c4c3bf82c585da0b121fcc58700d2019c031806500b20fec2d3878f0b3a02ec36780370bce1d842fc8783121623dc4c8899b045e1a74386855b0c261e543cc88070f3e1fd43ff88390f22173c37b83f9127d1e0e031806700ca0fec2d380690c421e3c3b487829027420c3f247838bf21b3c33987830f9208bc0ec829511b634ba3c1c78312351d8602c8ca30ec202ea3c7c62104824334140405980b2161e33f84fb0cce161a139c55b04e5161e019803708a109ce30b869d1025016605d80590ed21f2202cc0bb006e179c02c899b0df61da44be4059817609cc3bf805903b202ec124877f006a0cfc7f9405984e61b3c01b85e700b222dc4858891133622f430d8b170b3a33fc4c887950ab61a5440387f50b0a07d447b40598cea09cc367803100b2003c01a80670ab217c42c3829303fe327c441887b114e231c45d88bd04ca184c2ce822b0bc20bec317878f0f2a1bec417880711661f9440f87ff083215a437485cf078e22a2441c05900ce003c0ff8c9f04e6220a2c3c8a30be2156433a82730d9e00c401a80370b0e1d8430d88bd04ca167411585eb112e33fc3c78795105e201c3f2881f0ffe15a437485cf078e0fb4475489784e623a2441c5870ec222f42ce87690c361a642ac86cf0f0633fc3ca86fb100e26043fa881383ea16123c1c6fb12111dfe0188035062609ac48688cd0646220a3b6c13105c91da601980371a2d1d8601b80330f05161e01b85e71336227c45e8b170b3a1db44d2427384e619fc14c84fa84e70164033800f03fe327c01a80311a6e00dc2f3876104e6161c19188a111ba07d47f382531c41161e019803510f621fc44b81f51fce0aa4777427380b2019c00781ff006200d401b85871a0a1a643bf88a111b2237430d822d0ab207d48088fe71c42159c12785850ed209ca3bfc05900ce003c0ff8031006a1dfc45b899103ea3f9c710824f20111dfe34c805900ce003c0ff8065001a076408d82930cea00d47f38f3b05a6))) (q (q (ReplayFast.packedGroup 6 0x14c02784451dbe1e3c1ecc099244e040a0fbd251072a3f340fb80df1c0a036c7478fb900da2b7479883911f9200dc1c58fcb06a601241cc8fd5070a343468783c307b20f7c1be837f0d4a15fc2c485910bda3ed492a925f038e07247d8857303d207ac11e868b034210b4013866901f63dba92ac249049e3ec42b981cd03d107de56e8f3107223f241c58fcb06a601241ca8fcd07323f5492783851a1a343c8c68223044e08a47da8fb11f7e3ee40e482d324aa0f0c1f083d907be381412781f71d1e0dfc2c485ed011602e20fbc04f00aa09c403d925d03ed49561a9925495bb2b747e8525187323f541c88fc907163f2c1a9838524a92b761c58fcb07223f241c28e0f070a0e2c7e583911f920d4c928848b0aa22b7292fc04f00aa09c403d81f924bb02743acc9ef0eb12b761c58fcb070a0e447e4835324a23f4c2928adca4b7491c8c64add87163f2c1cc8fd50b120e141ca8fcd07223f241a992510b223ed47e98049249e496c06d8e8f050e3ee41388add0a262bd292dc5ab2319494623c837ca49f493c09f834aa49f0e149288fcf07223f241c58fcb06a60e547e6806b07323f5492e925b0b12343c68683d907be17b41f0805d00e2014c02780551e623ee41a590f71dbe1e3c073810324a61cd474787730116493c146525da4a23f3c1c88fc9070a0e2c7078fcaa4b7168c1b75259810602a292ad25506dd495e0478162a4ab168c1bf47378eaa1cda929cedf00a6013c1e183e11c0a1e3c03d8103244e026a928c14d0695493e13680b6a49b0e141c4838f1f96459c7e4524b80f602d2924c04f00aa0944144524784520d2a922c08101ae02e2921c08501be02a2920c4d709b628628c6c037231948fe69d8482a47b196c33384829a6f0e6c69b523b8392076a91cc231218a432c17f490d83ea243291bc0dd015d48d609e8120a467036405e52318106058a917c08902c548b606b80aea457186c37b522983423a3a913c7250e694896120914c8e7b1f4439e522381663ab2910c0f5023d487e14982d8a43b08c4842433386661bb290dc68b0cd14866306921786761bb290ac1d90cee15aa909c5cd0605484632086f6a41f0c64404520d865a46b2905c59d0ad5482634283390dd9481e2e086e8a40b08dc1425203846e17b2900c1d90555350614c8d411b1947fe1da861d080d47f689a84baa3f707d488a51f9863e055c8e351f7893a47ba25bc5c9096d478633a85f923c147d635091e4a3e70cac8f8c2ed068d47be35191e4a29719d48a551ed86e2101a8f5c42d090947a630c90bca3cf17dc37450e98bee43a28f2c67f05da1b128f1c13b02352c1634e81f504e62c1416b51e186461ba28efc55b0d3a433a8eec29906153bc630e8ef0a3b7091c89e51d9848246628ebc22f063a1c3213ac0b30c3a09d28eac71d103d474e16e88b6a3a30d4c22751cf85da0d128e6c0b30c3a22f2850c67f2141472e1da80b30c3a100a8e4c29705f9471e86382fca38b0c7c7c451c3828204828e0c221040946fe0368071038946f6226844b23771a1c1b751b9885a11328dbc15305f946d614c82c884bf097c2f651b3827a046a8d8c1e50c1215f28d7c22f05fd20862178d6d02be20828d6c23b061146ae14c8668a35308bc18051a7811602fa8d2c23b2331468e1228247229d468604280a6a33f052403b519d8772131a8cdc4d90975064e39f8192a3330cac6c65149a292117a8cbc4d102aa41f28cac3b90c0e0db4872854507cd463e2178448a313073c0f3516786a60df2855c42f21ca42ac1b683ad095a051c228515f86ba455e2168448a2ab0dbc2245151844607fa15ad0fd056a04328a5c3250dd1451633785688c931f643245139811202da89bc0ed023544c607a912b827e046a88ec1c3217d446624d86c0a1f7129487d47c5876a109c3f887f72276430c3e284bf080e0684231510f850a0a1c11f8202a21b0514086510b84820c22884d0e90975441e3cc8822a20b0a5417e5101854600740b050ff811202fa855c607215543ee33e86c0a1e743f408650ef8e2a1dd414650e9a21a1ba2107c21d041e2042872c42f06da112232ac1170caa1c12870c36d085a12643438448a1af181c8b350d5811202e2243c4d10766121a866c295060541f60dc907ca17717c42b450b38c0e1a1c855c36d214d20562058814a13f1814858509d8d061bba847c0db0179420689d84b8a0f3182c3755077884e135c1d984b685cb086417250118cf21b0a7f4c3b5096d3f9e07a811a9f571c543ba828e9e7316742b44f138a2a10d42634f118be21ba2782c23106053bc611687e69a6f0d4c1c04d2fa10e1fc249cc67712712f663688bd890430a844104cff89b242aa208c041082112ae01484aa99371b5488c48cd8da6443a2dec6cf0b79220e2ae88cc9077107c64d482f876642ca40ec143220909de30d827690371b6483c45758aba15d229fc0d30a7d206634d90e8902f1b5484e48158c2a41da408c55b1a5d1ffe36c87fe901f060c44148098daa33fa403c60304d520163018d36890f1b4c2434453805a114a08ec04502391fbe1d490ee8fc7051486a42ff8daa0bfa2b4c5590ad1160e2ad858283bb00b40ee41db805a076a1b2c02f06c90d8e0178362813b00a404e40998052026204dc0290135027e014809e822f00f408b41058056041205ac03b0169) (ReplayFast.packedGroup 6 0x196422641c78ba2177c1f540ab871a1c5a027c60d0d0a1bb2025c3db07c617b2003c215005a00f4095918480073ee40278fcb07123f340018e05070e3f241f080df03ee3f3c3f7804f1f960e247e680031c0a0e1c7e480df000e493c025804524b5012e0278fcb07123f340018e05070e3f241f080df000e00c40fb8fcf249e0e142228edf0c4a012c1b785b300ee010c0e3404b809e3f2c1c48fcd000638141c38fc907c2037c003924f0032007c1aa918d0156012c113824903b63ec21acc82d1001013e0018e0503ee3f3c0278fcd249a11a42389245038f3cc47e981a71d1d01562b7836e809f000c7028007249e00c406f83608097037c6868d0f248602a405785ed010609847b781751f85001e0fb8fcf070a3f54876839707263f347e480df07c2459c24c84228007012c0018fb1006a493c1c28007004200540728055044e01dc0278e8f01b63f341c78fc90ae6498412481e8809f00541c28035249e089c03b80e50046025405880e3009e3f2c1c38fc90ae6494c1b7404f870a013c0e341df81f619a20e3c02306f9015600380031f6200d40fb8fcf249e0e147ea90ed072e0e4c7e68fc900aa006c00a80db016e01dc8b38e0f0c4607ec2378596800f000c7d881f71f9e0e140038fd521da0e4c7e481c7043e459c707846f0ecd073e0738102838f43b47ea83931f920e5c7e68049006a493c1c2807701b601567479167009f07dc7e7846908e23f4c0d38f30800f000c7d8803503ee3f3c9278385044e001c35d868708861a2c2dc8fc91fa21e440f781eb059e15fc1c783d300ee09240e38fb51f9a036c39b400780063ec4113804b1dbe02540fb8fcf249e014c0278055070a343468780071f960e241c38fcd1f9210fc2b9878f03be19a40e781eb03d20a9412481070e6a1dcc14741df8d6e16e435284ad083210841b780192319001e0fb8fcf070a0d7c0018fb1044e493c01a90d9009607dc7e783851a1a343c00382a506ca3f241c78fcd01b63a3c0ef83590cd20f64136827103fe3ed21acc35908ce0df21ecc2a500963b7c0018fb100a60adc7e1818b2492041c399877086cb01241138edf006a02540fb8fcf00a6013c6868d0f087e15cc1a9878f0cd2041c0e7873503d2009c392824900f20262003c0031f62089c0fb8fcf1a1a343c0038fc9087e15cc33482c3839e07aa003c0031f62089c927803521b2012c76f8095071e3f3406d8e8f03be07ac0f382490f1e159403d8053009e026439187330f3e040c003836507a63f420efc07b0096000c7d8809503ee3f3c0278055070a34346878025038e072c0e78fb50cd209c42338fd10f1e0e041e9857f01361d640fc404b80063ec401a81f71f9e493c02783851a1a343c0258f6f00fa111422084471f923f441c9838702f60f4c7ea8fcb0136089c024872300ee1e7c0ef858d058619a41a7c2bb02190b0e113802121fa0b0c145c57103d5012e001804b1f61077e931856506ca0d3c1bf404ba49e00d43f18d7905820d0a001c1f71f9e0e146868d0f0516000c76f87531f920e1c7e5804b03be11042238fd103223f0c15c866906bf1634237838283bf493c6bc8f6f009b05ec7e8404b8ea63f24145824f03be000c76f83d904463ed40e4804f00aa3f441e9809f0e461c7c3a8845303ba0a941af924f009a012c0868d7901ca1c0c03e8f6e8ea7000c76f81f7088a3f3a1ecc03303ee3f3c92790d91f960e1c2228fc880070254080878f00050d8692390d8800b16441bf40038516077c127924f03b6000c1b08fcb070e3f248c6804500863cc474780e700f62b72001c053009e000c00283d886c3077c145924f0092093c0ed918d1f9207dc7e7805306c21cd492a4737a4be3a3a1b0c04f00aa1c943a9809f06c207720edc05300aa088c1148fb51f7e072415381070e6e076a145c24f012a07dc7e78053009e01541c28fd521da0e4c7e48353088a3b7c3c7828b0e46026404f800100060f0c081836f0e6a15943a981dc851702540fb8fcf07263f24222878f1dbe493c0298733020603940738f3108e2047a0efc24f03be3f54876839707263f347e480db1d1e01ec0fb8fcf070a111456e8edf01ce3cc4238916683bf093c04a804f24ba3f241c78fcd01b63a3c03d81df051649943a887230f1e0262932cfc9071e3f341c38fcb03aa07dc7e78055070a07740e48fb50b22498c34386270af90a2e92e8fc9071e3f3406d8e8f070e3f2c12781f71f9e0e142b2836124c615fc2c88fb50392497a0efd25d1f920e3c7e680db1d1e01ec036824f009e0a2c3a8872303be0262145c06d24ba3f241c78fcd01b63a3c1458005070e3f2c12781f71f9e01541c281dd0aca0d84931857f0b22497c7da526380da16e424d8382851701ec1c38fcb049e013c02a926301321c8c393871f0ea21dd4932828b03b949961c38fcb009e0134025805506be1c0c145c1c703923ed42c8820104da0a2a931c07b03bf0e1c7e581f71f9e493c0278055070a34346878441088e3f440c883d302f63f0c04e8f6f0e4635e43a882a50572077c33485650d6e16342dc525d849e4974000807b1d1e036c7e69261812a07dc7e78053009e111476f878f1fa2040c1e887350e4a027a92ec06d049e02540fb8fcf249e014c02784451dbe1e3c04c87230e66495608382a5054e3efc928c6bf05ed2b7604a81f71f9e)) (q (ReplayFast.packedGroup 6 0x4c0e8c287cb0929077e2fe857681fb03f40ef530180f64c0284cc60721314c06061809aa5ff1cd408252fd809602a297dc02f071e461297cc0d925914bde3568496a5eb1acc24952f381b602e2978c3ad25df052c19e52ed853a43c2975c02103fd162e2c5862104014ba62b985b888fb11f42475251829a4942973c59104054b961d08380a5c7037405452e181b202e296fc0dd014d4b761f08422a5b701f404d52d9845201da96bc42f09994b562d785fd0c554b4e3a581bea5a30f341b152cf8102035c05452cd87c202a2965c42f099102ae02080aaa593003400a8076a58f002c0098076a58b0f5c3f89146a587043433e90fca5831a8c3508380a57f08a42dc4365825e0d9295ec2bd1b05021604280870bd94aee23692b4a2ff125c8bf82e6a57315cc1b744e98dca13a2932c21f24c94a8601592a0a56f180c31752b582824882959c0d7014d4ac62168488867b00c406e8076809f0cf4027409d849e0272957c06b00e6180421152ad874216441ab52ab8ae20b3a954c0f51a554a9e216849b0cfa113a952c4230c020fb28b3c39b22cd485e306864f242d4a8e22d8cdaa53b1794133496fa53a25bc69e52a1a30a1cd40814269806a00c4134529f8bca19942ae85630c9e099c131926b253d026603e8098a53f0b240f5529d842e08446915293a526293294dca1d0b3e286a939c01300b602a215fc2bf24e534fe69f8d6f041a356269fc21b042234fa940c39f25014a661388ca899ef36d40b88cf68e7f1cfc3cb52979af201749355295827603b408652738aba158c93952938aba157c525859f14914a460688faaa51f010401e8ccca51b006c086528b8cae198c2af856106fe1212941c84725054a262e684bca50f15742b1822703d54a16031806d01be220a941cd130a7a3452940c55f0ac211a41c048478a82150c6d14845908a211c03b527f87460dba93ec2290c5549ae019926a8f53015c3d48366a4f720c484982fc996f49ec63f817f196d49ee0c1818718c149e693c8d1918fe05fc0b68cb7203e33d293cd27918ce05c40c18c65203e318293cc18702f6063466e901f195d49b66db817124d949de1018280a4eb037c21148b98cae193c1d588b88eaf1d5c3824be78a262f9a939c22503d530366a58c0ca4e3341c67e82a7195d49be6ce8daf08b6335a208c3f5082149b667d8db70306061c65c8c8724d703bc041912ca4d31f6c84b82fc8e331c6424747a58ba21764142447d8f4a1f2a23bc47708fa19a2933c221040549960e581e6a0f31a0c83c526383d60b3c1138596a4bf0a7c1228308a4b7050c086459b8b3645442ca52498afa089c8534821904235b28b8c15f23b5208600882990cce194c410836908a2407e0a38d789c6738cc7fa824f203d45be300841d01ba0faa4ecc0d92271275e2f5824522de131a4e9c3b9099527463339170938f17ac12282471035210621384be8667277c92d89d51f960ccc4e389dc86670ccc2528841108615562aa8421083e26d40e085508aab15540e081c3136a16d431849b5a17e01dc2db86c88eab177c2eb862e8aeb1a94381433393be15d43aa89db136a27444ee85ff066527464ef8755138f1be44ed49b58d0a1be44ee475593b227442ba85ef893647ba2bac9df0da227644e884eb0eaa210442189c724b627547e5851513ba274c4e786f9076a18644ed85ef0d4615d424e89d70ab2272434c829323d220d4419908311561f9c867822b084a497c4da8603065a22dc924826305e600840f5525f83b20c8c33e89388aeb1a8c36d855d0bfa19ec2d788dd0aee1b0c2ba84650942089414f807703ce0cb411d826701be18c2905c63103aa482a92ec55f0d4a486e216921aa1d341dc26b90e893b32104421925d1f96277492f89df0df2184c4ed89d90b4e18ca930c4550a41497e92e8fcb13ba13ac420884313be273c37c89db0c6616742d389d91032448441990bd139118ce92f86318c661744318525f8842151420f90bf0d9127362d785fd0c6517be7e589dd0bde17c42fb89d7139a16bc20c86329033156c40c525d93aa277c92dc6fd0df6276c4ee832f0cf21bba92ac13d023d494e33384c120f64532927c13f024145c626783bf22e1493621a847e85a31c5c16852498cfa1b14360910d0b3a113c923c35d0ad148fe33e9078a1331a1c84c519d8a2a4672876c0cd051202643b7c9ef0edd3f2e2ff90b09a83168c30f862890031f9c4004add844e07ba409c2930e391d56335875513ae19cc33b89dd138e1fbe19c86ee8fc70e9c1b747558eaa427c4ee47a78bfa16bc2bb82bf0d911d563d389d50cda276c2528675138e16bc3aa47a793be1f8c4eb8677138e1bec4ee85ff0f4d1f8e37d89dd0cd6181437547a78df648244ee479f845e0bea3c3c22f13691dc62ce90b28eb3072c0ff460983ca1824131475585da1b223a9c42d09591cde409856884d709ac13381e1047a009a392c36d08a11c0e36d8d408d7709cc0fa87f90f0e0b6a2c6c5b700b201da2b7c6bb0d6e19a208cc0210036046491f43ef81f203dc33443e987de175c1f4446f853e091418744678eaa1e9a229c58103f10f7e2b783df06dd10fe2c4837e87c7189c31285ec87b305fc081436581d205ac0814055874e180402a43618bfa16e2002c3a100090d7e020803d1ebd0d561d0838283ef0ee485a41db8c96) (ReplayFast.packedGroup 6 0x4c3a229c2250ee6114a9f8c1f50f264fbe6d882d6a7db16741fd53eb8042058225bc825103e433c3e884b6a7c734149f14ce987de048a3e1cce90f854f769ee8ba4a7d31a4c0fa82730d5e0b5a9f3d113175a09ca9f2c27f0446443a486c22d121944fe2fe913ea7c70eac21153e183ea02cc74d53df846e18229eec6f9174d4a269448302a6f31b541178c8187624de240bc223040917262e685c91902205a9edc29702b64e029ecc5f50e354b8e04192e2a7af0a5415853d585ba0d2a9e9c60b0dd94f4630c81530a2649ee93d86f6a6534ca40b053cf906e48aa9e6c5f5052a0c543cf81d926754f2e85b87e4a7931024318538f876a4e3a9e3c5e104cd4f162048402a14f17f485353c38c0609929a6d34b269a131a9e0c60304cd4efe0ad90c724394d5611b9354a77b02b49ad808709994eee0ea82aaa773424c2e59086859b00d401982cca76f04ec9ab53b583aa0b1a9d9cfb91e86066c74e514783ea451a1ebc6d521260f5a21dcd69087613325f3c51117cd4ec636c862121bd44d689a8fe897e74ec4289850b17e54ec6616850917fd45a63109168a68318849a044378906120421b837ea75f193c376523982a648e29c6c3070bd90f5e2e583d6887710ec21e938d0bd94eb67588f5303363f42409c6931025480e306921724054eae01b80350af9072e0e58264a75310649d3c601274b0ee41f553a38ab618541da87e69a77002439a4477809234ec23b80fea743025c71d539f87324c0a9ced1cb0cd1172e2e5864505f54e6e0ad8153148d1e863d087b6a73309048a6913d053e0a849b085df077e0ef41408047004d4e5e0b98e0a8e4f1e2c39353958d4216529c9c3b10fcd4e460d08ebea71f18743f3475780ea08020fcc75703f14e36121823f004d4e2e2fa8568a713156c30a87e6a70f10d433453858d4a0d5a9c1c793097a17248675365846e4d8e9b293631d2a098a9c0c6d50faa1f6c86790970b960c0a3e2c3770f8a20629bfc0350062201a9bec15302b629129bdc01f004605822a7c3a50a9d437630090dc8ecf1a943b34fbd9dea3df40b98e249ed33c0c718817f1f893cae7de8f6903463caa9bcc5fb0fcd4dde0c5818d1f894dd67488f35034e3f8a9b9c29305593f0611d829906620c3a1eec3dd07ca17b2715cf851f8205b47155371810a02a29b7c5d10bbe0f9a899c01f2265225e02b87bf08191e3e44b878f0306061c6e94efd9dfa3e140b98e2aa6db01241bd8026a6d7037c9845369a1aa09fa9b3c09101060faa9b2c267259e09fa9b1c267259e48128b6d16d0bd6132a9b0c667060a13329afc29f267a45324e8c61506ee1f148a349c7938e27448a652498afa49240f34ce9905a451a639cc7326b633a29aec3b30b9e1f9c84b87d7105d4d6e04180aca6b31dac3c2535781da047a9aac6210c0618ac13193538b3a07549a753518b3a18c29a7c5f10ce615aa9a6c3bf004d4d2e21d83bd098d4d261dc9128882b106c20a53478c0608ec13153458be615640ec822d06421fec3af9090a687167c1395341846e180c2f653118c36144c05993110ded467621a919ca67f183c133533d803a00840b151098766135c884532d862a4cb2709c0970642384a556c41f155946de14a8317236d1e7e14a83150f3d4cee33b87950f2622ac3bd856b0d5e0aaa996c295045e0bec3c9877b0cee0764155931785ba0d12962c55b258945fe09c917e8b1b16d42c64bd98ab62f621b1c39106c5275e12389d6a53f174c94f47c58a121f1283ec4df20f923361d988cca1171b5484547a78a224c5a33fc67f0f4d426e288909a8233019408c51e381da478a35dc69d0d7547e626d91f8a1571a1c85551078a16441a441c5d311054c3e14b879ea5d304c49965187808a461a04ec0cd0139162e111858aa4fb0ef498744538c0649f21ecc12f07b108461088452a483134c92052e7865a0d228e6c4fd23994ae611392e887bf0eac1ef428b844e0a2a928c22924a14ace1d392b8a477088c973420b841648ea942c5d325094a762e9929c887f0e8421f48198c2a20626a0c5fd1a81492e061924a841f1a5410751e98a2647a2872c68721c9204634a8810a2271b5488949cb8666272a8d8c08125651d6610f87588d131a248d853398c161bc21abc39d06ad09be2ea826e9d2b072c74a53238736383a6c4c0351b11472e14e9322892314248e5448d8a0e12ea029c48d00a61242233c0df015d0d9e343857a83bb0e4c2b380a9014e0f0c124836708ce0772974c3a725d14cde01e812d0e2d077610885670392077299ac67b0aed4cce121827d1a854cc606d90d4a65f04e438b532d854e041a995cc2d0df230aa3b9c5d10bc2098a3a7c1bf051e1dcc3a753298122023c2f653278d0e077a966c0df259902860508026a64b1be44fb53238536009a990c02503d1464630085eca30f04f48c8447d852e0b6c8c382fa86c711f41b151ab8db646aa8ead14b0526475298fc6510cb21b1298ec39d06fd0a1e1438bf10a12304a143c50f0a0a2fe213fc2870bc209fa98dc4cb099a10d428f53198166395a98bd3172135428614c832b21414c5e3a4883921794c1698283e6a62b0c745055311a62206b2989c0d921a94c463a38836a61f007c011843b02c21332986c0b31d5d4c2e06e93098106029a983ce3d031a3c32982c60f014e0fa20e7c127039d)))) (q (q (q (ReplayFast.packedGroup 6 0x175c78984cd098e4d6c27586f7285a367c30c809705c2378a2ddd30f212e20e43c98db127a21be434982971aba0b642dd930f045e1a4c21794370ebe0be493e82e327a21be40eb84c70bbe1ddc69d82eb05d2251c4a58aad0c5d35769879097107208bc349842f286e1d7c17c927d05c64f4437c81d705ba1ddc27586f7068e184487c4777885e1a2c26383bf1a762f044a3894b2122472c9da42e3a7a21be40eb8693052e0b8c4fa82df0ce21ddc93d89c30c06357420c90cf22e620244ee527b8df24f4417187770d264c3c84b883912913576301932b129207546ae4777a7a21be417189f50ce20b7c0eb8693052e49ec21781f9286e20c43bb909305564c3c0ea89c30deb180c99542e383ae1be49e8869328620b7c171867127761bd486753bba39220240ab93ef15d5433e3c990971072433c5f746f58ce20b7c9e88693052e1b5498787930ef636c415682d90202043c84b88390dea170c37b84eb28850b8e171927ba7a21be434982971217106430091731ada07dca10814f09d649ea171c69303ae1be49e894310ce20b7c14b842f12160b8ca1b860326561ddc9dd5437a10642dc8e4870d029e171c26484eb0ded242e34986f927a250c433882df052e4c3c37a8793212e1dec6d88839055a0b6437b8101021e13aca21890aa8630a5ca18532b900e1dcc99553d183ae42729c2c23704c54cae1319243256d075e37e81d687af08dc8ba41d79f961be40eb8bfd06261be47e581d707ae0cdc551930f212e20e43ca822f0d261b5430c943b0dee4cac27581f717aa32042ac855b188244fc62341d783ae0f5a99dd09710721e5c3ec84270a061bdc2e284bea5573e4c3588f8283af1be47e58693052e075c9558313261e0cdca1e89c2a5571be484b883912921e5c3ec86d50b86251427586f70b8a1864a108bf702ae12ec26c8bc121371064a114bef953650ec54a4949946250ec5224945893210b43458551089a11240e0810902361204355c4830d4a4c8a2e1d09710721e4c37c8c510b861bdc337894483af1be47e583130d260a5c0eb930f06260cdc171d42f1385075e84b88390f2636c437c8fcb06261a4c14b833703f250bc0eb866f0d560b6417184eb0dee25163098619286d075e84b88390f2636c437c8fcb0d260a5c0eb82d905c616ee27585150dee186417042e3821e10bc26382e30932120424193850a990b8e7e58d3b05c304545f741d79f961be484b883903f20b7417182e10d621abc0eb41f9a3d228c20ebd09710721e5c3a387930f8236c43ca88ab1f961a4c14b92ab09d6145437b85bb0c36184c30c8c05129225145f7913f02a6045484d9115180211840db856b03ae15a41c381f8a5570be493e842f0d1607dc26484c70122175c2ef85e325561264226810902c14aae11787950ec610bc36c868b1f960c4c3548d3b128e252c5e091cb212219a4317862b03aa1a9c16585ab02162ab269dd097107247a21ebc6f91f960c4c34983d7052e293c9e88bfc87af1be47e583130d260a5c99d92ab288e20cc418877b1b62424c8e4870d045608d4119823128920b7c33882ad05b20b5c1eb802b01ce00f40f8944b02ae10a469d81cea89745d45755449964a055c4fa5447a5561be47e583130d264d7416f8671219e1e4ca22d37d2391433e30182970daa1dec6d882ad05b20b5c1558101021e07c40ea85c3288613ac37b8611288a50822e1cc510dee170c30c90cf17ee109c5f75443885a126424084830c961a94991844ea6bb2c7ca1d8b24a557180c37c8fcb06261a4c17c842f24fa4d748e4870d029e08ac2e085c704624b2c2668d6d09d6177c1df86f7256e18ac41a84210a8a345c2ce88ab015209940ea92b3089219ac34392ab0ad60a0c57c535d8c061be47e583130d260a5c3c990970ef636c441c935d05be19c415582d703aa07c4a2184eb0a2a1bdca198611288b08dc8b9828304ca10649675443885e180c0fb92cb098e02442f585df04ca50d695b842101514d76a1889f4a6773f2ca1a46f58df2184c30c8b1f180a4cec89f8c00897b13640ab83b30dea190c25e46f582ae08bc36a83b30bf64d7437a84baa88317fc888533b83b217d499d543f8bfe0feaa1ed1c9261e055c54d543b8c32141c37b54398c32143437b5437980244fc602543585f20cfaa19c90b28421bdaa18d3d1163d50be9e88a94a85b4f445e054218c365082a15d425069950a611b8282a84f175c2ef862a8327064c3cb45978d4a188c2cb542580da01ac17b54238c0245ca1bcc6a506f211faa10c61915c14dfe11b937f0c0618848b983fb04c624fc1138aaca83f1064318541d8c3e16629f7c2970c42507454d8603046e099c5fb924523d20a0c41981f127dd50763cf9097283720e4a0cd1e917ed505e8b3859886b3156c1ac82728b2b16a4352861f06f21652a0ac4190aa5504e5398317138550463528482a81f02cc2898eb2a3ff02cc8ff521f85be487aa06c2310e11502e0ab9112a81342dc40453838c3e1a942d18594a5130a5c369815b27b64e0c944540781ee048aa02c6030c55500e13392b70c560eac93a47098e120beaa00d1d70e131c24374513f8c3e44fa9ffc98f0df2262a400c55910014ff63bd82aaa7eb0904310893f0c02442c88d93f4a7f705240e253f981663a929fbc03700620fb29fac6db221619948b453f38636) (ReplayFast.packedGroup 6 0x129433e8b4323aa2e5c28a842f171a2e1c2248b2506ba20d445586330b3a16bc85d8ba8a3ab1a64275815509b62e1c1da91fd28751cde3458fcb17662ed437c8bb1094a0bb4364931f0b3a16bc5a18ba90ce617c45c3844923d20d7439b51c987564b622aacbb51f962ecc48789110df22ec42528554a32b1364466c5fb012e23322bbc6870aed45a637e8bb0811f023c1424167885a059a89ac77d080d437e090811b0d460fba86ec5ff219f19e437550ab828635e2848c2a122993ce679c9308846b07dc2ae823508ca4392697cd2f04e541f600d8f3980d60432324c6d3090e109c3244de3a3c20c8c0ec93fd104935761ae810108a134ee28090e89987039c9504c738db645a2628c17f26ed3066122935e98031b6486e48218032208208cc05d023108d6855868704692fbe19b93de964b1a5ca1c4b1b8dae480a54ac5f524292a4633a91d4943717d490a81d919851fd6300862a8fdf1fd47f18ee9031a38323d3c29727e21e6a3c3c34d0c5e0ba43d3459784621e1a0fdc1fb0b2d1a260dc815309fa444c86590c48d0b1a143f746058c0a4eaa304c33703cb1a240f286090ee6201c11e92cd256d15e62d185788e7f054c3bb873f20f925260358422928b1674a1f490b9f9e066c757470f8e1e09e23cdc297199d1dbe11c81fe8ebf0d4c1b74329a12644ec19447078c060fea2e1c61919010a263b782888b771b642af862321bd12f62fb85f114350abe3458449089a0dac1574429889a1144251836e8653484c25f42e38bee4e4a170c35d0ad908d68ca81f684671b5430d82310fcd07e60fc8191031238120fccfd1030a38ea0f0d43b0a0e44d20ebc2cf227e4342052c2290c6100269e886f90dfa075c349829700124ffc4c48a4f046630ac0ab81f90c0208d49f991c90606444c551831704562bcc595826704c645cc34581e103c6028c05283e1082e453c22882af821601da11ad097107250ec5fe42338dfa4f4437c8009149e075c34986a9052e07e43008d6d03ee053c27582330dee20c484993f323920c0c8898aa3062e08ac57993b11656098c8b983fb0abe15740f184170b7108ce30c8bfc83f3075c37e93d100121be452781f927e62a8c0a98603052e0c0c889822b26c62bca0fcc6fd27a21be40048bfd212e20e43ca86fd27a21be40048a4f03ae1a4c14b861928723064119815303f108ce5ea860326564d940ea87931b621e5441688ab15e61d649f48c470ece44fc2ce8103188107e65ea8a4f15460c6c9bc809718e500269e886f905c607e400484190c0245cc4ee82310c361be49e88a450d260a5c36a8949146220d44198831076a20b46d893e914b6187c6a092b714aa270c2ac85f5210d002637c93d105c607e45228a210766075c3498949146220d441988310a0e1dec89d90930ebe270c301932b03aa4df400441038cde17cc2b54009a7a20b8c37c89c303f22914436887105c2075c14b8303222612fc11a823313ba18e421584290e0e00249bf879b0e6a0494194810305be0aba0fcc2e327a21be40fc8831212612f420c86011ada45cc0a7911313b912f634993d10df20b8c0eb81f91062424c4198db1106a28c430c842f05c21aa414b8a210ebe270c25e85bb0a2a133451e814f0b851d7e30c93790ab2156c52a913f14b50b8e17182e1062e0c6c9e886f903ae1a4c354875f083218048b99421121620c48498945256e18c42ef861f0ee64ae41f349459536502c533490ba6ba1bdc275894518a11d7e17182e1062e0c6c9e886f903ae1a4c14b875f121620d4418913b1522180c9958a9502ae0c0c88985cd0a1612fc25d8425084e136458d8bc715b21a2c24c937f1533042c2264a9583aa180c45586d517ee2c945e7861903ca0ec461785590cde17cc2b587e70b3a08c41fd8aea95232a5454d8a91076a141c0ab919a92170a5ca0c81570606171c28586f68f4f0bac556475f85c60b8418b831b27a21be40eb86930f2a425c455883926ba2fbc301932b03aa0794a0d943b1782300433785f30ad616742cf862b0c3e3012171d3d10df21a4c14b82e30772467420c86011ada0f9c8b9814f06ba0db4a198835106222ac84983032226170457c86310cde3ce2171c42f05c20c6c9e886f903ae1a4c354829705c620cc4188db1212612f428a875f0c0616ec266814f060608ac133925903860d223afc297152a2a6430c81530b871e9c08a81b305b20b741a344bd85f249f421786d92596131c0a785d70bd6177c2f183bf0b76444ca09889b113a299c3458945239645cc1fd86691a2e1a9c2c7828285c71b6417184eb0a2a1bdca1986130c32301454a855f0b764d02171c42f098e16eca098a95128a50e454c42e1a7a21be40eb869305c20b8c5228a310c32441a171c42f03f220c484991c9261e053c4e18d6d0b761332170c4bd083218048b986f927a20b84a22909710720b8c34982970daa170ca1086f709d6251225ec1d70df24f44170944505c61a4c14b86f90daa1e5c84b85c30fb220e424c842d0d16251422684eb02161bdca16861928422fdc9bf84bd17dd0b869e886f90d260a5c48593d10df2075c349829705c21d7c41890930eef054c8e4475f885e1b64a1785bb1e26131c27586f72866184c30c93410abe30122ddc6030bd6177c1df943504cd0b8621793d10df2075c349829704924c3c84b88390b76)) (q (ReplayFast.packedGroup 6 0x1a2c36c85e3077e4e722dfc6950ded0cd634e87a682bb057462585ff066912ee28484ba88df08c413a8c8b21090cd60ae90b1189505769c38c4d02ba1f6423783348b7b190c31b863d0c8a16f217fc23105fd15d62af855d0b7110ee41383db91562a520aec7971052028c5d185c5087630a41ed8c3f0aea312c2fd8aa117de2ca414a83190cea05742e085be82bb1e5c0518ba302ba0c022fdc797087630a41ed8c3f0aea312c0518ba3149a0c742fc822f0f2e20a426d81570dd218ec180457581462e8c34290c116520c4c19d8295149a2a840ab91a887b717143f583db189617ec9b28aa087b717142ba85d707f616748b985eb087630a441487eb0be219cc9a781d50e362a849aa826506260f6c92086e88e3715d41d780a3174612343b88bfa8bf750fc342859d152a2ca22ddc4d70dd115d621d8c290b8a188441480a317462fec1da8771091a2a8458d8c4b149a17c433984db242512362ac86d5045e4f6221dc5c50c421fac4c389850db216ec550848d17a618041dc917307f6105c20e859d0aea30fc54a8b290d0a312c339938b06ba10ec98492a48aeb2fec3b88837227e3114626869526bd12365fd877101462e8c2dd8aa1045e1b542fd83b10aea1c6c61f855b09191dc630c8c4c8b77171431092b70e0e0eac11b860310521dc49d885bb0aba16e4113822304ca4914141477197a649d413390ad066e312c59486f11499171662680a317462bc45b38797052e4ddc5509113029e1e6c18988370c361a6437b84eb249230a42e28603086a1dc2924c0a317462d9c3cb815d2225305e07081c48ee3133c2f585df0772500a2e2cc17164a2fea2bac5590be60ec438d446f81462e8c0aec1571499028e0ae857523ba1714594815d0aea0c345788b67188a07d4237820701462a843b8900e938f08a417b4821844e07a22e2c5c5187e05742ba846f01462a84185913d0cb60a642f09263165207647f98771864229322e2c15d0aea0c340518987130a0c2c14c846f061644f4329865b054217642f082472492166c1a980268aeb05740518aa106260cbc1958a4d18962ca433a85c5104a1dec2ba8241229a0a443108285050246c49328771227e30fc0ec8f791c2a05cc15847718aea05746268241229a0a445b385c5104a36c434c8621050207c416b82dd069609148df82028aeb171440f90830aea31322e2c32b16520cbc6258a4d02ba028c55086f123c22f4c26d8d6d185115d65b3815d15e2186c4c389850d321bdc27589c7185250ec5fd4245853e09148a6415d96ce29340ae832f2672497c99f8b67149a028c550898717a64d6c04b8e2f06422ca48ec857515e23114103882082bb312c0ae8bd309c61dc20aeca4d01462a846258327189a05744c293f515e22fec87f93f882bb171461483b901462a844c2898702ba057c89683070c023004639861f17f62bc44868c44a67f2d9c6268c171b3e14448a5c1150a3e3d52894cde51e862df61278f3a8b8b1714626482183ea38822e2c5c50a0e2fea3b8ca4d01462a845e9935b274117162e28a4c8c6b076469645c5829e17148938c4a8b8b028c55085f9064e136c2e2881f0dd2478431c8635165212e48ec87d9279e2bc22e2c7d1210612ec25c85c50c7e1bda1ddc615077516fe9c386e8891b44fc622433597f60ed424640a3814630fc2df8c4b066a43022dfca4d0ee230a40aa84db16ce028c61f91a51652313434c850b227e311430986f7106244ec8b584bb0b7e452a3b8cc4d014630fc2ae8bfb149a2d9c8d28b2923d220d4418882d22d61bc45e993492762187c5788c450ee209ca378c4e30bee452a051c32d0146312c30686f081472d9c62680a317a617cc8d28b29149a138c9d5914a814708ec1848c4d149a4694594933918960c942f886770476261c4c286650cce0a7c88d82a1267e44a40518611004e20841b48c2906b6136c1b886e9104e22ac3be8bfb076a141c5be8400a757207c8419393a3d22fea9c7c083004d4e1e26d8a4ca7031b649c35377845e1e7c17d8b2906260c7434586ef18954d9619d909ca6c7191c31f87991e094d7e28986f6a6bb1a2c01a8033059515d63458299059a15d227acd4b09e92e8636a8ba096fb10245be532b863e138438452d9884e056c25f4ba18a12056c1da8ba10f2a1f5c90a527b82b60ed486287412276424c90ac4bf0c8e3c12909c31f0dd1484618e89c4a417187c2cd520787420dfa83bc55920ed106e1dc91fd07da106c98452038c0210648fec3b907cd4756195830ea32f17ac1f3516989fa2fe2864c4f71721422e5cd800916c1421e12b80cd04a941de2fa8ef0976b08c45a14bb38c1e0f9a5d8c5a90c612ea6116908696fb482c5be4ba184624e3a3c3c603066e1e1a5cbd381097d2e3626d831f21912e1e2dc863096fb180c3b9862e96871b4430c83b10fce1e5441a921105f51f0e3e184628f8b1a6c3e24b0f8a0a41da543d09322d6481c17f4a0d8fa242dc84549118c423002487c32b06151cde3008c728c67129433e86c487030e7c1c045558aaa2e8439b86328e7b1a8c36347378e6e51045cb47378aaa2e845da9169176a1cdc5be83b30aaa2e8426884f30cfa1bec5d992190dde2834543831302aa465c39e84ba8e6f15545d090790c672ecc37d8bb48aab15547e58bb3121e24445068737161e19d45da86f91762) (ReplayFast.packedGroup 6 0x2af456889df12722bd48db909710561bc48bd8ada92730ab404082e1066e2af44ef832d15a20b24580855d15f617c4339831309c21ba440f90b7236d0b8615682c91602157457d85f10ce602041898a6905c22bd44ef84e112722af4195940115a12b9e117870892730ab453482c91602157457d867313be0b8457a84e10fd6209c45585db0ba634a454a441ba16e24e2170c2e1055a15744ef841b157a2f74696441b85c20ab453482c91602157457d85f10ce6020418987fd0bc61994327832b05962b4414b822f0e12136c5768f1323c62b9c08a8cca85c30ab453482c91602157457d85f10ce6020418985d30ac607540f6832b15a2277c14b822f0e120bec99584db09c61e5457a8aed15b622ac6b482e10835322e614919a8593020419c82c897bb2bec0ec8a6885931ff46b882ad05922af43fe86570bb617946458bdd2021322e2ed85e50aba157c6458c599b262f7659c82808593158c90b855d03da1ff42af9249252a332c1698d49040e0b2459cc55f0ac62a2e11182028593174c1fd40819afa02041568665215a0b2488586358c6a2cfc58a831f13ed18d631a8325062e2eea31aca630632284a164cb01157a0c944ef4081855a1ff4332864f058e18d432785d301020b24545831f06361bb455a4a8b951629a4193868516012a2e32786650ba6442c54586ed27250b2633282c91426442c4ef42c98102484432785d30dda298a040c55f0c9e1ff433282c721a20b249ae85db0bca174c2b18561242e078c133929f061e2ce414180810212009a59ccb0115a20c7c4ef46358abe43442ed85e500860a0c46442ad855a09b459c81f50c692ce62af85631aa50ab6156855f0ac609b41038d451a912abe935805b261118d62af855d18a6179433285632332483459c8aaf03da18d2156d1a9052e157c2b1826d040e0ab462c8313199e1e54416827317ba316c6ae8d4897bb174c90b920917b935762af855d18a61ff432b864f0d8a08c414b85e30cc619cc2f887091aba131c6b492bb19960b4c6b84d5d8ffa195c2af863320dd31663fe834497bb15742af8c53155e4d6459c42ad8ffa0d142af8d7f04da31642ae81f518a619bc8d48231052e176c2e98313199e1e543c9909711561dec41582ad155e4d642fa8b392412316c52e87eb2656138c624917b17b90ab6189855f0aba314c33786630c9e485c19b8c5b167217c416f82ad1aba15a26bfc55f0ac609b46a9c2071a9135162aa81f515a134d69c989c498b331645bb81f515fd1ff63fe919a9a470e341c58db29a03157c2b192669933116c98147fda70e16d435f855f0ac608a41018fbb19321ff42af8045120a269c464928b03ea259c6a98cc108b635323fed3870aba15842da87fd0bb645ec1b785d30c5e1084114866321ee1b2a3fec7fd1933157c2b182290406176c2f282808ffb4e1c35f855f0ac608a410185d30c9e0bb417a92871afe34d41d587fd1a46362c6af854104e234346808c989a47157457d88c711924a1403b80e1273934061a080e100861bb42c647fd8aba157c9c382ed250e1afc2b182290406179433285d30c9e340469183410dda0c2413187fd1a8935fe2af8c4915ea2dac0fa8d489a03354c2a08d009a6b4e1c17692870d7e1794332855d0ba6193c94183410dda0c241318d7f0ffa34cc29e8d349aff360429e8d7ea73b34d42a08cfca50b2af446481d9136a4a14534538784524e1a9cad393156a271418f8a8aa7274e4c5dd832714254e4e18e831b14c54e1e7079206a6ef1d9412b5359952a4f2c3cf52c7a58e029a9aac2291c1d31562e985db0c511ff63fe8c55167d1ff63fe8323063a2c5299fc55d0abe08a41d385b8a677229462753399946227a94ccc671a06093c67e527584460802931cce119ca093c6324d279ab6349c1278c709a4b085410c8d24a48f491c22852499a5a35c41538cb4a40f176c2e9862e89770ed425d51db8cae193c36251af87c20dba8d4c59d2337176c2e9862a98d30c8c63450c189a230ea856c5d3275d315662a81d915694216016821505a1229684284d31149421661684dd17a141be62484d318690aae14a83190555358e1118d629f77157c2b092069f67198c32783d9874a1132000c00107b1356694c8d5896cf18845b34e59935a26c437f898c9c1f0eac2ba43ed9ada0ee430083e707da10749844c8b967a2ccc2cf8b38989b298452b859f14b91c0e2ec85e10c550b3634582cd0e05312e3109122988b3ecc7dd824f1c1521161918327108930fe40a87f3103130a62da85b700ed2fee0b28161085e00749a64befa0e63afc1fa906e97a704547a04ba98b4e4e525d1c5f917512d9e3018eeb0c5e02c49e24b299cb6383c72c4b1b84e615522f5c5eb0bb24fda487c299121d2a8629e905a83270c6c04b819315412bc688a935904f12a8618d91ae8e1b04fc910456d9062424c419877b106a1d8c45585f5045e0a5418a867703b22a5438682550556421c158856d0726086c3b64a4d81f6058a4c2c3b323351fae2fc83270dd11dc605b913923b5171e0cb8eb2865348d41a543038df6028a0aec503084e4cec19483031062171c37b40a38146312c2ff815d222230a231dc2950cea1c22051cb67189a29340518ba3063e18ec3bb471b8d2e144437b463ba12e20e49c945fb8b3a20622e2c11508f90eee34d83ba8b83))) (q (q (ReplayFast.packedGroup 6 0xb86331855d0ac2193c1ec836e8417178c2ed84091b0e15742e98561041609361f5836f074e18a2105cd870bc610241c480c90076198c06e8531099a289c126820b09a60b82105c2af10aa0dac19e82090786214c2af8a2d0aba28ac331864f145210343dc8717041632b42268131094a339c517933f0b3e33ea105c445041633ca126ca15015e135c90b8a308417037401b83c306d6103419e87b904121d4438b9337027232ec6739295057e439c15282bd19c233946718ceb049a082a298c0dd19964962207c0c90aba158466e8531107632f442a926b195e2efc1d2836f0786073c20787348a63032420485e30aba174c2b083eb18ce0dbc03d83d101360e943948d150f7e14c420644e58a6e13923dbc2230505139627286630bc6053c26682e109ae289a272c389019210343db87dd029e13940ad85e50cca453450442e18ba6193c3758a30822f02c46c385e30cc6045c4778cdd120e04ec6898d19099a05f40bb8d09195e333468883f502a605541708b8306564a52666c55f2645241e66e8c6702f63462477c117181a361c47783a707463152477c2af0bc615742e9856106de0fac07087e90ba6178c2ae856106de0fac07082af0abe4c8c331803b016200dc327844d11de017c104809301da241c6798c6519de32ec1c58029018604b422d87190a460712483c90702f625460d08c62920f068466a48ef8cc6193c22685d30bc615742b0836f07d60384157855f2646133401b91871a5a01dc9458d4511de36646d58cd508b633344a88157120d23be023817d02f631d46318c7918fa31b415e845b18e20b4c4774d458cc6178c266803b19e631946778cf519760e2c01480c3032204b422d8ceb12a20af416084d519ce338410a8718855f00dc331855d0ac201cc038805d00d6052c157836e8233052c08c42af855e34b269dc0dd0bb6174c5df814321f20712696c6630c9e0dac226814325920432666c5e50cca47525decccd1782136c5de4ccd89b2138c5fb4c0d9b0e481c09dc55d0ac20e8c8d741178276045c6068d8701064b3406e80a91997176c8bc4c0d9b0e178c331855d0ba615843278fb306de11341f589938a962faa2a7c993181912266d383f51b391176937845d08ae1164666445d9b2e117466943d5827a488208bc3d50276361c68e8caf0e76344c06483f70abe4c8c6888caf0e76344c68e85e30cc6131c68c818d0a4e319c244883b197a11742a7855f264643ac65786630c9e113424c84a5022d20ee022883a8913195c3318ccb127a122441dc0f510751cee2ae856107460dbc68c83e11a590f5609d8d870cc615742b0864f0e760e8c1b7844d07c231a41ea4d2d831a319a634c54517d703843d1c14b03891cee09d8d870f461cea5f4c13d1fcd1e8e331855d0ac2193c7d9836f089a178c2e98547029630fc1f5473b827600ec6c3855d0ac232bc68980c918d20e9494092bb06de34648758d11197a0f0c1fa812701ce340c39d87b90a6e103239dc02b0aba158c3998717020a082410982a503d633f208bc55f17d615745f480e7024e15841b783c317da1e8c2cf87350e7634840828117267e0b7c68347a39a26103e3d1840e98d304ec5dfc6630c9e11321eaccaf18ce063468c413b9b0e00dc32b855d0ba61584327844501de04ec6968d151a32344c1ea912d24d64d9c633836f03220f441d3839b1a12348468892bd07ea341c36386b3177d0f566898d15008a01246348cbd07aa3442696c0ef0bc615742e98561028635e4694836f07d64d9c55791a502c134a61d38c54827711142ae855f0ac20e8c1b783e126460f0c20c803b0aba158c5b98d1518ce3464688807b018606441c58d09257a341c09c8d2900e204ec08581eb197a33f48ed845b000e15d43e592f51a4134a65b992bd1a0e04e41c580291af20b0467e82150e2e1c8c04e8d02999730340404c9787ee0ff46ca4c698cae198c62cc0450092121261fc0dd03892d7637e86f9149d2d569208b5d16a92f762ae855f253514e629c818714312dce0a18c1696bb135426c8bd496ab490452784d114412b6e0a181c4942f291426e8a16957b137c2708bce94ff198c3278448855b010c156493981ba4fea41dc5630ac200c49c747fd8aba158c4108337250d02ae10d80aa8ddb08a435f8e0e8b1b03140688c9684c7176c2e9826285c30b840ca81971911098e59c862a810315740408b710ffa195c32782630d861674376858d242e0ce41978a7f16124d645a3458d8102098c3fe86570c9e1b0c48285db0ba618bc41d8b51083a1b342c6483b8cae193c3fe86c30b6e1b1448189050bb6174c317883b16d616742af8b73116e2d7461f8b548ddb195c32787fd0d861b1448285d30dda0d340a585db0ba618bc070858c84c715740408b710ffa176c2f286650ba6193c49c86ed16f218ac3178e0f044e098c1638a7f18d22c2249cc55d01022ddc2ed86630ba61584327919b0c5e0eac55e893916f21bfc5b5841922a92af62ed85d30c5e0c4c2ae808116e219bc2f1866312722de437f8b6b083215145a88b55098e2d8c69d849916b924e62ae808116e2485c19c832f14fe2c249e68b4685c332f40d08c8e855b00cc2b18561011203bc013408181020ab42ed85e518b10ab615680808593056c27984d3238d0ab62e993ec81030b2404082ad0bb62c041708337065a) (ReplayFast.packedGroup 6 0x25ba147cc6b057e31c2131c455051e211c2ae856304c600a404c82bf03d631c415286b322fd0a3e9ab928e84c704dc0698847230a1f2c97b40ed9b0e15742b085d30142178c1f5836f07360e9c1c282e100a2211c6d18c7b1b52365409b80290196010413180ed0e31098e10e82171aea0afc69940ed88aa116c9db8cd0814301446c3813b0142034c0688d6481af03b40b8816f1b09028605080d71b0d03b667a818919d5035e09d8c548143361c32b83a7177e028403881450d9a15d2050cd870abe4c8c02880d7026e15742b08d87074e0dbc1e18bbf0276211c0508d951b320e54076805f0412088c113926b1a9a34c4677803f005a05c416840a181ae15742b08d87074e0dbc1e18bbf00a204ec42381b30cae198c050826301da33c441d926b090a334422d855712a9098e1c58041026e017c104822724d63384016871908aa116c9db8cba8143035c1c5804100a204dc2ae85611b0e0e9c1b783c3177e04ec42380a102e205bc6d28d85016a34e401680ed04121c6422a93b7081903b62ba86a90a7d02860a7838b0082014409b855d0ac2361c1d3836f078604ec01b8563055e0a3c2ba86a904c6011407680a123190a3e1048227051e34ca157c38b0082014409b855d0ac2361c1d3836f0786157c209853f0f721aa46a385b92572123c104845508b61c5c9db802d197d035e14680d71b2d0a3e01682d0851b33346c340d79b0e2efc02881b30276211c1d3855d0ac20dbc146926b19e6368c1e1838908261ef43ba81971942035c8d8918d049208241478d66851b368c02180491942365c1fa85571279098e29f8cf1032a3342126c099190e31f463f8c6b026e14d410b87188403317c63182ad0401087e06880cb18dd084663e853518fd082e6918d9707323682100c19518c9072604c928f195232846528c9318be322464e8399026e14d410b80cb08b61c62072c041007e353204fc40d1b310266016802918d5024e6d992a31b4101460288d8701ca323c903919b0276319c014855d0ac20e8c1b783c31a32036c02186630abe193c68180cd0126027c68a844d0a660ab466e817b01321c8c394879d09d234249918d11008202d467e8213049a341c08bc22921ed02d61609286813f04ec1d1809318ce340c066855d0ac20dbc1e184450dda32bc683873b0262027c3918733020e0a949439270812715742b1824910424a6203fc419014501466c3811700fe08046c380511a52024c222855f2646325c24485d30bc615742b0836f1a760faa049c6630c9e11342ae8561074a332c1b740519b0e0144331864f089a038415740519b0e04ec2af9323016200dc0a18051008a03b405a809280a3361c2ae856107460dbc1e1813b0abe4c8c0288723260231e41fe81c9190501466c384450abe4c8c2ae856107460dbc09d80370392106422e85e30cc6131c32b8485146a28dc2778d9d190601446d741c98a922dca028c0c30052351c0a180e1007602c42ed85e50ba60e2c0289337049a332415f90e7197e33040e4820b04520a0c662826500ee093c138887c841733043ad8cdb081e0842028c14301c2082403b80471a7e0144104838b0aba157c2dc86a90926125c299840c8403157c99186570cc615742b08d1107ea0ff46898d1d074604ec1b78c67078600a406193010e461ccc6a38201088a34541c591e3197a121422d9337025a28e410484930b421aa42ba8d208403178c331864f195e11340e78545197a11b495d84cd0a2d01fe6c3807f01ca333468840e59b0e15742b0920707460384146836e80ff045c6c385db0ba6082c68682630c52357c03f855d0ac20e8c1b783c326021c7c395924b04da1c8c39989ef018600a401d80b10abe158c13880e51ab20804110821f041235ec69e824d25d236cc2228cb881cb03841b886630c9e0e3410d871301ca040422682af8a961eda072c13b006e03941578045012603b465a42af855e11141d1928b01c21edc2a484e481cb049407080e5055e11143db85490a610abe2af8563196232ac1008221025632ca072ccb5016b0f5407086570cc60aba03fc13b01c20dc401d86570cc6321c1c68c6f018e086c03f80b5027a0f540728c61055f111423f85490389039609e80e10cc6193c08087e9089902d609d8c63016a31840938cc2816b04ec63183a3088a31f4945845b144901fe1d1813b006e31944a88c6500fe086c063838d01c200ec0588045230e04f404980e501da3184950813118e2439c1128c6d18d609c40e480b504221d74397426384c6030c06382af027631ba157c3a7016231ec1578855067a088c39a875084c715842ae83a706de02c422b826300f61d44070828d88321eda131c0b108ae15742b083a706de0f0c05a872f0e5a1dd44f7809b0ea204ec637828d04c6083463647b7855e07123a8c3a70bb6179463d8855055e273c3db833c8e6b35441388d6488af103c1368d631a91103e1388d5e849b0e2c997420b8416346410581171b0e093420782af01ba07142a38d3a881f178c33184c71b6a289c22b840f144a126451484f10101103e2f18663098e289c2078db488af36d41b886570cc636ac23f8457144909366c38409049914c632b866308fe0f54272c45d144909362ae85db0bc6174c2b0824c881f140c040440d9b56116c66a43d9863a1ba2105c389022e361c272820b081d)) (q (ReplayFast.packedGroup 6 0x239c33384fa855b0a4c37889b1037a266c2ac9140851f17dc884428d834a068479b42899d26068c733427b8cce1142134c033006e098e325865908a1087e7b792291e61087693484b884233b9c9cb8f74841723fc47182df135108062fc8ae683f700c401a81bd133621d40ec81f3812e38420e4c7a522e506fe01980370932112a0dec6810c0906ee19d82370c1a09a209dc047008609fa076c50b0a2624ea01fc0ed0c0203b41af85fd027606fc7b1803f1e8206f407685fd1b123cf40dd8def079e221c1278f44837f00fc7a081bd01da17f46c48f3d037637bc1af839d0c4e1d7c7a28f671eba093c2b38892837b180c07641bb807639cc967860101d904ee7ae810787361d7a076c03b1ce600fc7a0835f19b2335c07680db020e09ec13e85ed255a18b2083c03b1ce603b406d806d007e3d041af82050b26164431640ed807e3d041af8cd9007639cc07680b7003e0074045808d21ea1d5c1bf40ed807639cc01f8f4106be336466b827b04fa17b4956862a81d34c8c0fd916681cb0e5c87740d380da01c494680a68197387c90281fe818b11042238668816b002450140ab8d3a0d6204fc54b240d0146000835d0cc6193c0289207013e014406087a30125028619b810c813f152c224409b8612059203ec07d00010146028809b1a06031c9228c8e80fb0d74327807c813731dc04d809f019a014468180c115b62efa04fc09b01821e8c63b80cd00a2340a04dcc77019a0144049809b0a96340a04dc0cd019e3592049c00106ba29fa03fc45b06c501f6331845080af1a6414b815c80a3087c922858c800301fc6c3805700a2111417083c30126303463f807d19ea174c2f183eb000214bc6da9331257632940cd8cd480ff01fc000c051012604bc0158d8700ae111417083c3240e04ec10f8cb701360a3404f874b0e9a000463780ab18f1027e0288d8700ae1114903813b196e087c049812f037d026e0288d8700ae1114903813b196e087c049812f013e026c96980511b0e015c2228cb7043e024c09782e107861c84000810718e20a94153928718d5026e0288d8700ae1114903813b196e087c049812f05c20f0c04d409f80a2361c02b8445240e04ec65b821f012604bc17083c30dda026e64392d3000327bc39080010135026606881be8127361c02b8445196901fe29d805080fb032c1b2922702da4b6a03dc0e92541015e02886630c9e0284226807d00fe08440c3816d030a33d46c292bd00f601f4028807f037606f4331864f1b0e11342af8029030e05b46d58db71aee33d41cc86b3043a0ab4652803b00ae46143e7878909260b9c1529323252a027a03fc07d0cc6193c226805100fe00a4065818702da06146d58cf51b0a04dc15692bd194a35dc01d807b1b6e0e64359821d230501ee028807d030e198c3278d8701260e8c226816d19ea0ab4652807b030a361495e8d77019615742b0836f07862ce405a8d6b1aaa349469c8271049e0a2404e407f80fa198c3278d8701260e8c226855d0ac20dbc05080510abe31f463f813702e206246328c75055a4af462f8c710076031403f80b50132349406986a923060e2c9918c7881a7106435880a280ff31c463e86570c9e321c36386b300fd01f6331864f1b0e024c1d1844d0aba15841b780a100a2034c03e8b39083a039463f853501da07242ba90f723b507266c3805118fe14d4636803f18de083410f8137044e0264168838b199a31e2072c0510142024c03e821f1672034c014859d00a204dc6c383a30aba15841b785d30abe193c20c86eb264603942a089ff149228a45278a4b0d3a18542f886730ad21f943dd85851032160c0f9838b0e3101f62ae85611b0e024c1d1836f083a014406981370aba15846c3809307460dbc1e186630c9e113405086570abe158c10f807d0406340410486c7057e0abc0e4928b1a6e082c9478385055a0a3a0e4c64f00fa157c2b1820300e2198c89b844c80fb034c331864f1b0e024c1d1844d0aba15841b780a100a2195c03e8c6f04c60afc02180b10d8e080487b82ef252901f669f80510142087c06981370aba15846c3809307460dbc1e186630c9e113401b855f0ac600a48f1928b1a6e082c0728713095627bc124809b260201e403e81c9225a042407781ed24c507262ae856300be010c0f481c8855f35bc1578d6a870b00a42ae84ab0e2e092412787231b124b6c67042bf990e31fc157c53508324a4a147c0290aba1c5c25587230492093c9808d891925098e2f285db050631fc62f8c6d04e214d420c89d481db106443040d38cc6193c226805101da32840cd80d281db198c327844d00a20ab40768cf2849b08a48c640ed832a034e8f18cd28127028402881b30bc6174c1f580ed012636ac63e83d10aae14e2049c05101da034c6c3855d0ac2174c05085e307d60dbc1cd83a7070a01cc1708847026e024c24787cb1a8e1d34131828f055e061c0b8818918f2319463a80411af20b0412642af98fe3664014816d030a010467a8d85230a4af410e8d76851f034c0df426380a2034c6c3855d0ac2174c2f183eb06de0e9c030803724da06fa049c05101da361c2ae85610ba602842f183eb06de0e6c1d3838500ea01cc170845504c64edc04942638ba6178c1f586570c9e098c10e8217051e0abc3638d77030e0f445ee8a1e855f157c2b182bf0406) (q (ReplayFast.packedGroup 6 0xc401a850d071a226c403880506262ed448b438d9f9606f44a381fb12620afc00588c30c361b441168c81106a2c92177c3b1128d0b869f9886e857f15642ad8997041626820fdcfcb0c02016468582d0837b07ec15f835f0d161be436e858705a226540de839905c619cc1d2895b081a25c215fc6f903f6002c019803705c20d7c15f838d114221ec45f83230cfa4a9c17182ee857f1be42fb86dd0c06016446f82bf09c621a21c6c6f900ca018c019803700ce01a41c6887f11be19f495382e311a2211420688d2871b1bec37c838d11321da4446438d8c361be4368806500c600cc01b806700d208b41918359132a19f495382e312ae10344b64359864617dc2ac81d9071a42341cb91e1104e1d8c1ac87e6872f0f1c1e993770b9d0e3619185f70fca1fb43ef87fb0eca209412b83cb23c10d661e4825685c319cc33a82e085df22b420688b0858b187c5d441fb858a1b7437c81fb00b20bba162c2c50dba1be437d82ef00b213ec17686010cb618cc49142c5858a019c005800f03fe1b7401a803706b2327c2f380590c0222a44678927119624a21acc6f905df24b46858358858b1b7416286f9071a0b42170c35f11b10b1636e80590c0223aa15fc031006a201c40282650626244c115863a841717f410542af806600d4345832b2151082e01a80370af107ee3008603110906f6018803511320cdc40341bb82c24c6a0b4c68b05da1b0a005c037001607ec018803503760b84651816910161b7437d85f9064e11742f3805912fa18043398923012e138c374881f216e475c48491d9072e12220b4c2e1037600dc0058033254e07ec0de8169057e41e416282af119e082c46988d1084e465420482ee857f05a40de82e10376002c0fd86d108ba238c02c91d9081e180448b855912624fcc11787950b86251a0b4c037001600cc33e82bf037a0b8401b800b00664a9c0fd816908ba016434c82930c02115a0b4c1fb006e002c01992a705c2082c0dd8031006a41e40b485590cee076421288ed11d623cc47886971c261924197829511d1109601b800b006619f4243842508a1121e14981fb0d320b8401b800b00664a9c10581690cee1564368871d0fca251454a41bd85c2328c01b800b00664a9c0fd889b111a220444481bd20f20b14157869911222214445887f0ab219dc149864885c31da400541bb801606ec3b4885e837700dc0058033254e215c33e81fb0df613dc4379079058a05a437781bb05c2213c42d832f107e219424383b3109a184c3ec848c89131f24471445788ae24c222ec8ff0df623ca22bc961081e26244bb85590cee1922157c033006a0aba0b4c00b0ed20b1483c81bd006e00cc953806500c6019c0348957124e25b44be8169084e134431085ff10c618bc20488cc881f00dc2f3899682d3002c01b85e702d10d9635085a70d810bbe2ff917285c3169ca1f420b8416254c278894e841713dc281896882d3328c448400b85de002c22b81690d0e3f2c4cb81d90d160d94437809700ca00c401a806705ee082c708400b881e002c1cc82e305de3f2c0fd82e10da2115c4bb8961084e1174471867106be265c2ac8a950fca204c47f445d83f6476448b800911fd115e17086f903f5103e2ce800b07320b8c1778fcb05c20d940fd86f912ee258428184270c6210248ca886e873300cc01b842d0932113a177cfcb03f60b8465186f911350b8e0198037057d0b867e58365001607ec4d48ca306be22641d282e10732256a170c9950ce61b442068971085e250430c850d132a19cc2ac85f7078600cc0088035006e112c214868b11be076417082ef0dd23fb4413824b05c5103628190e8874b0c9c434439986ca0d7c4ca8ca31132002c0198031006a00dc2168499089e1a2c43488df012e0e5e0ec8e1486cb002c1b2838d9a1624b21b2c00b1a1607ec37c8fcb12610d8e01e865482d31a2c34188e280170d941b181fb05a21a0c162800b014624b44b888690be61bbc90c8313065e22644898097045e33fa005c1fb0062003400580350dfa248c4b4885f19461bbc342888d065e235404b890902d207640ab8df286cb07ec16881bd12fa1bf44ca436383f60d6683c82d185a21be437e898885a3028c37d89a8855b0194019803700d20d920fdc62106be266c0fd868b0d06239c4d88363055a24d416884d712f10ab604083591a1625e4269898c83f70ab40fd8935070b0194019803700d2112c2288d0b0ea50d96225875308a107ee99c82ad135a019403383651362240c34288e705ee0b7c0fd436586be266c168897909ae0d8c47393390bea0ab44d6866f23b2246c18e83d9045e207c3e890b7105e21d21b1c2ad135a0d7c4cd866f2672240c14982df1bc50d7e01a80370d0e17f42be43598bd63002168c2c5136210bc99c8033006e114434588e703b20b4443a42ef806a00dc1e983d1200215147ff42e1806200d401b8e1b1c2e38741e685451c310b46018803509c6025c70d42c5885e00cc01b868308a10ab601980370cfa0ab415fc42f08a10ab64bc8903055a24d401a90991336156401b8033254e259434f8769131a13b421386d3247e26c426986730be221d454888e709f64764148891b096e484a156c037006619f41568450855f0ce416242ad92f21b4c01b8033254e259421389030d3e1da44c684870faa1f644148875055a) (ReplayFast.packedGroup 6 0x12e629184f4846b1a1c11a44b78cea378a155c67505550f662fc83d88957135455e4493827a0712247c61b26c5123630c935e891318543e244878d1646d223dc68b23550b1e34582c6881b10b4206403f807a00fa145c68b051511760a281470d91115e196934688871b4c25b442586361cfa20dc67714350f2e193832313ed0e5e18f877685ff054c17f41bb832e39c2076c42d093606fa027c04f037603b486e89b281db013c4c7894d01da24dc205804309ba3ae405988c90c4245cc2ec893e81db06ec027894d131e13f407683b926360f2c4d9841b072e147c260840c8797016c00a80130cf2182c9e983cb2749106e4c784e110f106ee027898f135e06ec37f89b283775104076404f81da013c37d86fd037651044d541bb809e1bec27f80ed009206ec4a58619058a268c34a842522e62314059922b106a1df445e8933085e106c0fb442581da175c217840d0a3e131a0ddc015002619e486786ef0bae0cbc0dd441b881a147a207c64b0ca212121e5cd7302c236b405343c7822a0ddc7af43998772435a027c0ed127a0e6428f8435009e0f1c4bf840d0796028a206c049008a126c351848487971be484f898a878f0064030856506de0f1c24d80a30df251044c543c7886a0124022918f0c961212027c435127a1864289805d00b60124023804500be01841dc90d723160f1c24286a30d4a076c47a80a3130642f4337859f106a22ac4169343009e22d41e4c5d10bb20a02027c3b900ba016c00a8013274a0f9c1ae810d014e013c85d898a878f0ee46b683990db2005400980430c024e941f3835d088a110c0008465078e4ec44308161116a0c1405993191d62063c75243c780b6004c05343a59bce0f447ac43998a26017402d8397074a07141cc43a58a26010c1d28ebb03ee24941e892731b890e96024804503363d7c1fa8f62873301240218fdd1d260fd47ec40ed80ba016c0e2851d074a03b41d2805d00b6005c02f8061073225ac49e83970792262c9b28685213e0f1c44781e911ae462c0ec9004879301240238043008a1be48a989870c02327c8b988a7232635844aa80b31d6d0f1e02e805b0092005c021805f00c24d94342909f111e07a446b918b03b2400c1fa8e988733010c022839920e6150c9ba43a5931e25ec4a684ef072e0e6629d85371fb90e5e024804317dd0e361d3836d0b710e1631090d10b4e1c1c96a8d8885971a2c165435f88da470a180c13f0236048423d83ee85df16ac47c42e3801642fa170cd17017a02e4211808b0c424642168c00b23910afe8b084ac856300cc52f8c3709b22f7a019c03309c6135c52142af92e621ac26d89aa855b00a4061870484d34b342254257885a1a8c45742558b061fcc200420b80161964360931f0452467a0f9d0551d620fd482d41bf8cfa11320dec271202901ee03d8c4f09be298a03dc4dd09c62942034c6a30cfa4462032c315045e0a540ec86770bea209c412881f11561d8c3bd90b7211a0954843825705560ac41808393043205cc098807a80c70a4c16f82be80b3090414040378bfa16bc99a4035a0b638ec1e7904e8067287c26d8bcc801b16a4314400b837a0164005891b052e240a005c00d00c600d40df86730be206f400588c704621c2418f8874801b00d43728065001a1a2c15680350066342c47584e3109100ce03281bd135a00cc0328035001a1a2c005838505c622a426b88b08067018c3498035037e19cc2ac86cf001a1a2c01980370f36082c3c9406784e62eb43cd40658b0e0032031c059037a246a02cc2af001900d67e581bd136100c633a83192819004675082712019003e3cf81d9083500360068fcb00b2180c30080370bce0bbc0de800b00ca018c007806700d207fc64f88c71362227c4ce893505c22692006c2ef001a01940338011065a0bdc1af81bd00ca018c018803500ce01a44d68903113e21d44ce82d105be07640f98934802300440dfc1bd00ca018c033806906be2672008c011037e0bbc0068fcb037a246c134833e85a33f2c0de82d084d308c47e581bd136217c41898031006a180c43a82650c763f2c0de89b109c617ac49a41bf8016228a008c1bd0016231c177800d062606f44d68fcb037a002c007801100d20b7c349891b0f4e269472c861f04d206fc1be859a85df06f4473420b901a1142006c1bd001a239c7e58031006a201c0de820b136206f4191889e84173f2c02c8601006e179c0188035100e002c007806703fe327c10588ff1146220447b88eb11f60b86367822d0c2e0d62105c031006a201c0de889f00ce00dc2f381bd00ca018c034899d00ce002c00781ff193e06f401a81d91fca231c0fa89a4801b00c401a88071f96002c032800d001e019c10588df113226a419181ff05ee23f41af899503b2046c68d420b837a239c0188035100e06f4105889e85a3342c72c420b9f9606f44d883230016231c0328063001e00d4033806903fe240c17b82df1fde402c0ec81f5133a082c4d242bf8cee48020fdc1f5077506f67e581bd06be265c15f82d100b2180c44d82e1122e0abc471800b118607ec498861b0da221bc177934485c33f2c0de82bf131200dc01982d1254e258427b869700b2180c44d800b1186186c37b883121260b8447f42bf837a3f2c15f81bf12c10afe7e581bd128e07ec498835f132e17cc15f800b1186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e4475681a11e9d129e25387b8911f22044478fc48c5312ac31444a7894e228c77144a7894e1ee2108c89904211ee67cf8f1702d63f6a253c18302e23b420ddc89f0f7206ec253488b9116409a457cfa7032a3d92456c183031205c476642b7856e4622449d34b2265220644088931c6205b47c5489182fa06446f8488182de062444847c5a1a21f141654805910239821dbc5d30bc60f9a1adc3b7100a0d6a454c247004d18a65aa8a17148112ae255862909c6136c5e548a782ea3dd2451c1771ee1166e2cd90f091430a6c165489f8f723c9a44dc6670595217e42f819d032a3e0244cc80f1daa05b46ed4895829a0bda449c18702e237da441c0c50572220a448c1851bf9223e70581791ee9223668c8d0902fa3372445c1bd1d6115f60bf81831c89157609a9102869f1a1c2ae84450afa051c87e834f018922260098160910f4c1405448858ba24f1a1cfc887073e22146e481911dcd221e4438185030206246ed48879ed2060c0c38dd0910b063c6288e0a873f380c6288edc87070e7c1c1425f84b2097a441c14721e522060bf81831b8521fe0e681ec90fb007404592768cef19dc2b494090fc921ee7c8905d034a3ab21adc35b004d21d60cd8eac90df00ac01680291b9509ee329827a90d317648cb4865843208347764863833e399242fcf1d03323d123d4c195033a3e5a395c21304323eba2b3c02d0ace0e4c3d442ad855a1cac925480b807a202a39ac7351f61216e213928890af3df40d08f42901700ec733421f843e202a423c8471cad214e3c386f68b4b0e9c1a981070b4a0dfa427cec31db6066c7294849825e2122426c2431a860a0a1cdc049073601da424c133024e3cca09bc129026e3b1a423c19b1d8921160cd8f5688e31e941fd4141873e11c40a084ac8bbb0c4c1a245d58bba1754317483f89e645a241dc68b057619a2417c82f2036084c7f8482f842a08647f6481b826a42122c1c6970b05204e3528484901b3a347b681a11e5d202e7918f6f033639f210fc21f032e0654737428d85120a340ca81991ce50a26405828d0511202e73a8f1b034e3dda313c4091016189c833480b87a20f34720480586d2009a2e6c1f50a1e0ddc2e647fb8dfe29823f9ca030df6281202bc15b00ad1fb60a480e105a11736059861d222a2bc43c285cd22691fa60e681e68fcf0d44968408f8112023a2b9c57326424aca3efc0df07464b723eac3ef24a90a360cb828c8fa33fec81a82a71e151f2e34b851121451f267e88f0b02d63e523e2c1d304051efe9ad80e28f7b2d9408a8c148f73043c253819503363a123dbc17102d63c623d3c295052e2c223cfcff71c6e093c811479da222175c96b444fa63e113a3c3c6990d2a1a5c5ab4765852a1d9224bc395092d1dde3bb8dd7019a3bda3bbc0cf01aa37323bac775141605545ca477582a6056c520476f8ae62b723b4c7691c9637740bb8dfe8ed31da47d3818d1dad1da60b9817b1e311d961498b408ec7011c11180768ebf13f40dc9238801f0a5418a800e85533c348228e3d03160aa2129c2531c650aa678690451ffa094c154475d81661eca3adc50b0a26289a281c5030a0e2892324c69f0c910aa615489b68eaf159c38f41678d46059a3a9ca8102aa26e23a8d26505010b5e34c82d68e9b3d1c7c181a11d411cfe27e84f917e11cee27f8be68973352c25c47359faa159c7e447339f7e3ec41538ede8a871ccc2a0854320b11cce7e7853d1f991cbe80985411f691cb601180250545153e794819b1d0d12e62a784b918591ca65a3829316291c9e20c85568e3f2aac53d871f154e002437c8a85224e2aa238fcaab21ba2aa437d871f153d1c8e0e181c10e4618342a586308e3f2254252871f0e47070c0e0858d0c1a107c318471f894a22542ab871d8842107c171834a8b830ef42e047178cd211241ae80008e27185c8a3470583fe088411186c28ddf089c11482ca8ddb1bfc5f046eb8dfe309236bc49b0932028a363c2370edd1ace1128806810b021497e42cd86560b32072c21b01c91a1632d86d9046a42cc35b90e48b5b1bf434240bb8d4216b405d42539c7a094c7fe46858df6301a2dfc6130b7d17fe36b861f0bfe17b21adc53f06b518ee33a863a8d07020c0b045838a2204548a4858287770a4c58242d5884e14341bb86950d9e2c941dd81e110661b7c3e091df05aa118a340c49d0d46237233cc59d2791160e28890bc882b0bd41798583082a155a32ac31f05fd18ee016802b06324f5a316c0ef02c118a65aa84ab1855189e83683cf1c89002e0058c8a8c1b002c61445c180161702305c00b17f5181600587868bd7002c9a64477801611da2e7c00b2731170e005936c882b002c20a45a180162ab22cfc00b230d166e00591ca8b27002c4eb458d801626d22c3c00b24a509ae005826a8b0b002c8d14583801644722bcc00b110515d6005911a8acb002c83d4563801641fa1dbc00b076d14fe005914e8a73002c40d45358016439a298c00b21b1009e005802680ef002c03b448995ae2b4c2448ad48a2f0f3c6f644fb8cb61b1227ac1f5077513c639382e689df02441e044e98ce63c421ddc3bb225e2c92272c2052382088c36444d58cc6196432f865119d1055e0ab8b8c870b0e143ac42bf82960afa1acc6cf06b100c614a8030859b0a6416644d18d9e2e8a0aec69702b9) (ReplayFast.packedGroup 6 0x180c11d90af065a2b041334acba57a0d2a560d2e3069109561bb825482bb0a540ae4abda25e206238bc6570e2d2ace31092d4955b15f47eb478383061e0a4a2c9450c5d225e06488969557188495b4809866e47c2384c709101123661898348914f48ac84a8f048e0b229c3db88d901890b0e2db82c283a7074c3824aa7a06e2a9c7aa4aa983ee49640548087099528ae3338a2a855b00ec1564aa785a6405a550ce27031a40ba54fd04d0d5e40ca548c65b0f612a167c48f0102e638ba540c4410eaa133253fc75525ad028600d80a094f71adc3184a6d9ad24b5c535c6d90bae177c1dc937094733db40d18f2e936b26d47e94a35939e3dba516c13710923b92515c5852299289e2c384cc90774a7441d88068e2f193c33286630e2d286e11281e6942f3ac47a981a11f291dc61868770942b3e4c7a881a11d5d282610c90ec8b6716cc55a86ff156516ce37e86fb156116c62d985b100ed26364c68fce93fb3acc7cb81a11ea927be22583a3237908e644292d5047114ce2998aa093c70e9c3b149d7a086094471d45c78b8e3e5a4dac9b50f531ea479149d18d7a1ae433449cf83463cc24dac1951ea926960cb81951cd926367c981971d5d0c8e4c689a5064526c611d93c0935f3acc7aa819b1fa526b630f92b90c6109a60418268935303bc305473b8e76306c2878bfe934b2634192832714dd265e4cb89a5064e0c7c54149a595460c6c5d249a195ea1be4579499d9c0605ec7b6495592aa246c271899b96f62f5c0048b4a932f293c98a89be932b01ec5eb432393da0c8c4df498d9546293c1908b2a868f360c1a3498b81be119c8d0804a93131bec37e8c228d67041c6a08d368893196422442398c06201c13386b3047207aa18aca1113ea0c544e1498794c60f2c4e24983885e06fa4bfc0df24b125f65e4811516a117d62fc85f492f30c9c5354977863a0c8c4f1497396fe2f7c0048b4e816b284405a8a5e92e31764141496f95f62b04565800915ed14be82181871f8514a6294852e92db19f48c7496b8df2028a4a4c41d082e01da2a0c073129114be2a0852d0a5e3f7a29dc239004d14a6294853a8a8341d42a08fe28fa70ed43e9943a8a7714cc29d8fe09237246c5d249699e1a40dc1538ffc900b201474842cf859e4e0c86849659e163e540b98e3a92c3310c5cf800916c902d605a8a6292b74f7437c891b9236313a4abc6a52415251e4a38ee91c1a05cc7bb495594a227fc0048a0a92a7254c473c8e71b7d254e4a7817312a339f41388f7a929f3bbc1388e56928f251c76b816d1bb9251e0bf816b1bfd251630f893a92830a9c1278a6c927f2da416f8b2a927b24f437f86fd14c524f652f86fb14c122a607f82451152453249dc923170d0b8600083d3079a31ea06dc0db05c124d67b293911f4d24ce31093e50c5524c678f8e7903363daa494c9291fa124b67a9819b1d6124a67a981951f29249e61b908b1875248e1d683a90c61246e0048b6891d323a47dc49178d7e18c2018c5f700611c2684a922a840308042fa87088e3f1bec43045f58be21c7a1edc01d27d5003e2fa800e80cb209c03283da91e34dd44788f6503363afa431c1a51d1d215e7c88e3702e63c1a2a7c8571d390ade5198a2f141200244fe428d844e097415b4289851a0a242a7819d10c5244e4898d1f19be06946484913922633e40cf8c8c9227065c0cc8ca691eb23d4687490981ea48c2483c4352149240e0c1884689e713cc528850b148113ce27984ff148d031606286618ca6198246ad1c111a90a360a7828c8f4f1b4c9d1473f89fe1cfa394c7a70e5123fe28491fe8c5b022431648fd8d36274247dc50924f508d636c8234914703ec4514615828630fa09bc12f026d15ce11385728bff157c2ff4477804211da12ac61504a9039606a80e491ef3d4c7ca81a320c523d66c8819919d923ce5be8de491e306740cf8e70907f2fcc27f883e91df509498448ed808200ec75a48eb9b76063472748e99c0a093c7d845819ebe3d9c2c08f4091cf09c471048e39302132a441d3132595198633086651105235e02480270a7e0d4c22847258d0e1c92407c8d720e6392c1e7906a8e571cac7d682151f6d15f62be880e8a031404281c503144e143451a4501947e291c2808a32915b491445648d791ae390c1e68e4691af0f441e99068915b235c4568171030e37fa456cf7702f63832453c8a7115a3ddc0c48fa6915b05bc0be8fe2914f3f1c7c681712095227e46f889f114e3b9c0b78ed4914f22b40be8ec8913f237c44f8181114d237e46f8edd115a3c0a46fc89f1f8a05ac7c547b791be1edc7bb81771dd11ede3db81831dad237e7d38f1902d63f8a46cccf71a39235e7258fa702da3f8a46ac759040e0a6c163480f9baa061c78a42118422203c46a8df1031a3b2246ac17b02ee37223b6c02b0ed9234e7308dc302e63a12468d0af234244f2457c8d1115e06640ce8f2691a33dd479a81a31fc5233e6f88de103463832466c15302aa2e6a444c0ef2461182e444860a91871b7c37288c30ad1232e0fa92c4917f22fc7f148c789c613645b048c38fca42dc17e48bf9fae0ff4748485f90be3caa45ec32d066e440245ac0cf01aa03246de48b1853e009a451c083060a058244fc18f115a05dc7b6480f901e08440b881871b8d1b1e363875904c9226617682c68f73)) (q (ReplayFast.packedGroup 6 0x17948a6430f97f60c3a140c281068e0a04182888085030c1406584df0502050c0868c17054210e2140c0cb060a137c8b091bf0eae0cbc28e851f086a0a023abc59f027a2fec848811a850346fc8b082450db61d5c06c923325c2036c3d1862104820a0443e86312476204a3abc245189626840ff85fe8e2f028c49f86f916ee0b7c59645ff92a6153a26fc34b060a084494a910d043e006ca1280b888732fec8a6438d8482469a183c931060e3a2c0d08f2c860f065c0ca8e6a812302442618162860b0c1406586db060e42ac03e4307a4f21c5a182c307060a0d1e8df917706890c1e1828347073d0c1619d93130a3a032c625833b06820cbc19684c1237e458485580cb060a1b6c183861f0a3e0e340ed844b089a4c8c34384850b72167c318438d98d21194343893a860f130c26091612156032c1838c01109217fc225844d237a00942fe8c01020e17fc85591bf03de130c06586db071a46fc8b0859f07c6103c0ff89a111161d5c21c86af01461c442d986eb09be2fc408a88f28bff46fc2fe81ef215631a41c6ca6f13420f1429b80a3071a26521e2ce37031a3c1a1c6c61b0da217f437c8bd515462cac62083c526890cee3c78d8306950c864028bcb11d5072e536888081970c840e589390196360c28e8d6d221a006c05480df14fd032e19080cb0676147203ac07300ea0bda19dcd6914d64c6a0eecf21033639ea065c3490642020c1ed851d0986072c2ff825d06764914a1280cb1dd649640ee8631110e4adc114861f07190776a1292450fbe112c92889a11116253c8159009204207747f5494f929e060c61645ffa6124dac19f806f17f618c484f85fe8643072c19091bf22ed17fe2ff92be86430c840e5851d12c235b40a29425173e303417b496184220c860e58d8312c20d049fd80e1213a2fec9e0832117be410a4b0c1cb1b061e3a3e8c14325ae305c3aa456798a23e8c2b38fde86c318c41b0862e8ecb4bac08d4579885e46f22b8cea51e9206847c44269834236fa11ac3171509072e0e5834b0a3a147c98d89070eaa150460b41cb8a3a0d2c0e58c610d0603ec06e87a325c64c2c8b091bf046a09a412f92b686ff25cc5f141cb868a072c631851c84cb18bc12fc6310c3e16e20e5c34b18c2072c3019161237e4adc5fd86310c3e099495c851f0b7215c45f041cb868a0d2c63480e122c246fc2cf851d09864dec630851f08464a941ae81cb0c3e0dfc20791b883970cec8df86d90af24d044ec8603029e097c994940501f616740e582350fa21d945f88af48fa31d9457a8bef0fa2239e473818d129d1d960518bdd12c2246c58193dd0eca230e2f888c28afb2ab42be8ee1031a381a631d441067d29ae3aa80df14d531864aa834b0286305c53f851c98bf08641098fee98ab03bc3414c5198a237ec0c38f7298a305c40bd8e08886f1d9c318854b086d313e1e48c7298874a9c2d2825696af0e548c08b5693432fbc4d080a2985b3ed45bec2711d1d10fe318843f0c5d1ab63568b7c98573c047c48177208530a611d91a0983710b444891d109010c6e3d2831a94df093c3e885b314dd2556855834a864725540514321864616cc1908af48d8f45cc3634b7796f22ddc37f8b6a849f3fec813824f1c75303631880750845081e10381fe97f7176464a4bef97f62fbc57e4bfb8dfa1bfc5804bf39c7240941278ff897e33bd480c82a71fd52fbe37d8afe8d8f1b1c31741cb8c06072a363c6310c3e205a0e5c1cb0d8e081e17782068acf05b472441cb83a2072a10bc2170acd1d5e3ab818d129e3bca5f3cefb031a38a25f0c42d08a12f7e717818d1e012f763e88b0297af3c640c58e4a979b22448dc4bcb830e060c6dc4bbf9c4a061c7dc40cb8442032a56acb0115aa2b3a042c0df01092ed694a8166975b3bac8d091248eaf239c7114253a09a3fd482382530ead2ea6807901d174709c47524b9f828a271a241c48109061a941bf48498db64e3209bc137109105fe0bf8ec4933b178c53544399e1e063471f40ff88720a8407f48918c961944241488f9dfa223c0bd81771b9d223e6fa818d1d950c6e11b831b04c92206447888111222672516cf6f02ee3b7a4bcc02b005a3b62424c849145a04b4760431ba40a3a5413f431786360c5c4bc4b8d80e604325c3c39523052dfe3ac8e9522452df610d939e9607028c5968b0300122c2a5b9c22703cd1c661ca871896af0e5424a4b558b3a206459a4b51885e11324c4c14321e513b60a192c289bf138426f8b4e8887109c27684428dd726243758c2695eb2bd437d86fd167525e618f897895eb2cfc37f8b3c95130cb422b925f03d50c6e18b831b16250c5e1908317064a2a2253ad35115290f2e57a83cb064a29d25a5d30720c52ce677f8e2d031a40ea550caa11df12c56056907d015d2c267158b09030e05c46fa4b099ed605ec7004af38d2e2bca369c66d0cea2c820f0c22d076a1b4c0f0863f0c864224a1d41e1876a1b4c7f481e10fae18f47784afb8bf23bc21f5c4190c020faa57bc32b06912bce34c8af295eb2cfc1908ab49177188c14247ab8f5622ec62d431b862e0c6c5394af38d1e2d62578c6f90065075e310833f0c0608dc1eb9205259e075c1324ae78c3e45ea56ec5a70d4243ea56bcb0700122cea56acac500122bf2569c2ef00ed16168cc858508f52b0619591ce84cf) (ReplayFast.packedGroup 6 0xd8a446c6a30cfa10b42ed469b8b4218ba2e2c2310d3607d42e2472593be22344ea86fb1f9627721a7d0e5069e1c9244dc9a916a122364e5884313be272400489db10ff1c8c09a8d5690fb2edc37e8bba900b1d443184691870228fc3488a608c9b20143db453b8c9a197c22644a1852e2ada232c68b0d460bb48f286c30942183211ec23d0a750c56232831490c7218c7748e4f034a3b22431c8631cc6065c76b4863833e06647264861a736284c0aa8b9c909b2fec141440b84424da2143c2870816142c14348498df22bb2417d1e3249e43c240ecaab0cc6345c77546938d26487a046c08d0bc5204e915822d2111095634d825486f714441bd440b8a26102a402d3b705111ffe2e38a4683f728fc5028a3303f62972199cc4b06651f568f787d48ffb156c1188d2e8fab01a45da8c4281973e943588f868003000406547c38002313a042c001010913b600084ec8f5300044c44757800243ca2c2c0010b091d4600089d08e6f000448847318002262a395c0012651031600080c48e3b0004426470580021f52180c00106010f7600083dc8d97000439b40db8002036a363c00127011b0600090de8cd300046394477800211da332c0011801198e00093408cbb00049a4465780024cca23dc00108f5193e00092c281fb000407e462b8002486a1f7c00107dd0f8e00083e28adf00042b7404b8002012a2ffc0010ffd17b6000881c8bc700042f645db800219a225dc155097504fe00086db0cfa22dc0b3813f21bd174e17482eb0b41171e37c8a428b8727148f089f68b83169491543bb85be0eea2d2c68f0d3228022b9c06b017114e600f8025077a14e2103c001040d15863f186308abf4adc4d684568a6f1c5c8b9453380021a8c45b80690602169424244fb8ae60b2a243c32b090d024e323809289273a8474d82d31cdd11ae37c8a1e83c318640f044698bf217dc4dd446592ee26e418c89b6889f09cc5b04423905a09cc5bc4413866e0d22103c207043d102e2888be4878b4434078830a876f1be451142b58002051415a89d0875328e40cc819d1e41047e4da811f0f5228d21c3cb53163e0b7c60343818d1e1a5c51d437b8a262fb2198c33106f6218c7b7437b8332067c73e43318b8e3f4a170c5130a222892140c65309f5082e513916c839703ec45e41358e461c7208fc199139d037e19689b081af21f4887409f90fe1d42049c69b0f850206328820a801719f42274001a3360004049809f001501c61c7873100a30f3420940018002176c2e9862f1c1e01c460b800b8502000604980d70002152c040400180020d741db800b0126016c00980510bc61294443886110aa214420582e11b490206005805110c23f2c04088728017037c005834481bf035c90380e101be0ea417140df81ae052490380e105a22642040c6fb0101002e06f920701ae052c070800a81bf195c32786c50682035e1a580930d7e466a03ec06100b6108a028c37b012601440a58c17240d0146049805100fa47c493c407d80a201f406b926b081a037c02891f081af035c44640df812601f4903837b01be014432b865d252e072c1e24051812601f40a3849b066249e4084811f00fa024c1989279057a04d42af856109360e049478051000211a41c382c1054a1aa4232872b105e34940c38c7088d3344463c81871b311196000802f0e2a1e2c1738d5b1a4e3eaa198c09300fa119480f8aaf06623152232c09306f6126c32b865d1ad20f161e284b90e090f16049849b06f635a428c437b894a481c1bd86570c9e1b0436288b90452051421092c923ca04321bdc00106ba198c365433981ea1a0a191c16524ae363214ec0770b2a080a14dc34900ab01542e980ad05360a740a185db182e18ba14ec5db0cca174c1a082cb0ffa18aa09ac1351a0e04ac65e4135825204d4664429b80aa0a062ed85d30c560d2c9aa862e80ab015436c851c83fb1884887405588ca0a0405683410a3e015406c9161237e124c3d18adb01b607f491983c922e507f6318829b0d8e1f142c881fd0bfa204c0f4889a85371d6445081fe80ab02b4140846506720cac28e8055237e1d5c102829b053a0dec30a82c10a3a4e9c4d0888b064616cc2998bf286f702b43458b50853b02b434580e115b62d4214dc51f015a119419c832b0a3a01548df8757040a10d43d1846b018a016c06e80e10b8245bc4d0888b078a14dc19140558a3e0a0423280ad06720cac28e84350d161a9430f938105360a7415c91b308d2204c2e1837b0bfe18c4317805522ad17fe8d9916101c2305c21192af131630043fa9329048600142ff89a088d31e8c23480e10392255a3abc7a51265137e97285ab0a61119605684df015a0d2c15980ad0d16147428f86d9270211940ed47178bfa180402a927f0c611146056868b08a119865bb86fb0dfa2dd22f2cbbf204d081e180834a83a317640e8820689bf0af41a5432f8dfe2ee2182c53f08990a0619b80ac81971b6487140ad850202b419780ca85030c1414080cb11a20374a1540ad860a0d1c1408305015a032c93985630a3902b6065832d060a0a0492283470159129e32d8660868f1474483851e815b48dc58a80af015a119c253806b0036509408d8307037614dc38b430581960a04182930b065a30fc0a590ab22ca46b2182c28101964b9c477834a85030a0433283050196))) (q (q (ReplayFast.packedGroup 6 0x24dc4bd92031ada4e9c0b081e98abe4b1a088c04f002e0f1c00a80130086011408881e90a2a058c4bd84db142d07a6200804e822304ec00b80130df2230408880bf1285044601c80170df2013c36e8049008614542a482af03e6250a027c05d00b6071401cc4a107f2013c85a83c7002e013c08884e309c20ee449290b9007104460278043008a23c2027c04f00860442027c04f002e09dc0f482c78df2250a0f4c1e90a2a09dc00b804f058e1be44af42c7802a128400981e902c2016c261827700720fac030805d00be4b1c8d2804f0d2e0f1c00a84a1002607a40b0805b0986010c13b803907d630a436c920307ba187c1ae86cb029e0174030810d058e23044cf80b326220ddc0c18b28858f005c37c804e80730f1c00b84e30072013a13bc3c7002e138c00a801303d2145402e805b0092006403082c5014e02a44958389123a0ddc252867d0afa463c10dc10d0cfe0dba0f4c3c70536103428f404f83d2013c4a683c7002e07a44c784e109420054009804302c20fe41dc81b90d9623240598e9083d3128402e805b00920054009804300be01840f48601083225340b083f9233a0ee44b393a50d964b1c464865d0166187c4d383771d5507a602183c7002e24dc2718111808a4eb206fc19d1d1d00e637c892e802f153c893854f002e24040218c4b118a26cc34c80df129649cc22b8249107a017402d804700720114059851323d220d441681e91346124c389827304ee39a41ba859d04360444948941f038a3a220f4c0150026127c30f87910cba058c7e040179366010c2a78c4b118a172c4d5868f0c3622740248047002e017c2ca941d093e255c905859d133207a44b1865b0cde1c6c41a883311561f8454a938b11ca0d7419582c705ba1ad424584488b2b240444e88c50b2a268a2e5c89d0086153c62588c500920b144d189b312021656486894a8a9f3f2c48c83c702a604ec7e588c5002a004c0b08047008601142a74537a0ae3d5422d9060893f012402385a32839124e46289a303ea240223fc6211099110e0598492878f0f1c7e58872878f21e41e3871e8803126445c43c790960124200885510f2144c0228443058a095c43383c710b1110e2218878880321e4024847f093e017402d859510ba100442c85150389100643c871f093e13ac43c854910aa110c1bb861300b601240098019014e02a442883b10b96430c20084070c4e02cc29b88428b9720dc8f4884a8b2b21e42ca8859088621e412b871e8b2b12bc930447f88fe219a24fc8790e3e13ac43c80150026010c250816107f2145442a88590d2e127c43385952456312c421459586ee21e430c88350efa165443580a710a20ec420084091aad165637c88788943010c022821e893f21e4024847f858a110e37c886a87671d444e3410783b646e4225847f0d0e041a07dc0fb11620582188c295094108ce2698442817f02fca07415782ae2cec38890b082af2c748ad815716460ecc8ce8b19076217dc59e86190a260c4458886d50e2208cc1fd8ab9046223e459a855b211216fa119d15b02ae2c8c1d9919d163217dc28a8b1d167a1b6438888e10b3a08cc59a85950c3e16ac34d849d093e1542119c3b10c32144c1888b110ab616fc41a882d26f208cc4088a71157207c433186211556345ca1443b3963a2cf48ad8b21164a20d441683b3163210648bd86310c3e2d521d9c5f706222c44592883121260ecc2ac855b0b962cbc59a831d0c3e168ca028a7087670ec41888b11164a20d43be86190a264de41198a7116ce2ae20abc6dd22ba2cf40ab8b1921362ae430d83111622056c285848f0766190444843b38a16056c37b910710621b948404157963a2cf42fb83b306222c44283815713e508760ad8427052e216c370821c912347e44f946ab8902224421686ab22ad22660d18f4890eb3f3443a8f4e90c73d4c6f2818d1d891e763ce851c80fb036456d404f80fa013a3fecf4b032a3f1a326c8ad0c990a2614491e310c5153e4a8854e88e7236c23991c28fcf0cac14c88988f5b185c3fe464b89d604fc25c44498c96112238ac39502721c523adc75b148e1424519458980362e321aac58906a91c2e1d58762854f10b44f740e781de02244418162800f039c00382a725fd1a061c787e6893b070c0e0807684af127435182570e16194462c86c90c62107c21082e28a67142c0d542578d021a8c24e80a704de19f4319842d0f5a041c29982568f5b10b433e86a3093a0ad43d640a7a83e106447f86b70aae1c8c47980dd283e23fc32c86a30d6e196c20c8013002a029c95b85df120e13349068160920f14842a648ff920e129421688fe920f1064252854d0a420ee496b8419094a153429084c111ff507c137867d0c660ad422648f3883212942a693a711e6103429048f3894a1c8c39346238c464c8a477c1150d250c5618b831490b71a7c42d48eb82ca06ea46dc3ef1a5522f60ad8509076a4852186c6cf15f5023e186910b011e293245cc04511b5228636c881c90ff08c486290cb21991b1e35186c68cd30e247e58bc687132f241c4891f0df221fc5e2446f989645cc68b866887132f0c7e58389178d10ae09180f7105d0e2637d8bc886c7469c04680be825314241da861d01664874118815b08de23ec3ca8797193603443b5877d0e8e10ac13c88ff092206c410683890252) (ReplayFast.packedGroup 6 0x83c0a84125809a023c09291e3093d04960478f6f043e49146fc81871f2901360478141024a08448f18215009a3812148c0cd1f7109a610c8fb8842b06540b68de4830b196c15c8756824b0504098820f024a054609e867d0d8104968b086a9041e023c0a880d915b607149fd87a3024a036c42b8185007a09a46e98e291c7200ac1ca8e250432035410a876c84d300f40148173019e3c2477d83951dea0b9410c8215822a4c0a0c2cec502e637920a8c08f02a205ec50b416f8d46147a0a8c2691bc905060a880dd026249148df916100ee04f40cb8141017614644ce893904364c7c2664151a48a050424f808e8283478c30a821e8263023c09880ad00aa05448ee842b0282054c5c58b41022a3d240bc817502de379476286151e610506047813100aa3e240a092451bf206140c58f6f00fa3b3a0a0c08f0262015405681510856028c10f82bf142a050449c86b10e990506047813100aa02b40a8842b1f1237e40c88a168263028c04781d9042a0a4419891bf22c204f42cf807710f61da47de83011d9e39f46fc802b03163e241a08f830d62086409884111f2605047c74301834a395c0b98dbe841f1b6c36c820e85230764047924504220a368df9161027a4be48d94215823e065c06c93fb0f464aac10a92450ed108560d18ec502e649146f241d9a3c6047c56d80d9032f27f40c0c181034a068c73741819cfa069c79141518146023c05680550f3a054414d91e323ba246c0478adb01b207642b84151811e02b4345842d01760a6c06c87a30899041610c93028177023c05d829b0d520a4410f846d131a11540c088df032e3b7c0018f6f1a1e04cc24a81510f8e1c8433e888d020a0c0439e828d0e65065e047821502d6065c72b4215811e06d40db80bb0302237c14d86a90522087c236898d08f211547678e7d1f1e00ac01d838b260633b4236867d111a0c0439e828d1f0608547bc4181893a05bc0c08ece8523023c05d8210849703545ab40bb81da023c05180ad00aa1e7405d420f8eea33b205dc90f1236023c05d8a8503b30c7c9ee40bb8d1610b48b091bf04361132047cfcb14a22d74051808f146e028c351826f0cfa10b436b88b700d20d9417a859d14961b045ec408f94a2144422a808f141627fc14b80570b36290439281d90d4202ec162858d0bfe0bb4396837c83b3161c52588a10b7e26fc418909323ad023e528808f03b213ac288813f146d07664ff869904de1aa40ec87250c36164c915859b106a20cc3238291052620b43e0888d0bfe27b451b86a105da0cac08a858308c6292c46a882f1e7e0e2c107917e83b3161c31091d9189611bc55989ed248a18043018a49143226fc04f81d91fd6385412583590c3228a2047ca5113fe161c52084f30b2a27b4149859b0e4a1884625846f1566023c9228601137e027c920824e8b371a642c9922b106636c488a82d723a628da2cac4f313fe0bb43f390a123b222dc3ac91e30e4a28dc28d8bd30b2707c40fa8c9f1495163635085a70f61143e289850f147d161625286a123ea1612049c5cd022a143c1bb8092890b1a8c24d873d086a493418084848b0f3f2c52745858db218cc25282f50c9e260a2baca3f1f9628f437c8a3b0df614fc51b4509876a14240ad8ba10c8618dc31e8645172d159611b93c28ac7302437f8c0a84bf1064053825f22f5023e196808e8a9f141496c443b8876478226ad4150aa61fbc4bf87b6824705544c24073a76e470c091812109aa1134225802300e646ea250c4a11f962b3a250c4a10df22b42250cacd094214fe252853984ee04d42ab44a19f962b3c56886fb1591012e12d804a851322b43db81010511127e3e486f3145912767b781751dbd1036a0283ab256d101605986170a220ddc40c867908090e26006861f071201b4206400d8c3e107c0064493826a18c215acbfb07f21c0a07dc6a300d210b433e88b7056a03b2009c01301f51196009849c859b004c16644578026119211ec0130479105600985d2881b004c34d4401802614e21fcc0130fd90a76009829c860b004c18243c7802616121c4c01315a50d6e0098a2a867b004c2d8420b8026082a171c01312910b4600988a8858f004c2cd42af80260d6a09ac013026909de0098722849b004c126426b80261052040c0130101086e00992ee83d3004c16841178026045a0b1c0130c1904ee00986048223004c2f540bf8026168203bc0130679018600992f080bf004c2c9405d8026163202dc0130b0d013e009826a8093004c8c64047802615d2022c0130ac9010e00985628073004c29f4027802643da00cc013004d005e0098076802b0b8c009c04f0072129400c801700260054021804502c6285a00cc04f0072029c02e8015003201840234017809e00e40538017078e017400a801900c2138c26d8921094a011e4c1821b12d900e60278039017e151c0238111002e012402286f912be016c82f905508b63d4a02dc017008e013c02d8039078e017405f854902761be430d811112be1c6c41890930caa245436e805f00c2138c157892f240607a49d3413b808e04ec13b8016817f011c09d8017017e09de37c88c0817f004c05f82c6808f044409d8043008a23244b38047129a02cc2878e73022a2412023c13b1192011c021888b009e00e42a4805b078e017400b80150026017c03084e309b6)) (q (ReplayFast.packedGroup 6 0x3ee416b908f16f90e3e0fd8fcb0936470c1c78391174a2d145c884ff22950e467e581fb09360e3c8e1839109c6138426d8b7b172a0e4e28f81f687231bec5a0835117150e3e8e18ba7168e2eec5c984e106a304547a941fb86a2023c0fd8fcb07220e4c1c78a22872746fc136860124662c5c1028393140a28cc9f08a5c872746fc1368601162e08149198fcb011e0b0437d8a5b27c228c21c8c351011e07ec1c88a1313f2281c30d8399069620d417982f5105a0b8c18b8630872347cc1c88a0513ee288c149860107262c5c2ce8a5d27aa2c121c8c08f1f960e441c7808f09fe16fc41a882d1f960e4c2ce827305810e4e3188417083a00541a5439187263f2c1c843939f96169c30f87f5071f1bec510435183f609dc12b80a70cd2288c50385110d2e186c8f986f713f627944198115052636c416d91fb03e2327c50e41fb871e18c409a838f0c6210241368fcb011e07ec1c984ff0c361bec5018a5b0732327c41a81f10ed61df41a88a3087273f2c52e8a63140a1a8489f8c9f02d2295c0e989f70ab219cc03485ff052628fc3248a4683f7185c047838f0c6210247e587f303ea07ec27f8399106a1dac3be83510df628c20fdc57f071e0e4c890806903f50e4e04787af239a28ca1c7cfcb0b3a169c1c7808f0fe60e4c30b82730fee44848618833239a28cc1ccc4ff21790e4e52e83918df6296a1c7c27706fb0d2c35f853886cb280c0d08a5a86a302cc88b41a1852e08c430b81f504e64f9c35d87f903421c3a197cb65182a2bbc2e28c3c862f16742d38b1a8617005436641d38ca6074a003c12b000d01461c7805086030f2c4c3423985da08e2173d1430e550b9601488d2830b194c0c24253900e094a169c6fd12b50b3600d8476858328144ff86fb14050aee49e808e855f16b42b1429190fa1bec19742698cc22da44b58b6a84b3235c15742178df61fea0c5cbe90315085698588d083170c2c15091b280f30c5c91b8a84805b00b403c818b03b338f46df81a71bc906d68f192ed236505e624085010a6e15d2086c15502a62e62072d04511323e22014d245005101fe24c86aa805304344b281f9005201fc0459175246501fe97081f8805303640a18adb23c63c9c6fe80291efe03340bc807f1f46077c318407f8052478c79380d902862b6c7bf80cd02f23e7c291803d025a03943b189e307423e647ce83cf06a201fa072cf9f1efe3ea40da80e482f3148c01e85490a961c2c7d38fa31f5204b422c86ac82df40547a982d3206904364b28e3b02da3f440a1817902de04320bcc9651c7605b47e8817920860b040e681d9066e093c0a9875283f307e44b2420f9a2e1d520fcd1e3125107be35188b283bf0eb43b141d981b2260496b41cd81b2050c487810d00360a8491280b6836b09b491940959daa02546fe4189827a046c0b7c01b25c10256080809512c9059e2a9808e82bf458406d414181ba2aa44444131a64e49fa083c1cd04b22082067c3e303bd030e216810681771a2c2394091831a01e67868ec5034e395a016d0451e92069c7524013809a478c03c8091013a00b47028c551112020c260851f22861a8c23d901f0cfa22348f5911f002500b602691e300f20244016819b017603bc04780cf0d460b34086806b21aa030a067c02d033602ec047809d01de14640af80c3248a07e4717832b0ae60432061c0ef125a36fc0c48ea506560cb479c40bb81de31540b080891b7d00b604781b5036e450c04e8de5248a31544448083125a016c0c48f4911464af49d98f47043202ec017802d1e9a3cec195832d259a4d6c069839903dd02ee737803b0d5202ec7a8901f088a15bc1528f4d108a0e4c2ae40bb9cde00ec0419183072a0e4443a92cd1e99027604e80bb033a067c6f292451cdd02ee4d792451c7902767e98f311c0a069c9228e8e812302448f18079013a023c05d8187033a418a05dc04d011e01e405d92bd0122478c04e803d00521aa48a18fd300063efc0a0812b04d23f3c22c82912605024602691e300f2027401e802901de1aa48a1808f012202ec95e813100063efc09581411f9e030c13491828187030c0678e8f26623f320a0c441088e407c222849b094e15bc16087350af61ef2098c0bb012a00a407781b7036a061c9d69331245e18b482d84c126c204c480f84450ade0b04827803520ca085c7fd4131a57a40d482f839520be06d40db86a9230608642f240bb812a07e4297409d811e3cc40c38f5280f3478c354804d2156185456d82a505da030407080d9013a00a403c816701761cec7aa40bb824a04ac0988219017641740d38eac82633a740d39028824b40dc0d38ea0817700f417387890f164bec38a80bb088a41440d38ea881773abc0d39060813b37947128e291c6e00f4095821905ce1e243c692fb0f9e38d424b84451c7101e602691e302de2b6c07090ab05da1a2c1528fcb0286185407786a922860f1c0b281610bfe130403c8185057620ec4cb8e2f20823d2480e8c5f2062410c7f9812b07a213c404e404d841e04c4354804d024a0504791803d0176076430a8adb1bf2030407080d91efa00a43dc8215142a04b41ca82e508aa1a8c98184ed04320bb47c142e58176147c0ec42158936147a05dc141042a49140cb80bb0a3d08560268ecf011e37e40c68f9482a3049c015803d071632620a0c131024a) (ReplayFast.packedGroup 6 0x136c25d40d7868a0d2415a8d8c817f0bac1748016817336341a28b3105d607a438140b795fa31745588c57180e24345ba408b848e0062028c317144500d605b803504fe070c05c808b22e900d601a81c30292088429a80512256048401080f909320de410140518292070c29a8221016e014413e80bf01ae4b8205fc03503864c4c5d8854b073a238c0bc4051844202dc028803502921e940cb83db0712080a05bc051006a070c05f822103fe007401083db016e44ac0cb40bf84ee1c940288035038605240c580bf0c6214c491982b70efe0a8c911418b86820ba4229909d062a434c80792331745014601a81c3068205240c5925f0476085415a82771b1a0c2403a82f70732286c32d86670a6a08a4a1384370552131c2804035879605241b385470386014401a81bd0c624164114824d0a62414c225844923c647ac7a7845b147906f6318824d04c628841e883cd1c6a49145d68ea90e4a02cc518405180a200d6813814906ce070c1a082b50c620b5c114824d08ca098c2d481bd13ae00d49e089ba837b1d54813924503d6449475888d5037a1c92028c34102920d9c1d981c30a461b9486980d50c6208a41268531207a40fc34087a100a10ece82086e520b50c168f191b885e701fc8f180c284bf0e44319402d829200b2052c0a504bd0a8e1fb83f11d550a16121871d0cae0a12112cb010166302a098c1f70af103f674281a71e4d03c62e8897080bf418c0d38eb0808f017c92b402d868203c4016930b01ba4b8c61f80fd008e0934a0f40478c1e47f45d9886902ca011c18440fd81e200b461f841925c500b607890ab005a305c20c83f9017e04d40fd8893044a04c403c402d81e2450c1a08631005a0bcc1e386bd0d7203f415182772156147492f917106090a8e8a1816507b6130415183b2878f18c401680f1215602b40e1824d00f10bce35f8547015900b617980f121560d045f4802c86cf152460b42f3a62603c2129c9511ef908d6922827e81e303c449c8341046a18c4a0f80bf246e089437a423581e224e413b89c683d703744438263003a48dc0f586f481e30d041e580f1078e0ad489e823481e714f402640f187960d041cc80f1078e0c52078c0f1221a008c94a8341044a46fc11482f30c62509ca0f899303f642d409886ab050e0d9c12940f1a21a03cc07882f704ee09bc60b880487970d0484e43c786822214a0283f9256d0f16036840a84b307fc70f912280c3089c030423b84760c244d890af0ca61b6c14c865b0bda0a7c150808304b24b8a1cccd83078909ee99d88a521822f8a131d36f22f1079e96086c480f301e40f3851d04c609ec21785ff08a1079e225814b00f2305c8b091bf04360fa47e58755216a20fc3148769101e2a847258bd71e32412c0b2933d06820cac1968b3903ce250480340798896052c13d85470932152c25180790c621d545fd859d216a070c00b81df0b5645d4919923522ea0a1c1cc832d229a0f1c98583e8878f48dc4078aa10cd21224473888a873305940cb409b82ca0cb498540798732112c251854b0932151c7e5827b0eaa2fec85a809b0a960c3c0a581c3002e151c2a582870ed201e495b917b246d01e69b780790ee6089c31843998896128c13d814b0a96070c00b86ef0c6104960928f46872309dc2ab8421083e00521c7c725140a110c519436b96f22d4c9888ac486cb242c7a8433d867a27121a7c6f913810cf619e90dd014e0b8c4e1433d93821be483c89c2862f0c5c19e808f0db241e40fb851f01f624f219ec31707da0dac19e8d6d27524c24036825e867b10bc36c86850c0e0d3a15cc88d057203b218bc31720f2291218bca470df61be404780a714850b568ec80670e4901767e589f5062e279c02e89eb13ee1be40ab825715ba27844f482d513e10c5e04789f70df60c5a197c6fd011d017602e83179f9627d202ec05d13d227dc992815704ae0b8a02ec9f705c627dc18b89e713ca0ec44fb850d0df2055c13b867d094a16145a8855713e2102420f842104aa01742ce845c862f029c37c815685eb1bfc04742e38df6023a16bc1c103860cf431841fb8a9202b2033c2ed068a0bb4033863103731b241a5813517d5019e195831305da3f2c2ce85af0b4e0d2c13b806703f606e416b909710560bd40d08c5318b60b8c62442f596f22dac1718b7083f70cac176834b04ee06e430d831306560cdc2ce85af0b4e17bc176834b04ee019c3458fcb03f60c5c17a8b5b0f9629f218bcb690342311a0fdc06704da17d437d832f009a004c16b867302ca1e54455842f248d019e7e581fb00ce023c37d836480cf284c502806714b90bd62d387870c36167417a8273062e30843cd84f70f310bd630d87f12242424c419879b2192214a171c4e109d10b5e17f81b884e3405c81482711d6506e6136838f05ae2e9c5a381b90c022e2458b80b30aaa13940fa872f24663a6a0dcc38f05ae07ec7e58bbb174e13840dc8b4717020b8c28f86a30bde237431a8baf09d2209c3be91cd17110b8e1718ba720c23f4c29e91bf22c241743ea859f22b22e4a171cba709fa2e2216bc38f03f60b5c37d8b4105c647a45c242e3906a20c4416916b062e18c436482ed05e60bd458582e30de22dea16bc61b071e09b40fd8fcb174a2d140dc8399106a20cc4168db1062e18c436482dd05da0bd45898c170526)))) (q (q (q (ReplayFast.packedGroup 6 0x428a099c5490eaa18c40e181c1012a14543e18c1904460a72091cfcb02ca072401484d906fd043e7e58095213614542758c3b17c6055426c81230fb61d2408781b30a9206b455580b1156a312c0c98bba821f3f2c28a8c3b012a426c5f184d9008203240d48c4b11d5032624c8556812b3f2c12b851509d602541788c3b186e2bac30c868f0dee20d441680c90c621674087917b0c3e113c619410f9f9613ac28a809505e230ec5758257186e1a3c06486310b3a186437b88350efa22ac0598041179e0ec4203837109323f2c12b8c370aae103c16b8c2f0cde17cc8af856881933f2c20484190eba0ec45e740959f9613ac0aa80c9181608945808499012a048c5f1872722f6507c0d9861f0b3a06b462d84230e8902563eb87db0efa1d242488095035903267e5825709d603246038ae10d1e48ac41a8831105a44ec0918bc122f6507c30f859d180a09cc5a940c99f961264a10815504ae010427583b5019218fc346868f097e2bf43eb80b323d61df48f640c99f960ed424c942102aa095c27586f70fa6032441a88310c7222ac89d812315b2106430090e1283e1d541f38af90b3a0d749c58a670abe2b52082d3312626155a064d3110eba02560d984090aad01068f1804080a7138c8bd803380661be45e8404188da145402982f1008202c419e8557027a03b422581c3012a18c44f1847f0166212457440959f9602c4059863115d60674024404188da14540208549012a2424998832080830414029847908da145422a85230aae043c0208be903123932020c51508da148c22a8479021e05ac23a802b02661134076868b005a070c5f48041248a260444786b105f1010673f8e771cf23a04020838b01aa03220b5c16b031a091c6e089091d05091e92293131bf505ae76993131cbd043e0bd817702d6043c6ec92451cbd05ae3bb92451cba0354728410f82ee05ec08781891b71043e7e5817702fa491472e8e551ca2396c1ca80410682394c358813904322d5c98184e312e9041623c846d08aa148c087814f005223b40828eb51cc23af4015816b02ea04cc1c582471d4e152475c8e9f068203540648ea2820b043c0a7805305e211e4236851508aa04142a48094820b053c01488ed0a46155c82a83f5020a41c2087c4790a2a043c7ce890901ea46cc2be410f88da043c19e855717d23e7a19ec51508da152419e8095812a084219ec5490a2a24243c741a9a66200a2087c05305e210241fa83f308da155c0d98053021e1454275833d06c21be4336863105ae06a42ce8c310e8a1d042f888ab22d645142b586e90fd60d740ea8313153a098c37a43619f9606cc61d81a90e9220e485e8b60867b11b42ab81b300a6043c28a84eb067a06a43a48839187242f45af433d88da11d40df42f19f9614545fb8bf90df2095c5fa41059e2e40b41c580c7005605d40999049068240e4064c6b10209014e029846d0a2a0bc42368475089a1a2c029924508f20cf44768515121211542918549005a05547d18e851daa3e7c7c28f7f0272032401582190e310cf67e5851508da11d408784eb09b60cf40d98155089a03b434581ab0e861d246d8883906c60d842df8bbd15ce30121b1cfcb18ba2cfc3498b7886c30ed429987410e9244ec41c84bf0c7e50ea19ec51500a611b4178c557012b112c1f082f080a71e3c2368053005a1a2c8dc405397d211b422a8155111e148c04a84db00a63b4c0c68dfa80a71ac402987cd10061c0217ccfcb07d60ac2178c44b054e007c89992cd04210b267e5811516f1042e3348a8d14ca2a3c53b84f51525025e04b899a80170bc4254810b04f61b2427d800a85670cf44dd4107820e0b2a13dc2b3050109b65198a5d06ee28fa11ec73f0e75074e921808483a313fc27c8a3e837308f48d0408b848a022c8a641a18c3e005c2d59404806302fc1a240158df60be436e83790c6a0be437d83790e520054018852304621b741648b63164e19d40d08c350c3e169c89f87f5280a09ec10041a1866a06842e282dd0b3a304c24d86c880631bfc37d82c91871005613681d306c200541a48345238248cc5d440158db209b429180310c0206e433287f50c5e0d8c0e885b50cfa107400a81ef073106e633e81b90c4a0e141a086bf0a850e1629181ef072506e6318841d082e00540dc403183a61b641368523006219ec2d780370bce27341c29323211e12141ccc51f0e7e09c2018c2f90df60de43948ccf212e20ac1cc84e9166600c45ed43998df613742708a2283a709b41b08c9f0d42074c2ff436186c20de637f86fb0dba148c0338269127a1a2460443618dfe1bec36e8af5063230243af893c847f08fc2f14309816628ba012c309145d001631883a10b22088c0028361004a162a184ca330df20bde7e58a3085e73f2c531415d82b60572175c31f24710ba687f8028849b43fc747421d8a0a1a7c367821d0dbe09320cec631044611fa0bfc19d02fd0aa65f492a90aa10a8e28a919d09320bca0b7c88b02dd09f644d92ca849b0a5c21385c90a9e109c9ed416f82de2afa0d1c1a3034a39c2123c0291d21085634582b30bb507fe016834483d706746ef400980122a920f4c2b5068900260518a7900122a0a0dec27f08e21c2c0e4418b83163f2c5b7418b83161bec5b8418b96ca2dc40c5853f16d9062e7e586f916dd05e624c85208293) (ReplayFast.packedGroup 6 0x2e3c0a9824709b6431c4118c2480b300040d983e7014603240c980590a41064e2a8864d203e135202ccbed03660f9c05180c902ae309430c80590cd210648bd941f274e480c2ab8355248a11143c181f280b3091c378881f210642f45ac400187ce028c1238c25079e188484d866909c60fa460786d900022e3c8ec8c4b00b2011440e922d262649946228a9680030f9c05181ad184a0f3c5f6909b0cd20fa4607824709c617dc31081530b7a064c5a18a970456180c00090f91ee906b661283cf17da0f9c051909b0cd20fa460786d9048e138c2fb862107da2e3c0a985bd032606b45a18a97016208ac331840d0e0e0a0c956822308ca22fa1f6cc4b22da4cc49898552835b091c27183e70146054c0c981ad152e1d041e886d3150d0fa612384e302aa0a3c86386d3104647645c743cf984a2b941e78bed05920fa4126864c87d348cca0743cf984a2b945f6852124722e3c1e7804487cf091c37d8c2487a3104c0e081b3066e2fb4612837b07a24dfc57243d19476091c1758b8f1f820f3e0a78af3262102862d180a08797127c9b5878e8793136c5a442e98e1a4eca164cae501662fb2131c0ad011d06161748eb082f318843018237155602142b240d58e4a0bcc9078a128143187c2fe8687214e15dc3ac8767282d024e0fa8617012501c6a0a81790e4d00be017806f028601c40e184ac80e302841378071018a1afc1a240a985920612050c071005e05a407081430baa193a038c02f01c229ea030cf610a2e3d6a017cadb094a2b6c222854b00c20fa401784410a8e1d542638501101e288c23581ba80c32b6c222854b0c62098c030923701421bd2017c02f0f460d14016803f894602fa017c0a90882050c3d18993276e148c2a380d309920f241e581cd088a128c2528017041201041438f871f423e047948f9b007e04ac06a802f00e10f2e9db87a30a8e034c0c087a30a8e034c4fe43c98f46151c06980298052285a15ec9e304fd02a615e802c814348dc06e8143014202a20d3c02d0069037e0d380de878f260486a92d6807700ec44b414d875a053400b4199965a1be40cc43a987521ff47c640b79f9602da15dcfcb05750dae7e5836a87673f2c49e43a39f9634d21d0cfcb27290a467e5829085833f2c16042af9f960aba1cecfcb0f5502d67e580b4862b3f2c18a43879f960e1a180cfcb06010e667e5863486ff3f2c1bf43959f962682134cfcb04d10e4e7e58ad4870b3f2c5f743799f962bd21bbcfcb0dd50d8e7e58ad683af3f2c0eb43619f9616ca19fcfcb12350cf67e5899686473f2c9ee42d39f960b4a190cfcb118d0bc67e5862885c33f2c25542b19f960ac203dcfcb00f50a867e5937c853b3f2c43642679f962aea125cfcb14bd091e7e58c22844b3f2c58942219f962912105cfcb138507ae7e58a0283bf3f2c51e41c79f9628420decfcb14b506ee7e58a2083533f2c438419d9f9630420cccfcb165506567e58ac483233f2c5ba418d9f962ff20c2cfcb184d05ae7e58ab482cf3f2c19f41499f962c1a0a2cfcb167d05067e58a7282673f2c59b412d9f962d3a087cfcb154504367e58a5481cb233c072819903d503966f781951bfd01160228245041645341de83bf01af0a8400c40479ea63d54086804701ca043c0fb92e31bca218c0c880d6821f3d547a9804701ca04340b2810f215603bc1958322821f3d4c7628863031e4c2c1968f48808f3d547a9810d021e011c047410f8a4e14947a789931ea1025628782e11465011e0238f550a9a126428087552169011e0868f551326011c04a8bcd11261004280410d9eaa047c798819f1cde4cc404e8f531e62061c7aa852b02cd039e998855281cb0604791924502f63792023cf531eaa3d442968047011e039404e81871e6103967a9861515b6379406c8191032e035e7a480d381de42ac195860a808f3d4c7a8855101a60504073804681a73f2c7aa81811e464b2c92284b11bca05ec52286e501ca0d047a386b1148622dc14340479eaa39bc0cf8f31032e034c85580ef0c16011c8cc40d3832e224c7aa854d10c602562258bcd074604c428040758296077a020cfcb10c2233437c810c80673c6c0bd8de0804f14542758041012a009c12b8075021e035c26d86e509c600cc1788bd1036615242a381c1038610b4300941f22f648e45fd8389038e4dbc5ce9199264601242af840f01a61132087caed15c62bfc26d81490cda0ba43ec93ad142e20a42a481650fd61d5453482670abe2eca03ac515012a009c12b86f9021e2ba456f81490fb220dc03a410f812a1be4013804108aa148c06b84db09c600cc17885490a8e48cc059930d1d5a3a74737812d0495035e28a802700820ba444593ad142e152499e91510c61032619580d680eb2bfc8f48ac28067095c04a851509c61264393803280a7423c9198556804f009c28a809504ae188402980750382070c0de4075a62600a2013c0410a2a095c310802702ca05ac04a851500a7136c0294027989611bc8ec924506960f24a128075044243540138210812b010428a8257012a426c08780c90842063436d8c4b048204cc9988771069645340a28184831b3f2c0b2837f124e13640d481ba8193043c064416b805206ea099cc4b024749143c7410f9f96043c04a909b04ae14542758549155604cc09182f1186e2e6c54d86190d1e)) (q (ReplayFast.packedGroup 6 0xbc06881c30a8e152c004813b012a18c403a936913b2050613887248277121c02e8045048a14044b482d703d9025e2a586310a8e00bc04b813b112600bc2a580790eaa0b5c1f587e282771da40228286812f03440e19309248a011414392350a8e27f201fc345001300240e1803f034d024604881d880132fac3188229029a052c35f83ad0eaa45bc03b82b501b207241ca834127820aec016919904d204d419e80a30012025c717413585221a241574133874a0f4c1e68de88227070426f8630821305040a48267121a04ca07ec2ed005903c63458557231e0b5c93e8560814b1d5486b80a481ab0d140d3834881a30cb411d40c1901a26940ee4081a16a0a1a02fc05f1ea5019627c915880af00542ba404f834a3e5200cc935034603f200ac05705e60054530866d08aa1a440c980191466013c3928065148e109c1da8a051466187411882f30daa0a5c040861f227e45ec52b84bd10010206519861d14ba09b4465406581820064032810900b9019602787250326015c0608019146602cc22a80950c3a08c429182f30492483c3ca87970ed61df43a3827904ea08340328081029e4b5a040c0b310fe06c406881130e9d01961d793c50ea9013e02b80c1003228cc301801514c20bcc22a862121361c1c5558a230b3a10241d8809504aa297489f838914ae0704502813b022a019402e86930db21e14455819a8033015c00a8a6105ea0bca00ac53f00ae0bcc0c98015148e0874160401580ae281436c8115003200541a540198d3e064c14b805705e6030416e82ed05b201743c090930ef2035415581d502f1005608a805708aa48d400a82ed06820e647a44015803214fc8df916108aa005406e899d0436020428f84ce802b115491a81150326023c02b82f3018209247a38f431e46379400a8159141100660d9811503261a7c14b853f011e015c060814f26f60f6c0c187430e8236c4849911505b20bf488981f105ba0c4c1cc87250032006c044808301e2013a032c05705e6064c10e8a4680af03043018697032604d404782c107661bec02b806502c6088455582370c420fec39b93e2826b14440c98697026a017408183130e121c9484d81d6826b0304084c3370205006600c8109058d040e1a280350691030609a82f3138a064c11783a310ee115436a8a05052e1a7c0ae83b314c2023c04a811523ae087423e87950f261e5c523831703e222ac4168db10f821d1c217927d14461a4c16c8a3300ba1abc358868b1032117c2308a5d0c860dc41b9913f0c3e16646408a570fc610a42d485ab07fe040c8c78147002e06bc060881a82bb064c09a8a05052e271411783a302ba0bec3ca8793105a36c434f829705e6045410e82d9148e0b742c28d4f146617ec52e415d832604d45028297138a08bc1d182f3011e00543928ab314ae19cc1008051811e0bcc269807b00a104d60c98135011e0cbc37d84f707660a740d4820b001e06dc35082c1156606f408685bf0ada20c402e909305da1774987413582d204d40ae4169832605a420c80250c3202d437c84691382287c0e3879523ae28020e3c3b10326270411786d519024e242ac8a59227e294a0b4c19302d2009405a86190d2e1b5437c84691382287c11781c7106a12320e3c3b119024e242ac81ad94b2350452941698daa426c39285970c3605a437c89c1145e0c742fc8b25106a20c43be882d27720ed452186d92752480c5fd83dd0c3e101452c4169a1361c9417b8b25106244ec84988bd062d0576318800f04ee1adc2ab40658d42003e0d6826f032601940db800f0aea17bc0ae86031556198c0bc8b1706ae0b3c1eb415d835a01940db8193001e15d42f7805d1566043410581672659003e179808f09ee003c02e81690b3a169c0de85bf106a20b440c82f6801f2acc08682f304de0a940ae82210bfe19f4007820b0e0e0b0c0bc41b785e607ac34c81638e4a019c02e808f032613fc3848313062a0d241a28939047101960d6808f0326019400a872480cb01942ba81ad0bde2acc310808f04de01a42ce85b50b4e058c555866302f20d5c16780db2851058e0c9805d052a1bec1118a5680cb06b40478193036e21dc0e38a570be219cc00a87250c4207e402e839902c650143fa89c5144601ec03286e882c7064c0d681b7038e295c339808f002a1c940fc8621140a0a5c2ce85b50b4e088c3018aab1a0a0c2c0b14223873201744e28167262e106a0fcc08f23ca05a40fc8223138a0f6426e84d300a1088e4048993155507e62d38a5d0b3a209c41688191465071e50281930cf62acc2d7913f0e4a1b0c0b48a5d05ba0e6419a41b785c606b6252825e833705e49a987068327066c0c9853f011d06ae25283908337283c0e386f91425064e50986fb038d06164de820b09ae0aca0c1c11509f206aa02ccfb11e76066c74b4001947600041bd8c2480030f9c051824700020c94193815707a22a5a000c3e70146091c00081b300b22e3c0d68c0f0db22fb461281830b7a0614310909b0cd217dc5a1822b045e2a5c1e886630c062aac0c984c3010a07e20c2c2c90309060e12381b307ce028c5f6927d171e06dc4ae895909c61b8c0c186690c0210648bd909b283e4e9c9018d6d06da10fc30f8ae5059216749228c5506ba0e9c1ed8339183a029472d8c1f109e394493a867710ca0dd42ae41ad80b2) (ReplayFast.packedGroup 6 0x1d421c917b13dd031e2458101018e260c5a8868b04c5031e28d848b020245940ed853b01da18ac13140c5908e3b7a060c0df1cde067c798409180d6048406c802f142a038407987b8811b0344973408797d242448d94085860e4914584405f9b06255201cc3b1031900c619b832d001900b60068337005a24e41a2402d801a0cdc8b0802d01c200c2016c00d066e221495b40198c060cdc304834508a610544a28556802b05241b08095021d004621781f7112627bc2a6400d8072021400280192156059400a808d00be00e40428005003242ac00a83db02ca4c4c006854d010e4dec0b28011077213144f7401182ca060c3418090801b005400c816507b600e4855808502ce017c989807f004e0f542a484c109d6070c8a1814f039600345d6831a801b18c48a881c303820044301800d034100462ce8005062600b40d986a70bb619ac14582d7256e1844225835d018203140a2839d17e20dac0088443070d031637180c50aaa031c2b487e521061eec4298273168d031e0c58bab07762c32062c2eb05fe1e5484b88ab107215a44298c02818312841c9896f0622230a02fc039010a059c00a802d00324dec1ed816501824c4c062808700bd03160e18549004e0f5495b86310392044c30f9275018707cc0b740c18072021400280192156059400a808da2c2260c02a8130810f0f5407a843502210216046803880ff260c076802e807300e41a4404fa2620d2a01cc03900320cec00a40398032491419c8c55002a00e448193ac8073006492283392766059c12e8c55049225e476f8e8f018e202c00180591e62084c0938faa8033006401c816b009d00e600a80390db2071a01cc04f0072059c12d8261002a01fc04285df018101fe043804f0072059c12d8261002a015403f826f0a3e0214312806880ff00e400a80550032147c026849b0a85013e00c80150422006494a807f009e13ac08f407f80324a5410f404f8032005402786d9038e0502027c019002a013c0948946809f00e40b3804f00fe021a060d2d7038d021e00a8081804e074a027c0150032084402a804f0c6202042a1804c81031adc062407fa11e345c331404f81b616249794039803206bc00a8881113e4a5492280c08033074400c80d9009e04f401c81c4809f00640e8804f007301d42a68419083e48cc970801f0036496c01c404f803203640e880150f4601f49658bcd248a020200cc1d1035e00540278993005e01d40028d9b237e45843d1821b150a1d5494a916f05e20062027c1d1009e021c2a6807f0196106420f80c3237a008c92a40cb80fe021c0ec81bf03a200540168019179a153420c80ca80ff0744043854d03b206fc00a802d252a006420c807f01970ac414380410195021e02781d9037e074400a8087252a2b6c00c80e105c21d548b74087a2c246fc22680790d0e021c2cf87df019d021e8b091bf04ca20fc3008603246e1da2027c1d9037e074400a86510cbe19643d4804f237e45848dc80790e0a0064170836d019e1f7c1f28264809f196432f86510f5207640df81d1002a00b40d7854d009e46e403c843108661c1404380cf83021da2043c0e1259a0f840dc8087056249fc91b80cf07c60a1c12e8a9e809f0104742804f1f4d07660e892ca837f00540168345000a07440cb8015005a4c7c94a81be83a300540e881d7804e15240e9c75525ae14820e8c015015a00b445b851e835f00540d788d8838f14740138520835f00b42ee416ba48a0cc2094d295023d02360ff8015801e05ac0d787ff002a085c0474015832601740d783190cea003c14a801500ae056c24c81c70e4a3c143c990970ef620ac41c863b011a074428591630df204a451741d194461c9c51981b311f5071e0c9815b00ba06bc18c8675001e441484b882b011a06dc37c909b143d06de84d8a22835f05ac0b2800f0326017414a82a10442092c179850b0d1e229c3928ced035e023c081881d02cd06be37e82f283530a8c02b416b80ae0a8c04783b3001f015c351800e815302a4894816a8097227c108804b04c2074a0d1c2dd0b19066e3f4926522e902362fb85ba8073112c29d8621237a0dbc2fe80390486023201cc42f00720f0411f4195a5c21ce206bc29f01ad0636289875c82634d2c0984183887a131a0bcc6d50f5905b619580b8829b08a40a641698a0e07820b1c5c305e5057626984db011d05660ef811503d5052e0008a4321d2287a0a2c14506c608920a4c3611549051e6158f0b02ea3e520a0cd1f19f205b4642413b8ca60d2c14081ef005d04ce02a82ba812b1be41814005805e01d4004814b0936305c0e291bf01b204ec0e482bb072a0154002827104d202542218132800b18c410280050b1e4ac209dc14b005e01d460b81c501b207248df849b08da0e5409d827102961d9209dc075005e052c60b846d0eaa20fc5f484ca82670abc5ff409589fe144c05186f9031901860998060805f00bc02b813b0db601d40a581c501b246fc60b8141085e051c14f8094828f00bc03a808f0296071406c8057237e096428f827f0e4a0744138414180ae14642808c1904b209fc0a0413b80ea0afa017c0750a3e00ba04bcac70df6065204ac56f0c6100be03a823d029601d40e280dd005e2d2a040c4b90ed101d603a85470a961d5485a81650932015c252808100823e5a03ac499012e))) (q (q (ReplayFast.packedGroup 6 0xa8c12b85c680a31bec012c061057601a40288a5d00c2298489f8a570112271401280c900ba0c040b188250ef6018c502402580a229740448069004a291c0068193074201cc3ad93bf0e49022630f86030062023495b840d05de003420a8465069901a60288a5d0c3e0094523815d09ae45ec511405180c229843368025148e01440ae84d7144606dca0f841922f61c942ce875526de435c1ae8a570be215a43f287bb0111014603082bb00d227140288a5700c215fc626843b00ba01cc3928a330c2e01a44e2805114ae01842ad8a61004a291c1da84d10fe202269a18a0480e70184530866d004a291c0db91d903260e849cd875b051d014603489c50ab6009452385fd00a200340b1882714660ed4186846f0e4901460648069138a17e40308a610cda00945238193045e01441ec40698062023400681e500c202340c9800d0afe29843368025148e1b3c52b8c4d0be201cc0f18069057618c420f8465003101ce0188603270a1c94502817927ce0a5c25a80aa80d302340c9860303aa089c9a785b90fca0aec1d59173011228343924061804a291c00782d500ba02940348a5d00c216742d785b714ae10ec54489c480d3009452380a5140a003c16a805d05262c5c89f860314ae27140d184b680c3509c0128a47014a281400782d500ba0a4c33a826f0d3a018439286630926058c0478069046628fa030ca0503ea00945238a3311fa01a451f4051904e1e9c5194025804a1b6407d8025006b0a8c15d4025804a015c0468a3f095e0c5c502807306a1009602b808d00a200444e28a3f095e10bc18b93bd1446281403981150126175c96b8025007218c403081c1006a070c03b89e3057a0e3a049c46f14661c9430e822d140a024c52e80a114ae03241ac805c814b14fc0ae40998db203ea044c4eb00221d6a036c34b0aae248c318814d014a1efa01cc0250aae18c41d6849900ae02341a5814d014a4d6c071808900da0652012c53f0832030405780bb017a4cc42a285490812148c275834b02da312c16e8d83226204dc392805d011a053c012861d016600e412680990e961c843ee80c7080612441d884e7076e287a063c7af0f6a1df43bd8749106a06c42e08a61140a19c40e7937280731b9418081bb0b4a00e2060d3310a920d2c89893ac817b02f405780bb02da017a05ed3310a9202f415182e9069502f6899854508320a9c29040bb83520592057c54906921524018936b01172b2c3c74087811a4c22036c0c9041e0f1c96b806d084204141a58d57112901de06c83c6802301dc03a801b010e00442a6816d2155021e006868b04f901de151807701ce006a03bc02300364ad42a8404186ca150c06380c4807f0c841e4812c802f16ac2d48016804703044d74021800a00fa00dc021032e022c441808b00ee008403a801f003600341c68287247a453200dc08b003e006c91991d90eb621840aa81530a262e0a010c0db0042243c03b91e3011609dc0e1801b003e069472b8023008205cc0ba89d31b7e3a9401880ae804301dc045827700ea006c00f81a5001a069c8b680d1010e3abc75085e10d6245ec1588eb0803f008400f91e300363c340bb9062804301dc00f801b0116008c06880208047064c02b815b0546088452386f904ee290a010c01f011604f404382410e4a09c45fd870301c21c2a00fc021003602ec0cb92451c7a01dc00f808b0a463d5481480eb019a070401a903704321ac40118f0d110607340c9800f02b6290a011c0d909660544828905707360d4c01187170179008e1a9923325e603a41ef86230509008600d8197248a38f40bd88f6803f01dc045807520c1006e7cb801b032e4b2c03b808b00ea1534143842d09025044979801f2639006e045801b001a01dc8d980f901ee008c8f180ca8037022c05d91e3121e1a2c06d8077038201d491a91b30d82006c07b83ef059a1a94010834100620b2c96f90d104a63e4c7cb8f7d1ef63e0c7c78e7d1bf204e410683fd07160ab2010d1b3004206d401a926704fe094c1c991c50941036e0c4808a81a348cc12080868177364405d86db001a1b6403b8ced050e47dc02040bb8db21d6c6c8408b91ea0cc404591e3023d022e045917d00ed022e045800d071a047ca03914c811701dc2a8868b08e64914108808b00ae3f04457818501ca217c128832b0751022e03b84cb1a2e154a03bc077066203440458077005e478c922883f128d022e04580770a52023a045c0db001a00bc04580ba81b701dc19880db005e0474a03922481b701dc068813f057620fc1444077805e46fc8b0813d0b3e01dc06d811b01ee0c3a06dc077005e46fc8b0859f000a0d0419483050ca610e203bc0d1005e022c09e828d237e4584006883f00ee478c090811b004203dc92e820304fe09c43b4872481171b6c32f800d0baa022c48986db01a2491441f814119f2023c0c988610df60a8203ec2f11b1d00be017800d023e01f432f85d501171a2c60b8993153101f603e811f032e0d1406c93fa80fb047c01780d1000a065c05880d900fa491404580db017a180417882e4817b45cc05e40db979a015a045c11f02be065a017c02f023e065c06c807d0f4603fc60d923d011500be1ad80d1023e065c017807d22ca23dc22582d106d20bc2068c4cb0eaa345c1dc8541182e0cc2067c12f024e3cc2065d14d0bc2) (ReplayFast.packedGroup 6 0x601280010c2a00940a1801b06ce0202012d1e30002009401b91b1043d00de29f808d00320032012c02500360a6c13780fa8003000400d801f068e006a00fd3a9038d000600d8001003e00dc17092d70a3e0efc1de803911020a6c15c888d01ae003201cc001006e1f441704037a3c600a2000c53f23c600a400d81d7000100ce6f5817b1e49000600d802723c600cc01780370aae159c20f84210002021408b942725ad0006013802f000204543588b4d09c6064201bc5451501000601380010d62159c2a28a7e806b02e40034033806605c40c38dde805f00fc08a866909b2138c0ce402d9856051c0be818f1d9d00ae108804b0e61009628f801a8047000c0064021808a003200bc01b0022059200ac0310006059a003c269000e028c19f8323009a0b4c18f83970cda059484b882b002e266c1dc81f702660a6c1a2916f27f5001e134800d000e1804157813509fa0e143109423083a105c05f834b068a46fc60b8adb0b3e01545538065005e1f141bb82e70d4a0462003c29104d2001c2128015006200b41a4401f8db201f200bc07b23cd001e1bf80950dd9000e0228017003e000c560805f00fd000e60c80452266005c00f800f01fa000c8b08be90db60084560834500be1b24140803101362dcc446867d0c9614640f390291eaa40dc78690611c7a3ff482b80cd0716001a00fc00f0006005c57b8045069644c46c192e70246003c01183cb122e010200bc003008a005c00f832b068644c40158025004500ae8ec90fe804b0a6c007401f802e0d2400b834b0006003c02a801f248a011400b808d22624af4a12809d0fde44e400a817f078a066c474401f802e000c022801f001e0154021401f8692005e010804517d2000c00b832b068242ac8b09313001e02b40928269009e0b7c051806506ee306c2168482802f000c03183448007000c8d2803101a9000e01c8045001e0cac001806b038635e43c7935b283e4d6c0e1806f06965094928826a80070cac022800f26120cec0229309008e00949d48045008e000c89c93092156069c00780af00ea18c401280271b3e218c01e81c10366148c0a7807f00f21acc4f180490ede005c104886f01862f9c095801f09c6042c4be879f17e61be445a8b86803f0e1c05b80a9073a042416f836a8007011c022800f015e000c0e081c3006e4da43188c19003d000e02291d9006a011c00780271b3e02bc01882410a4601440358d79038e1e3c02d93bd248a08d41e193ad10ea03149d988bb16fe240c01580cf21b601640018e8f0ec2084c01d4051808a00d400791d900624c2419d4047808a011c02882a90045014602380e70089011e0228be9001e01d4008803904ee1534195809b01a61aac0234045801e006c02281c6809f055c1bc8198808f07ec00882871695010e02780228073032406a4037808a4c4c6254035a3b20352012c1c7001d007e00b8a8a801f011c007801f05e60094125868f05ee00dc0088035029e00e40d9931326220cca01ac047003e00d40ef82f3004a092c34782f70a26186437b88331b62003c021832b03d623bc02e4035804a00d402340378576009600f82f3006e043402881df0a221a5c007802504160b5402e81eb02b20a4c17b8b25106a20cc4558db1152a0b6c16c859d03e20b7464f86c91a9e147c0de91c307061602028c099008d00de023800f004a00dc2d7867b00a21b1c14c829f14362a42028c01f05e6077c028808f0bce011c17b91670a3e2c941628835037a1df440a81f7037501462d78492808f007c028824b0a7e007c029851b003605646cf804680a7007c028824b001e147409f40518d520aec00f822105ee0ed4179868f0da20094105943b106a20c43be913b00a2014c392849120ee1024086849905ae155a029c01f05e6088417b868f287620d445583b50a16014a028c01f04420bdc1da82f30a16077c29080511081014e007801f05e6009410591d9189611bc02e80b10bfa1ecc086840914e9003e00f800e804b007c046800f801e02d200fc025003e0b8a028c14f0035007e029802500a2015c034827700ea01842fc86f91486148400f406980a6015c081832b00ba19d4189802500d21c9484d834b03561be4029802500a2140c0a54069804a014c02885030c360d2c0d583810dee1be44188001148644ec5878071143d018e15a93fb23325092028c02505c614fc00884eb00a2014c01286f9145e01a4a0f859d00c60002034ca2f002213ac0298057143e0ec40348725189601dc01c85ce80d3009430c8053070217e4367922b045a204c0c688352712156420481ac80c7014c0128381213645ec392861f24562af452c4051804a0144031853f069d018e029808d00ad01860298057004a02341a74053804a018c007809500c6064c0078061095e009424c875b02ca056c034872500a6123c03982b70462056c1da85090dce326a039c0251d0a1be41844069804a064c0ad800f095e426c5788f9480c7009437d808f04ae023437c89c100c212bc51780630e4a18848ec846f1896426c2fe91b1013e0ac4127406380c20ed401286190df6023c12b808d0df227042fc850b095e1b3c0b482b122f6438430f8a5314b2156434a8812803f02344e08a2f0a1612bc00f85510a9a224c989930b083213bc62582f902d21c92028c051011d01860128051011e)) (q (ReplayFast.packedGroup 4 0x4c4c00a806723ea47bc13d86c9047a07f440b851f0b5e20841658aa7012e004a00ac00102ca00c498593a9000d0026000800900624c2c00a40098002002404180158002130c006800700ea15241f580f0801300049bd84c1001a1a2c0b080ef058e0024226400b801a002c012834a80170004005800318aa022c1a4400b801600041a580c90f1e06aca1280868017000400b80af0c620df40008017015e0594260802726f6450c006868b0032002c1cf801f06960854353913f0851002e00091b100d900060058001006200b2005c015003a000400582770421002e00d8347003a00ac001800d05da17bc1a580910016071200ac021003a09bc015801b002a46c43458206802b48dc06e80a7002a115c28f401d806a00ac0118341000a00548cc801d000e00040e0801b06ce009c3aa9235111e0fac01492d705f200bc3588032803b00d4015801b00aa1524015863125be007491b80150682000416b88210036071c1658667214900d601a91b1007200dc2ab855306be087a01bc037005500e601a802b08ce106401bc055003500d600082108057000401640238042008c663802a804700ac00085e1004607a4176870325aa04ec083402b8056006c02a80ad006a2fea015c02b0bc2176487c801a805717842f4800100562fea012c2ed000d) (q (ReplayFast.packedGroup 1 0x592002c00102ca0014003c0090022001a002c013000a0d04000816526f61b242d787e312d9004e0008031261600141a0816507b62fa400693a9237e) (ReplayFast.packedGroup 0 0x3c001800b001a00148e78001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30379 : (runProg 6 (evenMask 217) (s30379,get4 s30379 0) p30379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h31 h64 h78 h79 h88 h91 h95 h96 h103 h106 h110 h120 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30379 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3808,Z7543,(R u1 Z12 1)⟩,⟨Z966,(R (R Z4810 u78 78) u91 91),Z966,Z966⟩,⟨Z1998,(R Z5741 u103 103),Z1998,Z1998⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6782,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4130 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5107,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2237,(R Z6016 u110 110),Z2237,Z2237⟩,⟨(R u121 Z2977 121),Z6926,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z440,(R Z4364 u91 91),Z440,Z440⟩,⟨Z1472,(R Z5312 u127 127),Z1472,Z1472⟩,⟨Z2412,Z6298,Z2412,Z2412⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R (R Z7128 u31 31) u95 95),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨Z664,Z4654,Z664,Z664⟩,⟨Z1815,(R Z5531 u127 127),Z1815,Z1815⟩,⟨Z2623,Z6550,Z2623,Z2623⟩,⟨Z3574,(R Z7340 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R (R (R Z7652 u31 31) u88 88) u95 95),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4847 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u120 Z2076 120),Z5809,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6809 u31 31) u95 95),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z258,Z4190,Z258,Z258⟩,⟨(R u121 Z1280 121),Z5175,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2278,Z6082,Z2278,Z2278⟩,⟨(R u121 Z3027 121),(R (R Z6983 u31 31) u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4484,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1517,Z5387,Z1517,Z1517⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6342,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3373,Z7178,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z716 15),Z4702,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1854 68),Z5567,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2675,Z6646,Z2675,Z2675⟩,⟨Z3633,Z7385,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3982 u78 78),(R (R Z7735 u31 31) u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4876 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2166 106),Z5841,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2922 57),Z6856,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,Z4244,Z334,Z334⟩,⟨Z1331,(R Z5216 u91 91),Z1331,Z1331⟩,⟨Z2334,Z6182,Z2334,Z2334⟩,⟨(R Z3099 u128 128),Z7038,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4542 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1644 96),(R Z5424 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u64 Z2473 64),(R Z6404 u88 88),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3462,Z7224,Z3462,Z3462⟩⟩,⟨⟨(R u96 Z803 96),(R Z4765 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1919 u103 103),(R Z5661 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2725 53),Z6726,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3719,(R Z7440 u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4024 u78 78),(R (R Z7788 u31 31) u95 95),(R u68 Z163 68)⟩,⟨Z1122,(R (R Z4902 u78 78) u127 127),Z1122,Z1122⟩,⟨Z2214,Z5958,Z2214,Z2214⟩,⟨(R u121 Z2941 121),(R Z6897 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4304,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1403,(R Z5266 u103 103),Z1403,Z1403⟩,⟨Z2364,Z6238,Z2364,Z2364⟩,⟨(R u64 Z3171 64),Z7075,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4614,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1724,(R Z5486 u91 91),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6460 u31 31) u88 88) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,(R Z7279 u110 110),Z3530,Z3530⟩⟩,⟨⟨Z895,(R (R Z4784 u78 78) u91 91),Z895,Z895⟩,⟨Z1963,(R Z5706 u127 127),Z1963,Z1963⟩,⟨(R u117 Z2745 117),Z6749,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3756,Z7480,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R (R (R Z7569 u31 31) u88 88) u95 95),(R u1 Z18 1)⟩,⟨Z970,(R (R Z4815 u78 78) u103 103),Z970,Z970⟩,⟨Z2030,(R (R Z5751 u103 103) u127 127),Z2030,Z2030⟩,⟨(R u117 Z2786 117),Z6788,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4154,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),Z5113,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2241,Z6034,Z2241,Z2241⟩,⟨(R u121 Z2981 121),Z6933,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4394,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1495 u95 95),(R (R Z5326 u91 91) u127 127),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u15 Z2416 15),Z6310,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3331,(R (R Z7140 u31 31) u95 95),Z3331,Z3331⟩⟩,⟨⟨Z668,Z4666,Z668,Z668⟩,⟨(R u4 Z1825 4),(R (R Z5541 u103 103) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,(R (R Z6576 u31 31) u95 95),Z2645,Z2645⟩,⟨Z3585,(R (R Z7353 u31 31) u95 95),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R (R (R Z7657 u31 31) u88 88) u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4852 u78 78) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2100 57),Z5820,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u120 Z2906 120) u128 128),(R (R Z6830 u31 31) u95 95),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z4206,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1305,Z5181,Z1305,Z1305⟩,⟨(R u106 Z2284 106),Z6094,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3052,(R (R Z7001 u31 31) u95 95),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z551 4),Z4494,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1526 u32 32),Z5400,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u64 Z2457 64),Z6362,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3380,Z7185,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z727 15),Z4722,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u68 Z1862 68),Z5572,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2698 120),Z6666,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3641,(R Z7393 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3990 u78 78) u91 91),(R Z7755 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R Z4883 u78 78),Z1076,Z1076⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5846 u127 127),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2929 57),(R Z6874 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4252 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1337,Z5228,Z1337,Z1337⟩,⟨(R Z2344 u110 110),Z6190,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3103 u128 128),Z7053,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4547 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z5446 u91 91),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2489,(R (R Z6414 u31 31) u95 95),Z2489,Z2489⟩,⟨Z3467,(R (R Z7248 u31 31) u95 95),Z3467,Z3467⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4769 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,(R Z5679 u127 127),Z1931,Z1931⟩,⟨(R u53 Z2731 53),Z6733,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3727,(R (R Z7453 u31 31) u95 95),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4038 u78 78),Z7805,(R u68 Z167 68)⟩,⟨Z1127,(R Z5072 u127 127),Z1127,Z1127⟩,⟨Z2220,Z5972,Z2220,Z2220⟩,⟨(R u121 Z2945 121),Z6904,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1431 96),Z5289,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2374 u42 42),Z6253,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3183,Z7079,Z3183,Z3183⟩⟩,⟨⟨(R Z650 u78 78),Z4622,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u106 Z1743 106),(R Z5492 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2581,(R Z6476 u88 88),Z2581,Z2581⟩,⟨Z3539,(R Z7295 u88 88),Z3539,Z3539⟩⟩,⟨⟨Z913,(R Z4790 u78 78),Z913,Z913⟩,⟨(R Z1972 u110 110),(R Z5719 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2750 117),Z6758,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3780,Z7494,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R (R Z7597 u31 31) u95 95),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z4824 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2055 u56 56),Z5794,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2806,Z6795,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z219 65),Z4166,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,Z5136,Z1235,Z1235⟩,⟨(R Z2265 u42 42),Z6044,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3002 57),(R Z6942 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4404,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1499 u95 95),Z5337,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u15 Z2420 15),Z6322,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3341,Z7145,Z3341,Z3341⟩⟩,⟨⟨Z672,Z4674,Z672,Z672⟩,⟨(R u4 Z1833 4),Z5557,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R (R Z6592 u31 31) u95 95),Z2649,Z2649⟩,⟨Z3591,(R (R Z7364 u31 31) u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R (R Z7688 u31 31) u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4857 u78 78) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5827 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R Z6844 u110 110),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨Z281,Z4222,Z281,Z281⟩,⟨Z1313,Z5190,Z1313,Z1313⟩,⟨Z2299,Z6118,Z2299,Z2299⟩,⟨(R u64 Z3071 64),(R (R (R Z7005 u31 31) u95 95) u110 110),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4506,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1531,Z5406,Z1531,Z1531⟩,⟨Z2465,Z6374,Z2465,Z2465⟩,⟨Z3413,(R (R Z7193 u31 31) u95 95),Z3413,Z3413⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4730 u127 127),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u53 Z1874 53),Z5578,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2704 120),Z6680,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3684,(R (R Z7402 u31 31) u95 95),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4004 u78 78),(R (R Z7773 u31 31) u95 95),(R u4 Z155 4)⟩,⟨Z1090,(R (R Z4888 u78 78) u127 127),Z1090,Z1090⟩,⟨(R (R u106 Z2187 106) u110 110),Z5855,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2933 121),(R Z6889 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4278,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1344,(R Z5234 u127 127),Z1344,Z1344⟩,⟨Z2350,Z6210,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7062,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z600 15),Z4592,(R u15 Z600 15),(R u15 Z600 15)⟩,⟨(R u1 Z1663 1),(R (R Z5453 u91 91) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6426,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3491,(R (R Z7260 u31 31) u95 95),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z849 65),(R Z4775 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1939,(R Z5686 u127 127),Z1939,Z1939⟩,⟨(R u117 Z2737 117),Z6738,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3733,(R (R (R Z7457 u31 31) u95 95) u110 110),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4043 u78 78),(R Z7833 u110 110),(R u68 Z171 68)⟩,⟨Z1135,Z5085,Z1135,Z1135⟩,⟨Z2224,Z5986,Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R Z6913 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4338 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1436,Z5295,Z1436,Z1436⟩,⟨Z2404,Z6270,Z2404,Z2404⟩,⟨(R (R Z3208 u110 110) u128 128),Z7099,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z656,Z4638,Z656,Z656⟩,⟨Z1765,(R (R Z5498 u91 91) u127 127),Z1765,Z1765⟩,⟨Z2601,(R (R Z6498 u31 31) u95 95),Z2601,Z2601⟩,⟨Z3547,Z7301,Z3547,Z3547⟩⟩,⟨⟨Z917,(R Z4794 u78 78),Z917,Z917⟩,⟨Z1982,(R (R Z5724 u103 103) u127 127),Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z6764,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3786,(R Z7518 u110 110),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R (R (R Z7634 u31 31) u88 88) u95 95),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4842 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u120 Z2070 120),Z5800,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u53 Z2820 53),Z6800,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z249,Z4178,Z249,Z249⟩,⟨(R u121 Z1268 121),Z5163,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2269 106),(R (R Z6066 u31 31) u95 95),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3012 57),Z6956,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z523,Z4416,Z523,Z523⟩,⟨Z1507,Z5360,Z1507,Z1507⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6334 u110 110),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3355,(R Z7167 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z709 15),Z4688,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1838 4),Z5563,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2662,(R Z6638 u110 110),Z2662,Z2662⟩,⟨Z3596,(R Z7373 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R Z7719 u110 110),Z88⟩,⟨(R u117 Z1056 117),(R Z4871 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2125 121),(R Z5836 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),(R (R Z6851 u31 31) u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4232,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1320,Z5205,Z1320,Z1320⟩,⟨Z2318,Z6162,Z2318,Z2318⟩,⟨Z3087,(R Z7023 u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z566 4),(R Z4520 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1539 96),(R Z5411 u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2469,(R Z6386 u110 110),Z2469,Z2469⟩,⟨Z3422,Z7205,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z762 15),(R Z4754 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u117 Z1905 117),(R Z5585 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2716,Z6713,Z2716,Z2716⟩,⟨Z3691,(R (R (R Z7425 u31 31) u88 88) u95 95),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4016 u78 78),(R (R Z7782 u31 31) u95 95),(R u68 Z159 68)⟩,⟨Z1107,(R Z4895 u78 78),Z1107,Z1107⟩,⟨Z2196,(R Z5867 u127 127),Z2196,Z2196⟩,⟨(R u121 Z2937 121),Z6893,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4290,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1364 u31 31),Z5256,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2357,Z6224,Z2357,Z2357⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7068,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4609,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u65 Z1700 65),(R Z5478 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6442,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩,⟨⟨Z882,(R Z4779 u78 78),Z882,Z882⟩,⟨Z1951,Z5696,Z1951,Z1951⟩,⟨(R u117 Z2741 117),Z6743,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3739,Z7471,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4048 u78 78) u127 127),Z175,Z175⟩,⟨(R Z1155 u31 31),(R Z5095 u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2233,Z6002,Z2233,Z2233⟩,⟨(R u121 Z2973 121),Z6921,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4348 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨(R u15 Z2408 15),Z6284,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 Z3265 64),(R Z7115 u88 88),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z660,(R Z4646 u127 127),Z660,Z660⟩,⟨Z1799,(R (R Z5508 u91 91) u127 127),Z1799,Z1799⟩,⟨Z2609,Z6524,Z2609,Z2609⟩,⟨Z3564,(R (R Z7311 u31 31) u95 95),Z3564,Z3564⟩⟩,⟨⟨Z940,(R (R Z4799 u78 78) u91 91),Z940,Z940⟩,⟨Z1988,(R (R Z5731 u103 103) u127 127),Z1988,Z1988⟩,⟨(R u53 Z2762 53),(R (R Z6770 u31 31) u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3792,(R (R Z7534 u31 31) u95 95),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3809,Z7549,(R u1 Z13 1)⟩,⟨(R Z967 u91 91),(R (R Z4811 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2001,(R (R Z5742 u103 103) u127 127),Z2001,Z2001⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6783,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z206 65),Z4134,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1178 u88 88),Z5108,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2238,Z6018,Z2238,Z2238⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6927,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4366 u91 91) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1473 u31 31),(R Z5320 u91 91),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2413,(R Z6302 u88 88),Z2413,Z2413⟩,⟨Z3317,(R Z7133 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z665,Z4656,Z665,Z665⟩,⟨(R Z1816 u103 103),(R Z5534 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2634,Z6552,Z2634,Z2634⟩,⟨Z3575,(R (R Z7344 u31 31) u95 95),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R (R (R Z7654 u31 31) u88 88) u95 95),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R (R Z4848 u78 78) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2078 u103 103),Z5814,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2845 117),(R Z6818 u88 88),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z264,(R Z4194 u91 91),Z264,Z264⟩,⟨(R Z1282 u91 91),Z5176,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2279 106),Z6084,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3028 121),(R Z6988 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4486,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1518,Z5394,Z1518,Z1518⟩,⟨Z2454,Z6350,Z2454,Z2454⟩,⟨Z3375,(R (R Z7179 u31 31) u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z718 15),Z4704,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1857 68),Z5569,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2693 120),Z6654,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3635,(R Z7388 u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3984 u78 78),(R (R (R Z7737 u31 31) u95 95) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4880 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2176 106),(R Z5842 u127 127),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2926 57),Z6860,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4246,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1334,(R Z5219 u91 91),Z1334,Z1334⟩,⟨Z2336,Z6184,Z2336,Z2336⟩,⟨(R Z3100 u128 128),Z7042,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4544 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5426 u91 91),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u64 Z2474 64),Z6408,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3463,(R (R (R Z7229 u31 31) u88 88) u95 95),Z3463,Z3463⟩⟩,⟨⟨(R u96 Z804 96),(R Z4766 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1924,Z5673,Z1924,Z1924⟩,⟨(R u53 Z2726 53),(R Z6727 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3721,(R (R Z7444 u31 31) u95 95),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4026 u78 78),(R (R (R Z7791 u31 31) u95 95) u110 110),(R u68 Z164 68)⟩,⟨(R Z1124 u88 88),(R (R Z4903 u78 78) u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2215,Z5962,Z2215,Z2215⟩,⟨(R u121 Z2942 121),Z6898,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z384 u88 88),Z4306,(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1404,(R (R Z5267 u103 103) u127 127),Z1404,Z1404⟩,⟨Z2368,Z6242,Z2368,Z2368⟩,⟨(R u64 Z3172 64),Z7076,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4616,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1734 u42 42),(R (R Z5487 u91 91) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6468 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,Z7280,Z3531,Z3531⟩⟩,⟨⟨Z901,(R Z4785 u78 78),Z901,Z901⟩,⟨Z1966,(R Z5707 u127 127),Z1966,Z1966⟩,⟨(R u117 Z2747 117),Z6754,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3763,(R Z7483 u110 110),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z7578,(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z4819 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2032,(R (R Z5752 u103 103) u127 127),Z2032,Z2032⟩,⟨(R u117 Z2787 117),(R Z6789 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4158,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1205 u56 56),(R Z5114 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2242,Z6036,Z2242,Z2242⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6935,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4398,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1496 u95 95),Z5333,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u15 Z2417 15),Z6312,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3335,(R (R (R Z7141 u31 31) u95 95) u110 110),Z3335,Z3335⟩⟩,⟨⟨Z669,Z4668,Z669,Z669⟩,⟨(R u4 Z1827 4),Z5552,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,(R (R Z6582 u31 31) u95 95),Z2646,Z2646⟩,⟨Z3586,(R Z7358 u110 110),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R (R (R Z7658 u31 31) u88 88) u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z4853 u78 78) u103 103),Z1023,Z1023⟩,⟨(R u57 Z2102 57),Z5821,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),(R Z6835 u110 110),(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨Z277,(R Z4212 u103 103),Z277,Z277⟩,⟨Z1310,(R Z5182 u127 127),Z1310,Z1310⟩,⟨Z2287,Z6102,Z2287,Z2287⟩,⟨(R u64 Z3065 64),(R (R Z7002 u31 31) u95 95),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4496,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1527 96),Z5401,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2458,Z6364,Z2458,Z2458⟩,⟨Z3382,(R Z7190 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4724,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u68 Z1863 68),Z5574,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2699 120),(R Z6674 u110 110),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3671,Z7398,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z3992 u78 78) u91 91),(R Z7763 u110 110),(R u4 Z147 4)⟩,⟨Z1079,(R Z4884 u78 78),Z1079,Z1079⟩,⟨(R (R u106 Z2184 106) u110 110),Z5850,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2930 121),(R Z6878 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4254 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1338,Z5229,Z1338,Z1338⟩,⟨(R Z2345 u110 110),(R (R Z6198 u31 31) u95 95),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3104 u128 128),Z7057,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4548 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z5447 u91 91),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2498,(R (R Z6416 u31 31) u95 95),Z2498,Z2498⟩,⟨Z3470,Z7254,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R Z4770 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1933,Z5680,Z1933,Z1933⟩,⟨(R u53 Z2732 53),Z6734,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3729,(R (R Z7454 u31 31) u95 95),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4040 u78 78),(R Z7812 u110 110),(R u68 Z168 68)⟩,⟨(R Z1128 u88 88),Z5074,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2221,Z5974,Z2221,Z2221⟩,⟨Z2946,Z6906,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1432 96),Z5290,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2401,Z6254,Z2401,Z2401⟩,⟨(R (R Z3205 u110 110) u128 128),Z7082,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z653,Z4624,Z653,Z653⟩,⟨(R u106 Z1749 106),(R (R Z5493 u91 91) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2582,(R (R Z6478 u88 88) u110 110),Z2582,Z2582⟩,⟨Z3540,Z7296,Z3540,Z3540⟩⟩,⟨⟨Z914,(R Z4791 u78 78),Z914,Z914⟩,⟨(R Z1974 u110 110),(R Z5720 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2751 117),Z6759,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3782,(R (R (R Z7503 u31 31) u88 88) u95 95),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R (R Z7600 u31 31) u95 95),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z4825 u78 78) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2056 u56 56),(R Z5795 u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u53 Z2817 53),Z6796,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,Z4167,Z225,Z225⟩,⟨(R u57 Z1239 57),(R Z5137 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2266 u42 42),Z6046,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3003 57),Z6943,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4410,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1500,Z5338,Z1500,Z1500⟩,⟨(R u15 Z2421 15),Z6326,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3351,Z7150,Z3351,Z3351⟩⟩,⟨⟨Z676,Z4676,Z676,Z676⟩,⟨(R u4 Z1834 4),(R Z5558 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,(R (R Z6594 u31 31) u95 95),Z2658,Z2658⟩,⟨Z3593,(R (R Z7365 u31 31) u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,Z7694,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5830,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z6845,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u15 Z301 15),Z4226,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1315,(R Z5191 u127 127),Z1315,Z1315⟩,⟨Z2306,Z6126,Z2306,Z2306⟩,⟨Z3072,(R (R Z7006 u31 31) u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z561 4),Z4508,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1533,(R Z5407 u127 127),Z1533,Z1533⟩,⟨(R u64 Z2466 64),Z6378,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3415,Z7197,Z3415,Z3415⟩⟩,⟨⟨Z758,(R Z4732 u127 127),Z758,Z758⟩,⟨(R u53 Z1879 53),Z5579,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2705 120),Z6682,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3686,(R Z7407 u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4005 u78 78) u103 103),(R (R Z7776 u31 31) u95 95),(R u4 Z156 4)⟩,⟨Z1093,(R Z4891 u78 78),Z1093,Z1093⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5856 u127 127),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2934 121),Z6890,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4282,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R Z5247 u103 103),Z1349,Z1349⟩,⟨Z2351,Z6214,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7063,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z602 15),Z4594,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u65 Z1689 65),(R (R Z5462 u91 91) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6430,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3493,(R (R (R Z7261 u31 31) u95 95) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z851 65),(R Z4776 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1942,Z5690,Z1942,Z1942⟩,⟨(R u117 Z2738 117),(R (R Z6739 u31 31) u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3735,(R (R Z7458 u31 31) u95 95),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4044 u78 78),(R Z7837 u110 110),(R u68 Z172 68)⟩,⟨(R Z1151 u31 31),Z5086,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2225,Z5989,Z2225,Z2225⟩,⟨(R u57 Z2951 57),Z6914,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4342 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1438 96),Z5296,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u15 Z2405 15),Z6274,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3209 u110 110),(R Z7107 u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z657,Z4640,Z657,Z657⟩,⟨Z1770,(R (R Z5502 u91 91) u127 127),Z1770,Z1770⟩,⟨Z2602,Z6508,Z2602,Z2602⟩,⟨Z3548,Z7302,Z3548,Z3548⟩⟩,⟨⟨Z926,(R Z4796 u78 78),Z926,Z926⟩,⟨Z1983,(R Z5725 u103 103),Z1983,Z1983⟩,⟨(R u53 Z2759 53),Z6765,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,(R (R Z7522 u31 31) u95 95),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R (R Z7639 u88 88) u110 110),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4843 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2071,(R Z5801 u127 127),Z2071,Z2071⟩,⟨(R u53 Z2821 53),(R Z6802 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z250,Z4182,Z250,Z250⟩,⟨(R u121 Z1270 121),Z5170,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2271 106),(R (R Z6068 u31 31) u95 95),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3013 57),(R (R Z6962 u31 31) u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4418 u127 127),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1508,Z5361,Z1508,Z1508⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6336 u110 110),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3357,Z7173,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z710 15),(R Z4690 u127 127),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1848 68),Z5564,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,(R Z6640 u110 110),Z2665,Z2665⟩,⟨Z3603,Z7374,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3891,(R Z7727 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4873 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2126 121),(R Z5837 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),(R (R (R Z6852 u31 31) u95 95) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4234,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1322,Z5206,Z1322,Z1322⟩,⟨Z2319,Z6170,Z2319,Z2319⟩,⟨Z3092,Z7024,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z574 68),(R Z4524 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1541 96),Z5415,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u64 Z2470 64),Z6392,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3427,(R (R Z7206 u31 31) u95 95),Z3427,Z3427⟩⟩,⟨⟨Z771,(R Z4756 u78 78),Z771,Z771⟩,⟨(R u117 Z1907 117),(R Z5586 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z6716,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3692,(R (R Z7430 u88 88) u110 110),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4018 u78 78),(R (R (R Z7783 u31 31) u95 95) u110 110),(R u68 Z160 68)⟩,⟨Z1110,(R Z4896 u78 78),Z1110,Z1110⟩,⟨Z2198,(R Z5868 u127 127),Z2198,Z2198⟩,⟨(R u121 Z2938 121),Z6894,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4292,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1367 u31 31),(R Z5257 u127 127),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2358,Z6226,Z2358,Z2358⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7071,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4610,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1706,(R Z5479 u91 91),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6450 u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3501,(R Z7268 u110 110),Z3501,Z3501⟩⟩,⟨⟨Z885,(R Z4781 u78 78),Z885,Z885⟩,⟨Z1954,(R Z5697 u127 127),Z1954,Z1954⟩,⟨(R u117 Z2742 117),(R Z6744 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3741,(R Z7475 u110 110),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4122,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,(R Z5096 u91 91),Z1167,Z1167⟩,⟨Z2234,Z6006,Z2234,Z2234⟩,⟨(R u121 Z2974 121),Z6922,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4350 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u31 31),(R Z5302 u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2409,Z6286,Z2409,Z2409⟩,⟨(R u64 Z3267 64),(R (R Z7119 u31 31) u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z661,(R Z4648 u127 127),Z661,Z661⟩,⟨Z1805,Z5525,Z1805,Z1805⟩,⟨Z2610,Z6526,Z2610,Z2610⟩,⟨Z3566,(R (R Z7323 u31 31) u95 95),Z3566,Z3566⟩⟩,⟨⟨Z950,(R (R Z4801 u78 78) u91 91),Z950,Z950⟩,⟨Z1990,(R Z5735 u103 103),Z1990,Z1990⟩,⟨(R u53 Z2763 53),Z6774,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3801,(R (R (R Z7535 u31 31) u95 95) u110 110),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z7554,(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2002,(R Z5745 u103 103),Z2002,Z2002⟩,⟨(R u117 Z2784 117),(R (R Z6784 u31 31) u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4142,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5109,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2239,Z6020,Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R Z6928 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4368 u91 91) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1479,(R Z5324 u91 91),Z1479,Z1479⟩,⟨(R u15 Z2414 15),(R Z6304 u88 88),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3323,(R (R Z7138 u31 31) u95 95),Z3323,Z3323⟩⟩,⟨⟨Z666,Z4662,Z666,Z666⟩,⟨Z1818,(R Z5535 u103 103),Z1818,Z1818⟩,⟨Z2635,(R Z6554 u110 110),Z2635,Z2635⟩,⟨Z3577,(R Z7349 u110 110),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R (R (R Z7655 u31 31) u88 88) u95 95),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z4850 u78 78) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2083,(R Z5815 u127 127),Z2083,Z2083⟩,⟨(R u120 Z2891 120),(R (R (R Z6820 u31 31) u88 88) u95 95),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z270,(R Z4196 u91 91),Z270,Z270⟩,⟨Z1288,(R Z5177 u127 127),Z1288,Z1288⟩,⟨(R u106 Z2280 106),(R Z6086 u110 110),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3039 121),(R (R Z6992 u31 31) u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,Z4488,Z546,Z546⟩,⟨Z1519,Z5395,Z1519,Z1519⟩,⟨Z2455,(R Z6354 u88 88),Z2455,Z2455⟩,⟨Z3376,Z7183,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z720 15),(R Z4706 u127 127),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1859 68),Z5570,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2694,(R Z6658 u110 110),Z2694,Z2694⟩,⟨Z3637,Z7389,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3986 u78 78),(R (R Z7738 u31 31) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4881 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2177 106),Z5844,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2927 57),(R Z6865 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4248,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1335,(R Z5220 u91 91),Z1335,Z1335⟩,⟨Z2339,(R Z6186 u88 88),Z2339,Z2339⟩,⟨(R Z3101 u128 128),(R (R Z7044 u31 31) u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4545 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z5429 u91 91),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2485,Z6410,Z2485,Z2485⟩,⟨Z3464,(R Z7235 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4767 u78 78) u127 127),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1926,Z5677,Z1926,Z1926⟩,⟨(R u53 Z2728 53),Z6728,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3722,(R Z7449 u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4030 u78 78),(R (R (R Z7792 u31 31) u95 95) u110 110),(R u68 Z165 68)⟩,⟨(R Z1125 u88 88),Z5061,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2216,Z5966,Z2216,Z2216⟩,⟨(R u121 Z2943 121),Z6901,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z387,Z4308,Z387,Z387⟩,⟨(R Z1419 u32 32),Z5282,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2370 u42 42),(R Z6246 u88 88),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u64 Z3174 64),Z7077,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4618 u127 127),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1737 u42 42),(R Z5488 u91 91),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2560,(R Z6470 u88 88),Z2560,Z2560⟩,⟨Z3534,(R Z7287 u110 110),Z3534,Z3534⟩⟩,⟨⟨Z908,(R Z4787 u78 78),Z908,Z908⟩,⟨Z1969,(R Z5717 u103 103),Z1969,Z1969⟩,⟨(R u117 Z2748 117),(R (R Z6755 u31 31) u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3775,Z7491,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R (R Z7579 u31 31) u95 95),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z4821 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2052,Z5789,Z2052,Z2052⟩,⟨(R u117 Z2788 117),Z6790,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4162,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5127 u103 103),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2263 u42 42),Z6040,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2999,Z6936,Z2999,Z2999⟩⟩,⟨⟨(R Z487 u78 78),Z4400,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1497 u95 95),Z5334,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2418,(R (R Z6314 u31 31) u95 95),Z2418,Z2418⟩,⟨Z3337,(R (R Z7142 u31 31) u95 95),Z3337,Z3337⟩⟩,⟨⟨Z670,(R Z4670 u127 127),Z670,Z670⟩,⟨(R u4 Z1828 4),Z5554,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2647,(R (R Z6584 u31 31) u95 95),Z2647,Z2647⟩,⟨Z3587,Z7359,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R (R Z7674 u88 88) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4854 u78 78) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5822 u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6836,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4218,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1311,Z5185,Z1311,Z1311⟩,⟨Z2293,Z6106,Z2293,Z2293⟩,⟨(R u64 Z3069 64),(R (R Z7003 u31 31) u95 95),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4502,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1528 96),(R Z5402 u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u64 Z2460 64),(R (R Z6366 u31 31) u95 95),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3384,Z7191,Z3384,Z3384⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z4726 u127 127),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u68 Z1864 68),Z5575,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2700,(R Z6676 u110 110),Z2700,Z2700⟩,⟨Z3674,(R Z7399 u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3994 u78 78),Z7766,(R u4 Z151 4)⟩,⟨Z1087,(R Z4886 u78 78),Z1087,Z1087⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5851 u127 127),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2931 121),Z6885,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4258,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1339,Z5232,Z1339,Z1339⟩,⟨(R Z2346 u110 110),Z6206,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3105,Z7058,Z3105,Z3105⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4552 u103 103) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z5451 u91 91),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6422,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3471,(R (R Z7257 u31 31) u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R Z4772 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1935,Z5684,Z1935,Z1935⟩,⟨(R u53 Z2735 53),(R Z6736 u88 88),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3730,(R (R Z7455 u31 31) u95 95),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4041 u78 78),(R Z7819 u110 110),(R u68 Z169 68)⟩,⟨Z1129,Z5076,Z1129,Z1129⟩,⟨Z2222,Z5978,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z6907,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4334 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1433 96),(R Z5291 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2402,(R (R Z6260 u31 31) u95 95),Z2402,Z2402⟩,⟨(R Z3206 u128 128),Z7096,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z654,Z4626,Z654,Z654⟩,⟨(R u106 Z1755 106),(R Z5496 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2585,(R Z6484 u88 88),Z2585,Z2585⟩,⟨Z3543,Z7297,Z3543,Z3543⟩⟩,⟨⟨Z915,(R Z4792 u78 78),Z915,Z915⟩,⟨(R Z1975 u110 110),(R Z5722 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2752 117),(R Z6760 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3783,(R (R Z7508 u88 88) u110 110),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R (R (R Z7601 u31 31) u95 95) u110 110),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z4838 u78 78) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2067,Z5796,Z2067,Z2067⟩,⟨(R u53 Z2818 53),(R (R Z6797 u31 31) u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,Z4168,Z228,Z228⟩,⟨(R u57 Z1242 57),(R Z5146 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2267,Z6052,Z2267,Z2267⟩,⟨(R u57 Z3010 57),Z6946,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4412,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1505,(R Z5339 u127 127),Z1505,Z1505⟩,⟨Z2428,Z6330,Z2428,Z2428⟩,⟨Z3352,(R Z7154 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z706 15),Z4682,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1836 4),Z5559,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,Z6630,Z2660,Z2660⟩,⟨Z3594,(R (R (R Z7366 u31 31) u95 95) u110 110),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R (R (R Z7701 u31 31) u95 95) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4868 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2121 121),(R Z5831 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),(R (R Z6848 u31 31) u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z304,Z4228,Z304,Z304⟩,⟨Z1317,(R Z5192 u127 127),Z1317,Z1317⟩,⟨Z2313,(R (R Z6134 u31 31) u95 95),Z2313,Z2313⟩,⟨Z3076,(R Z7018 u110 110),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z563 4),(R Z4510 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1535,Z5409,Z1535,Z1535⟩,⟨Z2467,Z6382,Z2467,Z2467⟩,⟨Z3417,(R Z7198 u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z759 15),(R Z4751 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u53 Z1885 53),(R Z5580 u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2709 120),(R Z6690 u110 110),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3688,(R (R Z7414 u31 31) u95 95),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4008 u78 78) u103 103),(R (R (R Z7778 u31 31) u95 95) u110 110),(R u4 Z157 4)⟩,⟨Z1098,(R Z4892 u78 78),Z1098,Z1098⟩,⟨Z2189,(R Z5862 u127 127),Z2189,Z2189⟩,⟨(R u121 Z2935 121),Z6891,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4286,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1355,Z5250,Z1355,Z1355⟩,⟨Z2352,(R Z6218 u110 110),Z2352,Z2352⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7064 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z603 15),Z4596,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u65 Z1692 65),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u128 128),(R Z6434 u110 110),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3495,(R (R Z7262 u31 31) u95 95),Z3495,Z3495⟩⟩,⟨⟨Z864,(R Z4777 u78 78),Z864,Z864⟩,⟨Z1947,Z5691,Z1947,Z1947⟩,⟨(R u117 Z2739 117),Z6741,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3737,(R (R Z7459 u31 31) u95 95),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4046 u78 78) u127 127),(R Z7843 u110 110),(R u68 Z173 68)⟩,⟨(R Z1153 u31 31),(R Z5087 u127 127),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2228,Z5990,Z2228,Z2228⟩,⟨(R u57 Z2953 57),Z6917,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4344 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1439 96),(R Z5297 u127 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2406,(R Z6278 u110 110),Z2406,Z2406⟩,⟨(R u64 Z3219 64),(R (R (R Z7109 u31 31) u88 88) u95 95),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z658,Z4641,Z658,Z658⟩,⟨Z1771,(R Z5506 u91 91),Z1771,Z1771⟩,⟨Z2607,Z6510,Z2607,Z2607⟩,⟨Z3550,(R Z7303 u110 110),Z3550,Z3550⟩⟩,⟨⟨Z935,(R Z4797 u78 78),Z935,Z935⟩,⟨Z1984,(R Z5729 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2760 53),Z6768,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,Z7528,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R (R (R Z7643 u31 31) u88 88) u95 95),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4844 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u120 Z2072 120),Z5804,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u53 Z2822 53),Z6803,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z251,Z4184,Z251,Z251⟩,⟨(R u121 Z1271 121),(R Z5171 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,Z6074,Z2274,Z2274⟩,⟨(R u57 Z3014 57),(R (R (R Z6973 u31 31) u88 88) u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4472 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1509,(R Z5370 u103 103),Z1509,Z1509⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6338,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3359,(R Z7176 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z712 15),(R Z4692 u127 127),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1851 68),(R Z5565 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z6642,Z2666,Z2666⟩,⟨Z3613,(R Z7379 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3966,(R (R Z7733 u31 31) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4874 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2128 121),Z5838,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R (R Z6853 u31 31) u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4236,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1326,(R Z5207 u127 127),Z1326,Z1326⟩,⟨Z2320,Z6174,Z2320,Z2320⟩,⟨Z3093,(R Z7027 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z577 68),(R Z4528 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1544,(R Z5416 u127 127),Z1544,Z1544⟩,⟨(R u64 Z2471 64),Z6394,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3451,Z7212,Z3451,Z3451⟩⟩,⟨⟨Z773,(R Z4760 u78 78),Z773,Z773⟩,⟨(R u117 Z1914 117),(R Z5655 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),(R Z6719 u88 88),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3694,(R Z7431 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4020 u78 78),(R (R Z7784 u31 31) u95 95),(R u68 Z161 68)⟩,⟨Z1119,(R (R Z4897 u78 78) u127 127),Z1119,Z1119⟩,⟨Z2207,(R Z5872 u127 127),Z2207,Z2207⟩,⟨(R u121 Z2939 121),Z6895,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4294,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,(R Z5261 u103 103),Z1394,Z1394⟩,⟨Z2362,Z6234,Z2362,Z2362⟩,⟨Z3158,Z7072,Z3158,Z3158⟩⟩,⟨⟨Z644,Z4611,Z644,Z644⟩,⟨Z1712,(R (R Z5480 u91 91) u127 127),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6456 u88 88),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,Z7269,Z3505,Z3505⟩⟩,⟨⟨Z887,(R Z4782 u78 78),Z887,Z887⟩,⟨Z1957,(R Z5701 u127 127),Z1957,Z1957⟩,⟨(R u117 Z2743 117),Z6745,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3743,Z7476,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4124,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1174,(R Z5100 u91 91),Z1174,Z1174⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6923 u31 31) u95 95),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4358 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u31 31),Z5310,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u15 Z2410 15),Z6294,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 Z3270 64),(R Z7124 u110 110),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z662,Z4650,Z662,Z662⟩,⟨(R Z1813 u103 103),Z5527,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2611,(R (R Z6534 u31 31) u95 95),Z2611,Z2611⟩,⟨Z3568,(R (R (R Z7334 u31 31) u88 88) u95 95),Z3568,Z3568⟩⟩,⟨⟨Z956,(R (R (R Z4802 u78 78) u91 91) u103 103),Z956,Z956⟩,⟨Z1995,(R Z5736 u103 103),Z1995,Z1995⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6775 u110 110),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3803,(R (R Z7536 u31 31) u95 95),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R Z7561 u110 110),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),(R Z4814 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2003,(R Z5750 u103 103),Z2003,Z2003⟩,⟨(R u117 Z2785 117),Z6786,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4143,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5110,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2240,Z6022,Z2240,Z2240⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6929,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4388,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1481,(R Z5325 u91 91),Z1481,Z1481⟩,⟨Z2415,Z6306,Z2415,Z2415⟩,⟨Z3325,(R (R Z7139 u31 31) u95 95),Z3325,Z3325⟩⟩,⟨⟨Z667,Z4664,Z667,Z667⟩,⟨(R u4 Z1822 4),(R Z5537 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,(R (R Z6570 u31 31) u95 95),Z2639,Z2639⟩,⟨Z3579,Z7350,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R (R (R (R Z7656 u31 31) u88 88) u95 95) u110 110),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R Z4851 u78 78) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2095 57),(R Z5816 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2897 120),(R Z6826 u88 88),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z275 u78 78),Z4198,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1302,Z5180,Z1302,Z1302⟩,⟨(R u106 Z2282 106),Z6092,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3050 u91 91) u127 127),(R Z6997 u110 110),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u4 Z548 4),Z4490,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1520,(R Z5396 u127 127),Z1520,Z1520⟩,⟨Z2456,Z6358,Z2456,Z2456⟩,⟨Z3378,(R Z7184 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z723 15),(R Z4708 u127 127),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1860 68),(R Z5571 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2697 120),Z6662,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3639,(R Z7392 u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3988 u78 78),Z7745,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4882 u78 78) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2178 106),Z5845,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2928 57),Z6871,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4250 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1336,(R (R Z5221 u91 91) u127 127),Z1336,Z1336⟩,⟨(R Z2342 u110 110),(R Z6188 u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3102,Z7048,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z587 68),(R Z4546 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5430 u91 91) u127 127),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2487,Z6412,Z2487,Z2487⟩,⟨Z3465,(R (R Z7239 u31 31) u95 95),Z3465,Z3465⟩⟩,⟨⟨Z811,(R Z4768 u78 78),Z811,Z811⟩,⟨Z1929,Z5678,Z1929,Z1929⟩,⟨(R u53 Z2729 53),Z6732,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3726,Z7450,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4032 u78 78),(R Z7799 u110 110),(R u68 Z166 68)⟩,⟨(R Z1126 u88 88),Z5071,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2217,Z5970,Z2217,Z2217⟩,⟨(R u121 Z2944 121),Z6902,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4310 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1420 u32 32),(R Z5284 u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2372,Z6250,Z2372,Z2372⟩,⟨Z3178,(R Z7078 u110 110),Z3178,Z3178⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4620 u127 127),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1738 u42 42),(R Z5491 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2576,(R Z6474 u88 88),Z2576,Z2576⟩,⟨Z3538,Z7290,Z3538,Z3538⟩⟩,⟨⟨Z911,(R (R Z4788 u78 78) u103 103),Z911,Z911⟩,⟨(R Z1971 u110 110),(R Z5718 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2749 117),Z6756,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3778,(R (R Z7492 u31 31) u95 95),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R (R Z7588 u31 31) u95 95),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z4823 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2053 u56 56),Z5793,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2789 117),Z6793,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4164,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5133,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2264 u42 42),Z6042,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3000 57),(R (R Z6937 u31 31) u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z493,Z4402,Z493,Z493⟩,⟨Z1498,Z5335,Z1498,Z1498⟩,⟨(R u15 Z2419 15),(R (R Z6316 u31 31) u95 95),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3339,(R (R Z7143 u31 31) u95 95),Z3339,Z3339⟩⟩,⟨⟨Z671,(R Z4672 u127 127),Z671,Z671⟩,⟨(R u4 Z1831 4),Z5556,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,(R (R (R Z6588 u31 31) u95 95) u110 110),Z2648,Z2648⟩,⟨Z3589,(R (R Z7363 u31 31) u95 95),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R (R Z7682 u88 88) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4856 u78 78) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5826,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R Z6839 u31 31) u95 95),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z280 u78 78),Z4220,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1312,(R Z5186 u127 127),Z1312,Z1312⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u64 Z3070 64),(R (R Z7004 u31 31) u95 95),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4504,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1530 96),Z5405,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u64 Z2464 64),(R (R Z6368 u31 31) u95 95),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3388,Z7192,Z3388,Z3388⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z4728 u127 127),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨Z1871,(R Z5576 u127 127),Z1871,Z1871⟩,⟨(R u120 Z2703 120),Z6678,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3683,Z7400,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4002 u78 78),(R (R (R Z7772 u31 31) u95 95) u110 110),(R u4 Z154 4)⟩,⟨Z1088,(R Z4887 u78 78),Z1088,Z1088⟩,⟨(R u106 Z2186 106),(R Z5852 u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2932 121),Z6886,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4266,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1340,Z5233,Z1340,Z1340⟩,⟨Z2347,Z6208,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7059 u31 31) u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z599,Z4590,Z599,Z599⟩,⟨Z1659,(R Z5452 u91 91),Z1659,Z1659⟩,⟨(R Z2502 u110 110),Z6424,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3472,(R (R Z7259 u31 31) u95 95),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4773 u78 78) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R u53 Z2736 53),Z6737,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3732,(R (R Z7456 u31 31) u95 95),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4042 u78 78),(R Z7827 u110 110),(R u68 Z170 68)⟩,⟨Z1132,Z5081,Z1132,Z1132⟩,⟨Z2223,(R Z5982 u88 88),Z2223,Z2223⟩,⟨(R u57 Z2948 57),(R (R Z6908 u31 31) u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4336 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1435,Z5292,Z1435,Z1435⟩,⟨Z2403,Z6266,Z2403,Z2403⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7098 u31 31) u95 95),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z655,Z4628,Z655,Z655⟩,⟨Z1761,(R Z5497 u91 91),Z1761,Z1761⟩,⟨Z2598,(R Z6486 u88 88),Z2598,Z2598⟩,⟨Z3546,(R (R Z7298 u31 31) u95 95),Z3546,Z3546⟩⟩,⟨⟨Z916,(R Z4793 u78 78),Z916,Z916⟩,⟨(R Z1976 u110 110),(R Z5723 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2753,Z6761,Z2753,Z2753⟩,⟨Z3784,Z7512,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R (R Z7602 u31 31) u95 95),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z4841 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u120 Z2068 120),Z5799,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u53 Z2819 53),Z6798,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z248,Z4170,Z248,Z248⟩,⟨(R u57 Z1248 57),Z5162,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2268 u42 42),(R Z6054 u88 88),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3011 57),(R (R Z6950 u31 31) u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z517,Z4414,Z517,Z517⟩,⟨Z1506,Z5356,Z1506,Z1506⟩,⟨(R (R Z2448 u103 103) u127 127),Z6332,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3353,(R Z7159 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z707 15),Z4686,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1837 4),Z5561,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,Z6634,Z2661,Z2661⟩,⟨Z3595,(R (R Z7367 u31 31) u95 95),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R (R Z7702 u31 31) u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4869 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2123 121),Z5835,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),(R (R Z6850 u31 31) u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4230,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1319,(R Z5193 u91 91),Z1319,Z1319⟩,⟨Z2316,(R Z6154 u110 110),Z2316,Z2316⟩,⟨Z3086,Z7019,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z564 4),(R Z4512 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1537 96),Z5410,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u64 Z2468 64),Z6384,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3418,Z7199,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z760 15),(R Z4752 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u117 Z1903 117),Z5584,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2710 120),(R Z6694 u110 110),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3690,(R Z7423 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4014 u78 78),(R (R Z7779 u31 31) u95 95),(R u4 Z158 4)⟩,⟨Z1101,(R (R Z4893 u78 78) u127 127),Z1101,Z1101⟩,⟨Z2194,Z5866,Z2194,Z2194⟩,⟨(R u121 Z2936 121),(R (R Z6892 u31 31) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4288,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1363 u31 31),Z5253,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2356,Z6222,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7065,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z609,Z4598,Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z5476 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6440,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3498,(R (R Z7263 u31 31) u95 95),Z3498,Z3498⟩⟩,⟨⟨Z871,(R Z4778 u78 78),Z871,Z871⟩,⟨Z1948,(R Z5692 u127 127),Z1948,Z1948⟩,⟨(R u117 Z2740 117),Z6742,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3738,(R Z7470 u110 110),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4047 u78 78) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1154 u31 31),(R Z5090 u91 91),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2230,(R (R Z5994 u31 31) u95 95),Z2230,Z2230⟩,⟨(R u57 Z2955 57),(R Z6920 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4346 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1444 u91 91),Z5300,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2407,Z6282,Z2407,Z2407⟩,⟨(R Z3237 u31 31),(R Z7112 u88 88),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z659,Z4642,Z659,Z659⟩,⟨Z1782,(R (R Z5507 u91 91) u127 127),Z1782,Z1782⟩,⟨Z2608,(R Z6518 u110 110),Z2608,Z2608⟩,⟨Z3563,Z7304,Z3563,Z3563⟩⟩,⟨⟨Z938,(R (R Z4798 u78 78) u127 127),Z938,Z938⟩,⟨Z1986,(R Z5730 u103 103),Z1986,Z1986⟩,⟨(R u53 Z2761 53),Z6769,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3791,(R (R Z7533 u31 31) u95 95),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R Z7649 u88 88),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4846 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u120 Z2073 120),Z5808,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6808,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z254,(R Z4186 u127 127),Z254,Z254⟩,⟨(R u121 Z1279 121),Z5172,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2275,Z6076,Z2275,Z2275⟩,⟨(R u57 Z3015 57),(R (R Z6978 u88 88) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4480,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1510,(R Z5371 u103 103),Z1510,Z1510⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6340,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3372,Z7177,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z714 15),Z4700,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1853 68),Z5566,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z6644,Z2668,Z2668⟩,⟨Z3620,(R Z7384 u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3978 u78 78),(R (R Z7734 u31 31) u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4875 u78 78) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2164 106),Z5840,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),(R (R Z6854 u31 31) u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4242,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1328,(R (R Z5211 u91 91) u103 103),Z1328,Z1328⟩,⟨Z2321,Z6178,Z2321,Z2321⟩,⟨Z3098,(R Z7031 u110 110),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z580 68),(R Z4530 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1551 u78 78),(R Z5417 u127 127),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2472,(R Z6402 u88 88),Z2472,Z2472⟩,⟨Z3456,Z7216,Z3456,Z3456⟩⟩,⟨⟨(R Z784 u32 32),(R Z4761 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1917 117),(R Z5660 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),(R (R Z6722 u31 31) u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3696,(R (R Z7435 u31 31) u95 95),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4022 u78 78),(R (R (R Z7787 u31 31) u95 95) u110 110),(R u68 Z162 68)⟩,⟨Z1120,(R Z4901 u78 78),Z1120,Z1120⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z6896,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4302,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1398,(R Z5265 u103 103),Z1398,Z1398⟩,⟨Z2363,Z6236,Z2363,Z2363⟩,⟨(R u64 Z3170 64),(R (R Z7073 u31 31) u95 95),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z645,Z4612,Z645,Z645⟩,⟨Z1715,(R Z5485 u91 91),Z1715,Z1715⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6458 u31 31) u88 88) u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,Z7275,Z3527,Z3527⟩⟩,⟨⟨Z890,(R (R Z4783 u78 78) u127 127),Z890,Z890⟩,⟨Z1962,Z5705,Z1962,Z1962⟩,⟨(R u117 Z2744 117),Z6748,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3749,(R Z7479 u110 110),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4126,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5101 u91 91) u127 127),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2236,(R Z6014 u110 110),Z2236,Z2236⟩,⟨(R u121 Z2976 121),Z6925,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z436,(R Z4362 u91 91),Z436,Z436⟩,⟨(R Z1471 u31 31),(R Z5311 u127 127),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u15 Z2411 15),Z6296,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 Z3276 64),Z7125,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z663,Z4652,Z663,Z663⟩,⟨(R Z1814 u103 103),Z5530,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2613,Z6546,Z2613,Z2613⟩,⟨Z3570,(R (R Z7339 u88 88) u110 110),Z3570,Z3570⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4806 u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1996,(R (R Z5737 u103 103) u127 127),Z1996,Z1996⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6776,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3806,Z7540,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30379 ok30379)
