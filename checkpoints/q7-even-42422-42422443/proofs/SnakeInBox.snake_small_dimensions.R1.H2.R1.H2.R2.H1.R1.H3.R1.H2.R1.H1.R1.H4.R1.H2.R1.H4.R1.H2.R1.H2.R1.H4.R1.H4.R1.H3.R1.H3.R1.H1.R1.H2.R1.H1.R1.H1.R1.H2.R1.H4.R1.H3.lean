import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s35083 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 101164599672846) (lf 90117)) (node (lf 3288670245) (lf 123154228822112) (lf 14899871824) (lf 3288670245)) (node (lf 62127843418185) (lf 1080990361923141678) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389500973) (lf 1022431474018287628) (lf 8389500973) (lf 8389500973))) (node (node (lf 1646761) (lf 2953019397) (lf 6789122477532624715798) (lf 1646761)) (node (lf 11363716797751741530148) (lf 1116991671687872540) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419557713788998) (lf 1080962875072053300) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056403) (lf 1022435873004388378) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 98964972404782) (lf 7969786161343779700768) (lf 10403111059)) (node (lf 5570601027) (lf 131949851967516) (lf 5570601027) (lf 5570601027)) (node (lf 123160269340878) (lf 1035941170838618170) (lf 123160269340878) (lf 123160269340878)) (node (lf 208915598835820) (lf 15235219512) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1319055) (lf 112155286781957) (lf 12617826342) (lf 1319055)) (node (lf 13893214411) (lf 1135032458745249836) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755045) (lf 9298185947122674466894) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408175) (lf 7674539165976971395084) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335431) (lf 3228009) (lf 82473304375316) (lf 1335431)) (node (lf 8560118009301034123428) (lf 1135033558995271782) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 123709085573265) (lf 1116991671687888948) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735119) (lf 1022413881966198798) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 123151744991237) (lf 108861718052886) (lf 1155085)) (node (lf 9002857885867424759956) (lf 117653516009500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1008918473160097846) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114357) (lf 1022431475360464928) (lf 16712114357) (lf 16712114357))) (node (node (lf 10256777027746147745798) (lf 8926511150) (lf 107762877497376) (lf 10256777027746147745798)) (node (lf 125907840344261) (lf 918833285130780716) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 1135030259721961530) (lf 123709622460577) (lf 123709622460577)) (node (lf 3482023) (lf 1022435875957178438) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777233) (lf 131948912001029) (lf 7305793455477668479024) (lf 53328528777233)) (node (lf 121510062301381) (lf 1116991671687872558) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803301) (lf 8855473100950141190230) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211577) (lf 91268860657676) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1613957) (lf 3359091) (lf 87970862596116) (lf 1613957)) (node (lf 11068532857727317475340) (lf 3624239132) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 712787) (lf 8486421107193269551156) (lf 712787) (lf 712787)) (node (lf 132507192074417) (lf 124807187431444) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9731956875) (lf 8455946245) (lf 6789149501329412243482) (lf 9731956875)) (node (lf 11511025036863824265240) (lf 963883575726948380) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691900407449987383320) (lf 1026943867054456886) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 7986798647) (lf 1044959919126413348) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155865) (lf 1035926879268028468) (lf 6789149506826970382372) (lf 5973155865)) (node (lf 127008023109831) (lf 138546787041324) (lf 127008023109831) (lf 127008023109831)) (node (lf 64328208785445) (lf 138546921832506) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293455) (lf 15235481688) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 1035940073407561804) (lf 999907981276004408) (lf 11476967587)) (node (lf 43435743043599) (lf 117653516009518) (lf 43435743043599) (lf 43435743043599)) (node (lf 892971) (lf 9298276029010826690656) (lf 892971) (lf 892971)) (node (lf 3342661) (lf 999913475881435148) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598057) (lf 3416479) (lf 12617678868) (lf 598057)) (node (lf 11216124826914795094032) (lf 123151745138716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443449541) (lf 963869284760207412) (lf 16443449541) (lf 16443449541)) (node (lf 974931) (lf 124807187447830) (lf 974931) (lf 974931))) (node (node (lf 14026940559) (lf 113258623778860) (lf 118757591285786) (lf 14026940559)) (node (lf 1414162721943142426) (lf 1035951066443415580) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9150593986187843141784) (lf 1135039055815114806) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 1022425978875985968) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10404224881745549475850) (lf 123154362794038) (lf 7674728330355460833316) (lf 10404224881745549475850)) (node (lf 7047159881) (lf 1080976068271767596) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 9150611993433217990732) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440925) (lf 5682263784414951669772) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 113258624172110) (lf 1818812) (lf 1368103)) (node (lf 122609439662223) (lf 1117005965339246638) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958059) (lf 1117019159881777254) (lf 1958059) (lf 1958059)) (node (lf 3244369) (lf 6789095451536813932558) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548871) (lf 3490145) (lf 107761669537806) (lf 548871)) (node (lf 7046832169) (lf 1080989263820882020) (lf 127557845188696) (lf 7046832169)) (node (lf 62128917192777) (lf 1117024657037197358) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 138003608600588) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812045835) (lf 9060073500) (lf 90170020102166) (lf 1812045835)) (node (lf 101716973740197) (lf 112155286749212) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110882003) (lf 112155286782006) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 15234973722) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 8925954094) (lf 999900283083882528) (lf 14161240211)) (node (lf 13624729795) (lf 98959536537644) (lf 13624729795) (lf 13624729795)) (node (lf 193520556769312) (lf 113258154016826) (lf 193520556769312) (lf 193520556769312)) (node (lf 1139548161054703804) (lf 138002669469776) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269911) (lf 113258623778874) (lf 118758396592166) (lf 1269911)) (node (lf 13893197963) (lf 1135033558256893996) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642341) (lf 9298239990318203011150) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244337) (lf 6493974566855176880140) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3391851) (lf 6789095454835348815892) (lf 1597579)) (node (lf 3959808043) (lf 131949851967493) (lf 3959808043) (lf 3959808043)) (node (lf 132506252353741) (lf 927840484519788596) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 1022431474152505358) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000833945388945089052676) (lf 125353251864604) (lf 14765178902) (lf 81000833945388945089052676)) (node (lf 31339772796951) (lf 131948912001052) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076770979996205891734) (lf 963883575726948406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007269) (lf 138003608764448) (lf 2007269) (lf 2007269))) (node (node (lf 14429642899) (lf 98959939239941) (lf 8560181050895361425440) (lf 14429642899)) (node (lf 1630279) (lf 1035926877187244076) (lf 1630279) (lf 1630279)) (node (lf 1013431976714698912) (lf 1117018059967332410) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211529) (lf 16845946950) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164750401552) (lf 136348368306234) (lf 8560181059691454447664) (lf 10625756950164750401552)) (node (lf 121510062301325) (lf 112155286749230) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899561) (lf 1080981566769725526) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359035) (lf 7231952416195958210572) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3506547) (lf 999890386673778708) (lf 319495)) (node (lf 25841409253391) (lf 117653515894812) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728707) (lf 7896134304032744914996) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 1022435872601735188) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1140973581) (lf 3087368197) (lf 96767358402586) (lf 1140973581)) (node (lf 12416622761) (lf 1080977167783411740) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 1135030259721961526) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 124807187578918) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 1116991671687872519) (lf 7674638258362913259556) (lf 14563877015)) (node (lf 8486466157489772093574) (lf 123151745237036) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307766132933) (lf 927853681880711244) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227925) (lf 2056412) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 112158642372613) (lf 118759604551736) (lf 8338730055520019054755)) (node (lf 12322920480632667160590) (lf 131948912001070) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811083) (lf 9298194966416557129828) (lf 811083) (lf 811083)) (node (lf 3260743) (lf 122060555780108) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 3539325) (lf 108861583835156) (lf 1253511)) (node (lf 131953274978448) (lf 136347495284764) (lf 131953274978448) (lf 131953274978448)) (node (lf 14832672917) (lf 9298167918430513791028) (lf 14832672917) (lf 14832672917)) (node (lf 679987) (lf 1022435872735952918) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 125353251864620) (lf 127553684439066) (lf 11879587985)) (node (lf 1548465) (lf 123153758814236) (lf 1548465) (lf 1548465)) (node (lf 23220273178) (lf 138546921832502) (lf 23220273178) (lf 23220273178)) (node (lf 1121531563521933528) (lf 138003608895536) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15944730714125) (lf 126452763508790) (lf 114360215797796) (lf 15944730714125)) (node (lf 15638012103) (lf 1008919572671741996) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 1035940072937799756) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211553) (lf 6493920523659648335884) (lf 3211553) (lf 3211553))) (node (node (lf 88858040197222780681601030) (lf 1026938371845161046) (lf 122060556238916) (lf 88858040197222780681601030)) (node (lf 8781587041621250719886) (lf 1080981565829988398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056363) (lf 1135039055949430896) (lf 2056363) (lf 2056363)) (node (lf 3490135) (lf 7674566188674247294990) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 118756785979406) (lf 286739)) (node (lf 12416524455) (lf 1135032459349426276) (lf 15571075176) (lf 12416524455)) (node (lf 101553901350691461298454544) (lf 136347898544174) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 16845471756) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 3892543493) (lf 8560036930209727168534) (lf 10403029131)) (node (lf 99517816152213) (lf 125351036895260) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 125351036928054) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 1130494776672829472) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182728842672787832836) (lf 117656804573230) (lf 120958896832544) (lf 10182728842672787832836)) (node (lf 55530505150531) (lf 117653515911212) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212113) (lf 1080981565829988410) (lf 123710025212113) (lf 123710025212113)) (node (lf 210015244697710) (lf 16846127292) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1826971) (lf 117656804573242) (lf 7674674293757002055728) (lf 1826971)) (node (lf 44535388872717) (lf 1135043453861691436) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 1135020364251758670) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 999887087601975308) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 84672327663636) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1135043454465704056) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 1035926877187293236) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913457) (lf 1044959917650018318) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79174300680324) (lf 126452897726492) (lf 6493974574551758274586) (lf 79174300680324)) (node (lf 11437512780695877238806) (lf 927853678659469340) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348809) (lf 113258154016822) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523817079) (lf 1022408385884373028) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797335) (lf 918833289090400308) (lf 999913477223612448) (lf 2214797335)) (node (lf 98530627489893313900199942) (lf 3892756524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 1117019159478976570) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 1044959922079203408) (lf 3326217) (lf 3326217))) (node (node (lf 15100813457) (lf 138546787074055) (lf 118759067680816) (lf 15100813457)) (node (lf 8707854109071898132676) (lf 125351036895278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063144) (lf 8486529217773582450784) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506491) (lf 122058408296460) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3408249) (lf 999895884231999508) (lf 1368199)) (node (lf 1450033) (lf 131948911886364) (lf 1450033) (lf 1450033)) (node (lf 14832836819) (lf 9150512901047276126260) (lf 14832836819) (lf 14832836819)) (node (lf 1085498367919390896) (lf 1044959918052671508) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214731789) (lf 98965106622508) (lf 972880883940524058) (lf 2214731789)) (node (lf 136901614280857) (lf 1008923970718318620) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043033) (lf 1117018059967332406) (lf 136903762043033) (lf 136903762043033)) (node (lf 66527500640313) (lf 1022431475763118118) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416458905) (lf 98964973010996) (lf 96768029491236) (lf 12416458905)) (node (lf 5436416071) (lf 136347495383084) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 9298122895628379537484) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 2056414) (lf 3211543) (lf 3211543))) (node (node (lf 88253503491431971867082756) (lf 1008919575289135182) (lf 14899675192) (lf 88253503491431971867082756)) (node (lf 122609573945543) (lf 927853678659469358) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958125) (lf 1080989263351119972) (lf 1958125) (lf 1958125)) (node (lf 3440973) (lf 14899314700) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253509) (lf 3441023) (lf 122060555845652) (lf 1253509)) (node (lf 3959873587) (lf 98959939239964) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269854691476) (lf 9150611980239078457396) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007267) (lf 15234940950) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 136348368306220) (lf 7231862355198526914592) (lf 1204243)) (node (lf 1450145) (lf 1135032458745249820) (lf 1450145) (lf 1450145)) (node (lf 16980386013) (lf 1026932871938015290) (lf 16980386013) (lf 16980386013)) (node (lf 1121531562716496056) (lf 124807187726392) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1279039888305586188) (lf 136348368306230) (lf 14899511332) (lf 1279039888305586188)) (node (lf 14564335817) (lf 1117010363385823276) (lf 14564335817) (lf 14564335817)) (node (lf 135805189808295) (lf 1117004866230616140) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227943) (lf 7674512144379207122956) (lf 3227943) (lf 3227943))) (node (node (lf 1035920284480454790) (lf 1117010364392734806) (lf 114362497499206) (lf 1035920284480454790)) (node (lf 1712209) (lf 1026943867054456878) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 1022399588180606988) (lf 7584194661) (lf 7584194661)) (node (lf 3277145) (lf 90169483231246) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 127552879132686) (lf 1204357)) (node (lf 15637749925) (lf 1117019159478976517) (lf 15637749925) (lf 15637749925)) (node (lf 114912858316945) (lf 963869282075590708) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584210991) (lf 1022405085873045518) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 112155286536199) (lf 101165136543766) (lf 11476787339)) (node (lf 134702591025317) (lf 138546787041308) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 138546787074102) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 1130504672277626912) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957909) (lf 131950455947310) (lf 7674728328156437577760) (lf 12147957909)) (node (lf 11953940559313576148996) (lf 138546786975788) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025113761) (lf 1026943867054456890) (lf 123710025113761) (lf 123710025113761)) (node (lf 210015244697710) (lf 1022425980218163268) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1826959) (lf 126450682773509) (lf 101166881374256) (lf 1826959)) (node (lf 121510062301387) (lf 98959939239982) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803303) (lf 1008923972731666518) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 999889286625263628) (lf 3424567) (lf 3424567)))) (node (node (node (lf 565253) (lf 3441009) (lf 846764700808249364) (lf 565253)) (node (lf 11068262641749675245580) (lf 138547391611004) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8855446076609906966672) (lf 98964502691892) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992464) (lf 1022401787740766228) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 136348502523932) (lf 87971265249306) (lf 1171471)) (node (lf 66524279136309) (lf 1080976068271767580) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769369) (lf 1080981565829988406) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800679) (lf 138001327095844) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 963869285364187188) (lf 14765260832) (lf 3825410069)) (node (lf 118211393167559) (lf 123151745204268) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859747) (lf 1135039055815114810) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 124809335472216) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 927853682484691020) (lf 127555160834096) (lf 1335331)) (node (lf 8707854107422429315212) (lf 138546787041326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052578913616040) (lf 1035951068054077536) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178821) (lf 999906878811570188) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598023) (lf 3187075) (lf 101165002326036) (lf 598023)) (node (lf 62125695688745) (lf 98959536537628) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832787605) (lf 8486466143189543338036) (lf 14832787605) (lf 14832787605)) (node (lf 958563) (lf 1130491477466808342) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 8925954092) (lf 990899680496353306) (lf 5436088337)) (node (lf 172627285393450) (lf 1117010363385823260) (lf 172627285393450) (lf 172627285393450)) (node (lf 16711885001) (lf 1117019159478976566) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543862660726840) (lf 15235072038) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269787) (lf 112159246352438) (lf 8560118002699601379364) (lf 1269787)) (node (lf 5973286981) (lf 963882476215304236) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 9150593979034708475980) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 6789041407241773760524) (lf 3326231) (lf 3326231))) (node (node (lf 1026913085091496068) (lf 1080977169192976462) (lf 13960183888) (lf 1026913085091496068)) (node (lf 122609573945487) (lf 1117004865827602478) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941675) (lf 9150666050922397696102) (lf 1941675) (lf 1941675)) (node (lf 3408207) (lf 5903633721598635327502) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1384593) (lf 9059926021) (lf 127553281785876) (lf 1384593)) (node (lf 1482805) (lf 1008905279020367900) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9298194940028278063156) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 124807187480602) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 8456077317) (lf 7969741125347505913888) (lf 10134659219)) (node (lf 12416589985) (lf 1135033558256893980) (lf 12416589985) (lf 12416589985)) (node (lf 123710025162959) (lf 1135019264605519930) (lf 123710025162959) (lf 123710025162959)) (node (lf 208915598835820) (lf 1022431476971077688) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14966595739) (lf 8456159237) (lf 846777896155938854) (lf 14966595739)) (node (lf 5302231115) (lf 1117015860944044076) (lf 5302231115) (lf 5302231115)) (node (lf 9076843046387410583718) (lf 9298122896727891165262) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440941) (lf 6125012663782550487052) (lf 3440941) (lf 3440941))) (node (node (lf 2751782949) (lf 1026943867054456837) (lf 127556637229126) (lf 2751782949)) (node (lf 62127843434569) (lf 123153758814254) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389501029) (lf 1022408384273760268) (lf 8389501029) (lf 8389501029)) (node (lf 3440987) (lf 7674638246268285353998) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 12617629710) (lf 548869)) (node (lf 3825541157) (lf 123154363039840) (lf 127557308317776) (lf 3825541157)) (node (lf 62128917192781) (lf 1117019159478976558) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315497005) (lf 1022435872064864268) (lf 7315497005) (lf 7315497005))) (node (node (lf 7379454317793767374980) (lf 2953019399) (lf 7969714098252183502870) (lf 7379454317793767374980)) (node (lf 11363716797751741530132) (lf 1135006070465789980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104419557713788950) (lf 9298276004821570879540) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056371) (lf 124809334964250) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 8925921326) (lf 999895885037305888) (lf 12013723795)) (node (lf 13356277955) (lf 1135043453861691420) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1080977167783411770) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 16845832248) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966595727) (lf 112159112134714) (lf 999907980068044838) (lf 14966595727)) (node (lf 13758980291) (lf 125352782102572) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642343) (lf 1026933973194670158) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 990876589812301836) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597575) (lf 3260777) (lf 5903651739295679725588) (lf 1597575)) (node (lf 3154485291) (lf 126452763705446) (lf 3154485291) (lf 3154485291)) (node (lf 132505178595473) (lf 1135006070465806388) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735087) (lf 1022418280012775438) (lf 8523735087) (lf 8523735087))) (node (node (lf 42333143965709) (lf 123151744991239) (lf 114359276273686) (lf 42333143965709)) (node (lf 9002839869819446395028) (lf 123151745237020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1080976068271767606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 1022435873407041568) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517546404981246148614) (lf 9060728878) (lf 7674737335355692335136) (lf 84023517546404981246148614)) (node (lf 15369576645) (lf 927840484519739436) (lf 15369576645) (lf 15369576645)) (node (lf 1013431976714764496) (lf 123153758814266) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3514795) (lf 124809469542470) (lf 3514795) (lf 3514795))) (node (node (lf 1297054836503805968) (lf 131950321729594) (lf 7969876242132420296752) (lf 1297054836503805968)) (node (lf 130306155323589) (lf 1135006070465789998) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388489) (lf 9298194958719975735382) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227961) (lf 7674638245168773726220) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1105927) (lf 3391859) (lf 846766899831537684) (lf 1105927)) (node (lf 11068532859376786243596) (lf 3892674588) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 680003) (lf 8855355988668131672116) (lf 680003) (lf 680003)) (node (lf 132507191877809) (lf 1130511268542185492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13892722831) (lf 8926511132) (lf 91269800181786) (lf 13892722831)) (node (lf 94300641405253634983526424) (lf 1008919572671741980) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101272279) (lf 1035951066443415606) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 15235055652) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 1080962874132037637) (lf 999890387747520548) (lf 10268893333)) (node (lf 7896134315035445444742) (lf 8456159276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 7896134317226884448332) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326223) (lf 16846094424) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 1080976069681348684) (lf 108863999754296) (lf 12013838499)) (node (lf 12322920481182758551622) (lf 123151745237038) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 909411) (lf 1117015861346893920) (lf 909411) (lf 909411)) (node (lf 3162439) (lf 114358605185036) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 990899680093700116) (lf 79791760605869320014184452)) (node (lf 11216124826914660876304) (lf 125351036829724) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564237461) (lf 8412724202890844700724) (lf 14564237461) (lf 14564237461)) (node (lf 974899) (lf 138001326981142) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 117656670355500) (lf 122060555894810) (lf 10805715085)) (node (lf 16980091061) (lf 1080987063388209180) (lf 16980091061) (lf 16980091061)) (node (lf 5570650139) (lf 131949851967542) (lf 5570650139) (lf 5570650139)) (node (lf 136905641238713) (lf 1022431476434206768) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403070090) (lf 125351036895237) (lf 7969876235535350530084) (lf 10403070090)) (node (lf 13490512069) (lf 1117004865827602476) (lf 13490512069) (lf 13490512069)) (node (lf 135805726957799) (lf 1026932873683042380) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473693) (lf 5903624713299868942348) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 113258154016775) (lf 15570796648) (lf 30239724216359)) (node (lf 131405532684431) (lf 1135020364117164078) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859787) (lf 1135033558391292006) (lf 1859787) (lf 1859787)) (node (lf 3342673) (lf 84671925010446) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 8560181040999756775438) (lf 155659)) (node (lf 7046897705) (lf 1117018059967332357) (lf 127558248792168) (lf 7046897705)) (node (lf 62128917192721) (lf 1135039055815114798) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484325) (lf 1044959917515800588) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812062219) (lf 98964972404764) (lf 6789149499130388987926) (lf 1812062219)) (node (lf 101716973740181) (lf 113254932594716) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 113254932627510) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 16845586458) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 9060171822) (lf 101165807632416) (lf 7748434236364146507923)) (node (lf 14161600707) (lf 3624255532) (lf 14161600707) (lf 14161600707)) (node (lf 193520556703776) (lf 1008923970718318650) (lf 193520556703776) (lf 193520556703776)) (node (lf 1139548161054572732) (lf 138003206340696) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14966546583) (lf 113254932627463) (lf 122060555993126) (lf 14966546583)) (node (lf 927853687049044106) (lf 126452293746732) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500738601) (lf 1080977168723214414) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260721) (lf 6789122472035066576908) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335443) (lf 3441003) (lf 846761402273316884) (lf 1335443)) (node (lf 3959775267) (lf 131950321844336) (lf 3959775267) (lf 3959775267)) (node (lf 123709085556881) (lf 963869282075623476) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911055) (lf 1022435872199081998) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 125351036682247) (lf 14899396630) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 136347495383068) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 1008919572671742006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 1044959918857977888) (lf 16443547829) (lf 16443547829))) (node (node (lf 963853893275631750) (lf 98964972453940) (lf 108862389141536) (lf 963853893275631750)) (node (lf 47834058006599) (lf 1080962874132037676) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013431976446263456) (lf 1135032458745249850) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227913) (lf 1022435876628267088) (lf 3227913) (lf 3227913))) (node (node (lf 1319065) (lf 136348502523962) (lf 108863462883376) (lf 1319065)) (node (lf 130306155323533) (lf 113254932594734) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 9298276023513268551766) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391803) (lf 999900281741705228) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3539315) (lf 91269397528596) (lf 581639)) (node (lf 11142328842871013457958) (lf 123151745122332) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1728659) (lf 8265069185507607035956) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 124809334915092) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214731791) (lf 8925855788) (lf 999900282681229338) (lf 2214731791)) (node (lf 12416622745) (lf 1117005965339246620) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 123153758814262) (lf 123709622509769) (lf 123709622509769)) (node (lf 136356019618006) (lf 138001327112230) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 10805780629) (lf 1135006071070359604) (lf 990888686051000356) (lf 10805780629)) (node (lf 8486466157489704943750) (lf 125351036928044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705812644005) (lf 8412679180088710447180) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 127558584352872) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 112159112544332) (lf 122060556140600) (lf 1351717)) (node (lf 114912858300615) (lf 136347495383086) (lf 114912858300615) (lf 114912858300615)) (node (lf 811051) (lf 1035953267077333092) (lf 811051) (lf 811051)) (node (lf 3342663) (lf 1044956069225103372) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384583) (lf 3359103) (lf 999913476418306068) (lf 1384583)) (node (lf 1466419) (lf 138546786975772) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 1008905281033994292) (lf 16443285653) (lf 16443285653)) (node (lf 13651122103079349665842) (lf 124809334931478) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027071633) (lf 126450682658821) (lf 6493992592248802672672) (lf 14027071633)) (node (lf 1548449) (lf 1035953265466703900) (lf 1548449) (lf 1548449)) (node (lf 190221015138330) (lf 927853678659469370) (lf 190221015138330) (lf 190221015138330)) (node (lf 1121531563521933496) (lf 11811971120) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888187405) (lf 126452897726518) (lf 118758262374436) (lf 18143888187405)) (node (lf 14027399365) (lf 1080977167783411756) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 9150666036628746534988) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 6789068428839538032652) (lf 3244321) (lf 3244321))) (node (node (lf 88859811084653856798556166) (lf 1035945571099918422) (lf 14765555780) (lf 88859811084653856798556166)) (node (lf 8781650092566125297806) (lf 1117010363385823278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1663147) (lf 1135043453995942008) (lf 1663147) (lf 1663147)) (node (lf 3178841) (lf 7969714093854136991758) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 122060555796494) (lf 548883)) (node (lf 15637749927) (lf 125353252077668) (lf 15637749927) (lf 15637749927)) (node (lf 101553901350691461164236816) (lf 138546921832494) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 1022398488803180558) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 8925954076) (lf 91269531746326) (lf 11476770955)) (node (lf 103916265447589) (lf 126450682740764) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 126450682773558) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 1022413883174158368) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836929063844724740) (lf 123154362794030) (lf 122058408460320) (lf 10182836929063844724740)) (node (lf 55530505183301) (lf 123151745138732) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212065) (lf 1117010363385823290) (lf 123710025212065) (lf 123710025212065)) (node (lf 210015244697710) (lf 127558584074344) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1237135) (lf 123154362794042) (lf 990893084902883376) (lf 1237135)) (node (lf 12249124497688531386436) (lf 136347898544172) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108807751488355205353373736) (lf 8486511197877514797142) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473717) (lf 87970325725196) (lf 3473717) (lf 3473717)))) (node (node (node (lf 106501) (lf 3285391) (lf 6125039689778361270292) (lf 106501)) (node (lf 26941055131661) (lf 1135043454599921784) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966728) (lf 1080962874132086836) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695761) (lf 15234875406) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918813498284261508) (lf 131950455947292) (lf 6789122479731647971354) (lf 918813498284261508)) (node (lf 1515577) (lf 963882476215304220) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1008923970718318646) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 1022413883442593828) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410071) (lf 927840484519739397) (lf 114359947362336) (lf 3825410071)) (node (lf 98531217785703672605851654) (lf 112155286749228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876195) (lf 1135033558256894010) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 13959454800) (lf 3195149) (lf 3195149))) (node (node (lf 1843361) (lf 138547525812282) (lf 122060556075056) (lf 1843361)) (node (lf 8117504253868195217548) (lf 126450682740782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 8855464099248444571744) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522875) (lf 12617613324) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3424633) (lf 96766955749396) (lf 1630343)) (node (lf 26941189365801) (lf 136347495268380) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564352197) (lf 9298086853637220974644) (lf 14564352197) (lf 14564352197)) (node (lf 1085498367650955440) (lf 15234924564) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288473613) (lf 3624239109) (lf 120958896783386) (lf 3288473613)) (node (lf 16711622825) (lf 1026938369496236060) (lf 16711622825) (lf 16711622825)) (node (lf 15101272265) (lf 1135032458745249846) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164312) (lf 124809335062566) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563942553) (lf 98964502642695) (lf 846777896021721124) (lf 14563942553)) (node (lf 5973286983) (lf 138546787074092) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 963882478899740748) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227927) (lf 15571116136) (lf 3227927) (lf 3227927))) (node (node (lf 88255274414891845003001860) (lf 1026933971449659397) (lf 13154877508) (lf 88255274414891845003001860)) (node (lf 131405666967751) (lf 963882476215304238) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941731) (lf 9298276031209849946212) (lf 1941731) (lf 1941731)) (node (lf 3457357) (lf 127552744914956) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384581) (lf 3473791) (lf 14765162516) (lf 1384581)) (node (lf 12148170915) (lf 918833285130780700) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070428668052) (lf 1026919679543509044) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007251) (lf 16845553686) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 138546786959365) (lf 999889287967440928) (lf 1543675923)) (node (lf 12685090993) (lf 125352782102556) (lf 12685090993) (lf 12685090993)) (node (lf 139103322218701) (lf 1035940071326974010) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121530463204868280) (lf 138001327259704) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805797015) (lf 138546787041285) (lf 6789194543922755797030) (lf 10805797015)) (node (lf 15638077641) (lf 1135024762163740716) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394310) (lf 1135019264740130892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260711) (lf 990873291277369356) (lf 3260711) (lf 3260711))) (node (node (lf 126455112851590) (lf 1135024762768031830) (lf 122060556255302) (lf 126455112851590)) (node (lf 53331750412365) (lf 1035951066443415598) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389533805) (lf 1022401787203895308) (lf 8389533805) (lf 8389533805)) (node (lf 3342681) (lf 846767998940528654) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 5903633724897170210836) (lf 1335429)) (node (lf 12416589993) (lf 1117019159478976519) (lf 12416589993) (lf 12416589993)) (node (lf 123709085573321) (lf 1008905279020384308) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735143) (lf 1130491476929937422) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476885643) (lf 112159246352412) (lf 120958896750614) (lf 11476885643)) (node (lf 103915996881045) (lf 8456159260) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 8456192054) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 124807187529760) (lf 16980582645) (lf 16980582645))) (node (node (lf 810731505810817156) (lf 136348368306222) (lf 7969876233336327274528) (lf 810731505810817156)) (node (lf 11953940561512800755716) (lf 8456093740) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123709890961617) (lf 1035951066443415610) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162371) (lf 15235317828) (lf 3162371) (lf 3162371))) (node (node (lf 999887088542466190) (lf 126452763508794) (lf 120958896963632) (lf 999887088542466190)) (node (lf 114912724082829) (lf 1008905279020367918) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 8486529212276024311894) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473719) (lf 90169349013516) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155205) (lf 3457393) (lf 7674566191972782178324) (lf 1155205)) (node (lf 11068532859376786292772) (lf 138547525828732) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8855446076609906933904) (lf 7600977391653600460852) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992432) (lf 1022405086275698708) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961448974183116652550) (lf 138546786828293) (lf 846766900234190874) (lf 9961448974183116652550)) (node (lf 66524279136297) (lf 1117004865827602460) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691792317210438467608) (lf 1117010363385823286) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800663) (lf 1022425978070679588) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 1026919680013271092) (lf 1044957170078908448) (lf 5972893717)) (node (lf 127008023060679) (lf 126450682740780) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 131949851967546) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 124809469689944) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 1026932871938015237) (lf 120958897029176) (lf 2617548835)) (node (lf 8707854109071898083468) (lf 8456159278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909421) (lf 9150666047623862812768) (lf 909421) (lf 909421)) (node (lf 3195205) (lf 8560172032700990390284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204817) (lf 3219847) (lf 936852086518841364) (lf 204817)) (node (lf 62125695688721) (lf 3624255516) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832836805) (lf 8855401024664405458996) (lf 14832836805) (lf 14832836805)) (node (lf 958547) (lf 1022407285433204758) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 9060171820) (lf 108861986488346) (lf 5436219409)) (node (lf 172627285393434) (lf 1135024762163740700) (lf 172627285393434) (lf 172627285393434)) (node (lf 16711884953) (lf 1135033558256894006) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456473) (lf 16845684774) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1946378259) (lf 113254932594695) (lf 120958896865316) (lf 1946378259)) (node (lf 7047028805) (lf 1008918473160097836) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 9298167931624653324364) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195163) (lf 7674485122781442850828) (lf 3195163) (lf 3195163))) (node (node (lf 8412526037914533249156) (lf 1080977169327194190) (lf 120960776110168) (lf 8412526037914533249156)) (node (lf 131405666967695) (lf 112158642372654) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958115) (lf 9298240003512342544486) (lf 1958115) (lf 1958115)) (node (lf 3440975) (lf 6124994650483552600078) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646737) (lf 9060139013) (lf 84672461881366) (lf 1646737)) (node (lf 29140480991253) (lf 1026919677798285340) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 1035926878798266420) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023635) (lf 138001327013914) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 8926511148) (lf 91270202834976) (lf 10403094675)) (node (lf 103366442483872) (lf 126452293746716) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321431) (lf 112158642372666) (lf 15101321431) (lf 15101321431)) (node (lf 208915598835820) (lf 1022435875017654328) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10805764239) (lf 8926511158) (lf 999900283486535718) (lf 10805764239)) (node (lf 630859) (lf 1135030259721961516) (lf 630859) (lf 630859)) (node (lf 9076870067985174806694) (lf 963883578411368526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 6493947545257412608012) (lf 3457325) (lf 3457325))) (node (node (lf 3288670247) (lf 1026943869403299936) (lf 118761215164496) (lf 3288670247)) (node (lf 62128917192783) (lf 1080989262411497518) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693645) (lf 1022418279878557708) (lf 7315693645) (lf 7315693645)) (node (lf 3473755) (lf 7969786151448175050766) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 7305793436785970806798) (lf 90119)) (node (lf 7046766629) (lf 1035953265466703877) (lf 14765719640) (lf 7046766629)) (node (lf 53331750395921) (lf 1135033558256893998) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177957) (lf 124809334849548) (lf 16175177957) (lf 16175177957))) (node (node (lf 1138699) (lf 9060057116) (lf 999887088273063958) (lf 1138699)) (node (lf 11363716796102272647188) (lf 98964502642716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511405016791359471638) (lf 1116991672091082804) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 138003608715290) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 9060139054) (lf 96767761055776) (lf 14161207443)) (node (lf 13624713411) (lf 136347898544156) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 1117005965339246650) (lf 53332287299617) (lf 53332287299617)) (node (lf 139104127525053) (lf 138001864163396) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826977) (lf 112159246352442) (lf 108862791794726) (lf 1826977)) (node (lf 13758980235) (lf 1080990361923141676) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243881) (lf 1035941172449427534) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 84671790792716) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3309929) (lf 6125012668180596998164) (lf 1204363)) (node (lf 3959791659) (lf 126452897923174) (lf 3959791659) (lf 3959791659)) (node (lf 123709085556937) (lf 98964502659124) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449731119) (lf 124807187382286) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217805837) (lf 123154362794012) (lf 118757322850326) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 125351036928028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1135019264605519926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072821) (lf 124809335013408) (lf 2072821) (lf 2072821))) (node (node (lf 10256777044238889312262) (lf 98964972421172) (lf 7969885240535582031904) (lf 10256777044238889312262)) (node (lf 15369609413) (lf 963869282075574316) (lf 15369609413) (lf 15369609413)) (node (lf 8302034753247350751392) (lf 1035953265466703930) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3383707) (lf 1044959921408114758) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164750401552) (lf 131948912001031) (lf 8560172052492199690288) (lf 10625756950164750401552)) (node (lf 114912724033677) (lf 98964502642734) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 1035945570495938646) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277113) (lf 999895883695128588) (lf 3277113) (lf 3277113)))) (node (node (node (lf 122887) (lf 3424627) (lf 90169885884436) (lf 122887)) (node (lf 26941189349391) (lf 112155286667292) (lf 26941189349391) (lf 26941189349391)) (node (lf 679955) (lf 9150503893848021368884) (lf 679955) (lf 679955)) (node (lf 132507057856721) (lf 1022425976996937748) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927820697673220230) (lf 8455946247) (lf 7674638252865355120666) (lf 927820697673220230)) (node (lf 11511308765289750265880) (lf 1026933971449659420) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14564384969) (lf 1080987063388209206) (lf 14564384969) (lf 14564384969)) (node (lf 16712130791) (lf 16845668388) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780631) (lf 1080962875541815348) (lf 91270471270436) (lf 10805780631)) (node (lf 8486430125394151096454) (lf 112155286781996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 8855365009061525962828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 127558584336488) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 1117004866700378188) (lf 999913478834225208) (lf 11476983971)) (node (lf 100949364581849158054887438) (lf 125351036928046) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 909387) (lf 1135030259856408672) (lf 909387) (lf 909387)) (node (lf 3211591) (lf 999917873928011788) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1106053) (lf 3473789) (lf 999906879348441108) (lf 1106053)) (node (lf 16174686377) (lf 126450682675228) (lf 16174686377) (lf 16174686377)) (node (lf 16443449493) (lf 8486511179185817124916) (lf 16443449493) (lf 16443449493)) (node (lf 811091) (lf 1022425977131155478) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 117656804573228) (lf 14765211674) (lf 11879456909)) (node (lf 16912982196) (lf 1117015860944044060) (lf 16912982196) (lf 16912982196)) (node (lf 23220338762) (lf 1135043453861691446) (lf 23220338762) (lf 23220338762)) (node (lf 136905641107641) (lf 124809335144496) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18143888236565) (lf 125353251864630) (lf 107763145932836) (lf 18143888236565)) (node (lf 14027399367) (lf 112158642372652) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777095) (lf 8855473095452583051340) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490077) (lf 6051198665889813790732) (lf 3490077) (lf 3490077))) (node (node (lf 30239724199971) (lf 113258758389838) (lf 108864805060676) (lf 30239724199971)) (node (lf 8781650092566125297862) (lf 113258154016814) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859755) (lf 9298276037806919712880) (lf 1859755) (lf 1859755)) (node (lf 3424599) (lf 6493974567954688507918) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 108861181181966) (lf 286731)) (node (lf 11342766245) (lf 1117018060839911524) (lf 1818844) (lf 11342766245)) (node (lf 101553310987325458780586000) (lf 131949851967534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 9396051980) (lf 15906676941) (lf 15906676941))) (node (node (lf 2885902347) (lf 98965106622492) (lf 7305658333195195957270) (lf 2885902347)) (node (lf 103915996995749) (lf 117653515976732) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881991) (lf 117653516009526) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 1022407286104293408) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 112159112134702) (lf 936852087324147744) (lf 1220629)) (node (lf 8338874188302428700867) (lf 3892690988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 1026938369496236090) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548160517701820) (lf 14765490275) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269903) (lf 113258757996602) (lf 14765309990) (lf 1269903)) (node (lf 1679437) (lf 1117024657037197356) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 9298276019115222040654) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 846764700271378444) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3457387) (lf 7674539170375017906196) (lf 1597587)) (node (lf 3959775243) (lf 131949851967495) (lf 3959775243) (lf 3959775243)) (node (lf 132505178579089) (lf 1008905279020417076) (lf 132505178579089) (lf 132505178579089)) (node (lf 131957436235982) (lf 124809334865934) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000834017453136398098436) (lf 125353386082332) (lf 127553416003606) (lf 81000834017453136398098436)) (node (lf 11437512781245968695334) (lf 138546787074076) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9076798001593970114710) (lf 1080977167783411766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007221) (lf 15235022880) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 918833285130780677) (lf 7969930276531855818784) (lf 1253401)) (node (lf 56630151028807) (lf 1116991671687872556) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013430876934635680) (lf 125352782102586) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260681) (lf 124809335406672) (lf 3260681) (lf 3260681))) (node (node (lf 15100813465) (lf 138546787074053) (lf 990906279042613296) (lf 15100813465)) (node (lf 121509793800333) (lf 117653515976750) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803241) (lf 1117010363788755030) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440955) (lf 101164465455116) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1171591) (lf 3252619) (lf 6789194534027151147028) (lf 1171591)) (node (lf 11142328842871013457934) (lf 125351036813340) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14430134467) (lf 8486430114392524308532) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 124809469132820) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473615) (lf 98959536521221) (lf 101165404979226) (lf 3288473615)) (node (lf 16711622837) (lf 1135020364117164060) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 1035953265466703926) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 1022424878693253158) (lf 2039929) (lf 2039929))) (node (node (lf 12416393365) (lf 1135006071204577332) (lf 999895885305741348) (lf 12416393365)) (node (lf 1646665) (lf 126450682773548) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 8855401037858544992332) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326229) (lf 1818723) (lf 3326229) (lf 3326229))) (node (node (lf 55528357437477) (lf 112158642372615) (lf 14765457464) (lf 55528357437477)) (node (lf 122609573945547) (lf 138546787074094) (lf 122609573945547) (lf 122609573945547)) (node (lf 614443) (lf 9150666049822886068324) (lf 614443) (lf 614443)) (node (lf 3375437) (lf 14765096972) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646727) (lf 3383707) (lf 114359142055956) (lf 1646727)) (node (lf 3691421747) (lf 8456093724) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691524) (lf 8486529193584326639668) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023669) (lf 124809469149206) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 126452763508780) (lf 6789140497428692369440) (lf 14027202705)) (node (lf 1515697) (lf 1080989262411497500) (lf 1515697) (lf 1515697)) (node (lf 190221015138330) (lf 963882476215304250) (lf 190221015138330) (lf 190221015138330)) (node (lf 1121531563521802424) (lf 15235153968) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279039888305635348) (lf 131950321729590) (lf 122060555976740) (lf 1279039888305635348)) (node (lf 14564270277) (lf 113258154016812) (lf 14564270277) (lf 14564270277)) (node (lf 135805726941383) (lf 1080976069211586636) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277089) (lf 846758103201513484) (lf 3277089) (lf 3277089))) (node (node (lf 92370185240710) (lf 1080981567239487574) (lf 14899773508) (lf 92370185240710)) (node (lf 8781650092566125265038) (lf 1135024762163740718) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023323630321834) (lf 1022395190134030348) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3211609) (lf 87970459942926) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 14765113358) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 125353386295396) (lf 11879653541) (lf 11879653541)) (node (lf 123709085573325) (lf 98959939256372) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523751535) (lf 1022399588314824718) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624254603) (lf 9060171804) (lf 96767089967126) (lf 13624254603)) (node (lf 103916265447573) (lf 131948911968284) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 131948912001078) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 1130500274231050272) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836931263069331460) (lf 125353251864622) (lf 12617777184) (lf 10182836931263069331460)) (node (lf 11953832472922519257092) (lf 126450682675244) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025179345) (lf 1135024762163740730) (lf 123710025179345) (lf 123710025179345)) (node (lf 25636626550) (lf 1859772) (lf 25636626550) (lf 25636626550))) (node (node (lf 14966513807) (lf 125353251864634) (lf 999900284157624368) (lf 14966513807)) (node (lf 12249124497688531386380) (lf 138546921832492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404901) (lf 8855446079352376918102) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506485) (lf 846766899294666764) (lf 3506485) (lf 3506485)))) (node (node (node (lf 172037) (lf 3375473) (lf 6493974571253223391252) (lf 172037)) (node (lf 26941055082509) (lf 136348368355448) (lf 26941055082509) (lf 26941055082509)) (node (lf 8265082710607389065360) (lf 1116991671687921716) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722499121) (lf 16845488142) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112159649513604) (lf 136348368306204) (lf 846764701210902554) (lf 112159649513604)) (node (lf 31339772813353) (lf 1008918473160097820) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348761) (lf 1026938369496236086) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147479) (lf 1022418281489170468) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 927840488210939956) (lf 118757993938976) (lf 5972893719)) (node (lf 98531217821732469624815622) (lf 113254932594732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 126452293746746) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 15235416144) (lf 3244301) (lf 3244301))) (node (node (lf 15100813465) (lf 8926511162) (lf 14765391920) (lf 15100813465)) (node (lf 8707800064226900869260) (lf 131948911968302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150634525732254580904) (lf 1026943868799320160) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3350935) (lf 7969876222341210996748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204807) (lf 3449251) (lf 7969822183543728963604) (lf 204807)) (node (lf 26941189365777) (lf 138546786959388) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564352149) (lf 927840487741177908) (lf 14564352149) (lf 14564352149)) (node (lf 1085497268139327664) (lf 16845537300) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435957261) (lf 8925921324) (lf 122058408411162) (lf 5435957261)) (node (lf 16711622809) (lf 1035945568885194780) (lf 16711622809) (lf 16711622809)) (node (lf 16711950553) (lf 125352782102582) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164280) (lf 124809469280294) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14564139161) (lf 8925954102) (lf 990893084097576996) (lf 14564139161)) (node (lf 7047028807) (lf 8456192044) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 8412724216084984234060) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 5903597691702104670220) (lf 3277079) (lf 3277079))) (node (node (lf 125906229436579) (lf 1026933973664432206) (lf 13289095238) (lf 125906229436579)) (node (lf 114912858267791) (lf 1008918473160097838) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056429) (lf 1117018060370149476) (lf 2056429) (lf 2056429)) (node (lf 3490125) (lf 999880490666328078) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646725) (lf 3506559) (lf 1044957169273602068) (lf 1646725)) (node (lf 12148170899) (lf 927840484519739420) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269451923604) (lf 8855473082258443518004) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007219) (lf 1022405086678351898) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 138547391594540) (lf 90170691190816) (lf 1812111379)) (node (lf 12685090977) (lf 1080990361923141660) (lf 12685090977) (lf 12685090977)) (node (lf 16980353229) (lf 1080976068271767610) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 1022424879901212728) (lf 2072827) (lf 2072827))) (node (node (lf 10805797007) (lf 138547391594550) (lf 8560081975002093977638) (lf 10805797007)) (node (lf 15638143177) (lf 117656200593452) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394278) (lf 8855401038958056620110) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309863) (lf 81373255860236) (lf 3309863) (lf 3309863))) (node (node (lf 126455045701766) (lf 1135024762902249558) (lf 14765572166) (lf 126455045701766)) (node (lf 62127843434573) (lf 1080987063388209198) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194637) (lf 1022405085738827788) (lf 7584194637) (lf 7584194637)) (node (lf 3359067) (lf 7305658328797149446158) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 6789077440436839301140) (lf 1138823)) (node (lf 15637815465) (lf 1135033558256893957) (lf 15637815465) (lf 15637815465)) (node (lf 132505178595529) (lf 1035926877187260468) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927759) (lf 1022407284896333838) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624369291) (lf 113258757996572) (lf 12617695254) (lf 13624369291)) (node (lf 6936804533563976614036) (lf 112155286781980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 927853678659469366) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114405) (lf 1022424878290599968) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 138547391594542) (lf 999906880153747488) (lf 1237015)) (node (lf 13758931139) (lf 98959670804524) (lf 13758931139) (lf 13758931139)) (node (lf 123709890961569) (lf 1080987063388209210) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260675) (lf 16845930564) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 126450682773511) (lf 122058408591408) (lf 1318945)) (node (lf 121509793849541) (lf 1026919677798285358) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789404841) (lf 9298185951520720978006) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506487) (lf 6494001588452941152268) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1220741) (lf 3482023) (lf 7969714097152671875092) (lf 1220741)) (node (lf 90673421184014633310388236) (lf 3087368220) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8855446076609772716176) (lf 7896125296833490157620) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510795824) (lf 1022407285298987028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961593089371192508422) (lf 138546786828295) (lf 999889287564787738) (lf 9961593089371192508422)) (node (lf 66524279136281) (lf 1135019264605519900) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900403601495359512) (lf 1135024762163740726) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800631) (lf 1022435873675477028) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825475609) (lf 1026919677798285319) (lf 14899478560) (lf 3825475609)) (node (lf 118211393151171) (lf 131948911968300) (lf 118211393151171) (lf 118211393151171)) (node (lf 64328477483045) (lf 1135043453861691450) (lf 64328477483045) (lf 64328477483045)) (node (lf 3244303) (lf 1044959922616074328) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 1026932874152804428) (lf 12617973816) (lf 2885984291)) (node (lf 1695823) (lf 112155286781998) (lf 1695823) (lf 1695823)) (node (lf 893027) (lf 9298240000213807661152) (lf 893027) (lf 893027)) (node (lf 3227973) (lf 107761535320076) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598033) (lf 3375485) (lf 972880883537870868) (lf 598033)) (node (lf 62125695672361) (lf 3892690972) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443482329) (lf 9150548929844295155764) (lf 16443482329) (lf 16443482329)) (node (lf 958515) (lf 1022408384944848918) (lf 958515) (lf 958515))) (node (node (lf 9731956877) (lf 112159112134700) (lf 114359544709146) (lf 9731956877)) (node (lf 172627285327898) (lf 117656200593436) (lf 172627285327898) (lf 172627285327898)) (node (lf 136904298930377) (lf 126452293746742) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456441) (lf 1022418282294476848) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959660571) (lf 113258757996598) (lf 122058408493092) (lf 3959660571)) (node (lf 5973352521) (lf 1026932871938015276) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 1008918475173527628) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277083) (lf 990869992742436876) (lf 3277083) (lf 3277083))) (node (node (lf 1026919682161262724) (lf 1135020364721520718) (lf 14497054808) (lf 1026919682161262724)) (node (lf 122609439695047) (lf 963883575726948398) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056431) (lf 1080990362862747750) (lf 2056431) (lf 2056431)) (node (lf 3457359) (lf 7305586271203111387150) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384601) (lf 136348368306183) (lf 6125039690877872898070) (lf 1384601)) (node (lf 31339638464533) (lf 1035926877187244060) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 9150666023434607001652) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 1022425977399590938) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 8456077319) (lf 6789194540624220913696) (lf 12013707411)) (node (lf 1597507) (lf 1117024657037197340) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 963883575726948410) (lf 15101321423) (lf 15101321423)) (node (lf 25502392436) (lf 124809469427768) (lf 25502392436) (lf 25502392436))) (node (node (lf 1319063) (lf 8456159239) (lf 8560118003799113007142) (lf 1319063)) (node (lf 647243) (lf 123153758814252) (lf 647243) (lf 647243)) (node (lf 1908841) (lf 1008919574685155406) (lf 1908841) (lf 1908841)) (node (lf 3506477) (lf 6789095450437302304780) (lf 3506477) (lf 3506477))) (node (node (lf 3825541159) (lf 1035951068658057312) (lf 122060556337232) (lf 3825541159)) (node (lf 53331750412305) (lf 1117018059967332398) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315693613) (lf 124807187365900) (lf 7315693613) (lf 7315693613)) (node (lf 3490139) (lf 96766553096206) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155655) (lf 3473761) (lf 8560172033800502018062) (lf 155655)) (node (lf 3825606697) (lf 1035953267547095140) (lf 14899937368) (lf 3825606697)) (node (lf 62127843418129) (lf 126452293746734) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 124809469067276) (lf 16980517101) (lf 16980517101))) (node (node (lf 1006739467) (lf 8925855772) (lf 87970996813846) (lf 1006739467)) (node (lf 103916265447603) (lf 3892756508) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419007622332438) (lf 1135006070600597556) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 1044959918455324698) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 3892690949) (lf 7969822190140798730272) (lf 12013756563)) (node (lf 14161584323) (lf 138546921832476) (lf 14161584323) (lf 14161584323)) (node (lf 193520556769360) (lf 1135020364117164090) (lf 193520556769360) (lf 193520556769360)) (node (lf 1139548161054703836) (lf 124807858847814) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403111055) (lf 113254932627461) (lf 114360350015526) (lf 10403111055)) (node (lf 13893198019) (lf 1117019159478976556) (lf 13893198019) (lf 13893198019)) (node (lf 66527500754985) (lf 9150666037728258162766) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178801) (lf 6125039685380314759180) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3359083) (lf 6493947549655459119124) (lf 1335435)) (node (lf 3154468899) (lf 1135039056419192944) (lf 3154468899) (lf 3154468899)) (node (lf 132505178579145) (lf 918833285130829876) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 1022425976594284558) (lf 16175194343) (lf 16175194343))) (node (node (lf 80999653353768227677749252) (lf 125351036682245) (lf 122060555862038) (lf 80999653353768227677749252)) (node (lf 9002857885867424645268) (lf 126450682773532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 112158642372662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549813) (lf 124809469231136) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 98965106638900) (lf 999907979665391648) (lf 14429659287)) (node (lf 8412634141899923931268) (lf 1008905279020367916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764448) (lf 1080989262411497530) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178761) (lf 15235334214) (lf 3178761) (lf 3178761))) (node (node (lf 1297089471455625232) (lf 131950455947322) (lf 107763951239216) (lf 1297089471455625232)) (node (lf 130306960662733) (lf 3892756526) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899593) (lf 9298239994716249522262) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309881) (lf 96766418878476) (lf 3309881) (lf 3309881)))) (node (node (node (lf 188423) (lf 3473779) (lf 6789149498030877360148) (lf 188423)) (node (lf 26941189316623) (lf 113254932512796) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 918833288486420532) (lf 1761491) (lf 1761491)) (node (lf 132507057660081) (lf 1022431474555158548) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187857) (lf 9060728860) (lf 999895884634652698) (lf 1187857)) (node (lf 11511308765289616048152) (lf 1035941170838618140) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885015) (lf 1117015860944044086) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 1022418281623388198) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393367) (lf 1080962874132037639) (lf 6789194542823244169252) (lf 12416393367)) (node (lf 8486466154191170060422) (lf 117653516009516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 9150512914241415659596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 1859804) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 1135019265209892940) (lf 114361557975096) (lf 12013854883)) (node (lf 12322920481182758551566) (lf 126450682773550) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 909355) (lf 9150621013826612281444) (lf 909355) (lf 909355)) (node (lf 3227975) (lf 118756651761676) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 3506557) (lf 107762072190996) (lf 1187975)) (node (lf 16174686353) (lf 131948911902748) (lf 16174686353) (lf 16174686353)) (node (lf 16443482309) (lf 8855446060660679245876) (lf 16443482309) (lf 16443482309)) (node (lf 811059) (lf 1022431474689376278) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 123154362794028) (lf 14899429402) (lf 14026940557)) (node (lf 1548473) (lf 1135030259721961500) (lf 1548473) (lf 1548473)) (node (lf 23220338714) (lf 136347898544182) (lf 23220338714) (lf 23220338714)) (node (lf 136904835801273) (lf 124809469362224) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888236557) (lf 125351036895239) (lf 108862657576996) (lf 18143888236557)) (node (lf 14564270279) (lf 963883575726948396) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 9150621000632472748108) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178785) (lf 6124985642184786214924) (lf 3178785) (lf 3178785))) (node (node (lf 56628540203047) (lf 1008923973335646294) (lf 114362363281476) (lf 56628540203047)) (node (lf 8191291231262545068174) (lf 1008923970718318638) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056395) (lf 1117024657439916144) (lf 2056395) (lf 2056395)) (node (lf 3473751) (lf 6789122473134578204686) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 114358739402766) (lf 548875)) (node (lf 11879653543) (lf 1117018059967332359) (lf 15571058792) (lf 11879653543)) (node (lf 101553901283135817486237712) (lf 1135043453861691438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484301) (lf 15234859020) (lf 16980484301) (lf 16980484301))) (node (node (lf 9597722763) (lf 9060139036) (lf 7969741119849947774998) (lf 9597722763)) (node (lf 103915996995733) (lf 123151745204252) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653084887) (lf 123151745237046) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389599349) (lf 1022408385615937568) (lf 8389599349) (lf 8389599349))) (node (node (lf 83417800140907063963435012) (lf 117656670355502) (lf 972880884343177248) (lf 83417800140907063963435012)) (node (lf 1613893) (lf 112155286683692) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 1035945568885194810) (lf 123710025212121) (lf 123710025212121)) (node (lf 9335178535360133824700) (lf 15235514556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966546575) (lf 117653516009477) (lf 14899527718) (lf 14966546575)) (node (lf 42336231399437) (lf 131949851967532) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 1117005965742243918) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 7674566187574735667212) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3506539) (lf 990876590349172756) (lf 1597603)) (node (lf 11476942986) (lf 131950456062064) (lf 11476942986) (lf 11476942986)) (node (lf 132506252353737) (lf 1026919677798334516) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 124809469083662) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787531) (lf 126450682527749) (lf 6125039693076896153626) (lf 112709673787531)) (node (lf 11437512781245968695318) (lf 8456192028) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1777753) (lf 1135020364117164086) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 16845635616) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 918833288956182580) (lf 990906277968871456) (lf 1677910037)) (node (lf 56630687948871) (lf 98964502642732) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 1080990361923141690) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 124809469624400) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 138547391594554) (lf 114361021104176) (lf 1319057)) (node (lf 130306960629901) (lf 123151745204270) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579048063176) (lf 1135024762298269782) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473723) (lf 120958896668684) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3375481) (lf 7674638249566820237332) (lf 1237127)) (node (lf 11142328842320922066958) (lf 126450682658844) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 8855364995867386429492) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 138003608666132) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957263) (lf 98964972404780) (lf 936852086921494554) (lf 5435957263)) (node (lf 136901614280873) (lf 113258154016796) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509721) (lf 1080989262411497526) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528306077785) (lf 1022425978204897318) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563877013) (lf 98964502642693) (lf 8560081973902582349860) (lf 14563877013)) (node (lf 4899528773) (lf 131948912001068) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 9150548943038434689100) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 1859806) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 963883579015348302) (lf 1044957171689521208) (lf 55528894341157)) (node (lf 114912858300559) (lf 8456192046) (lf 114912858300559) (lf 114912858300559)) (node (lf 13355938164704931299370) (lf 9298240002412830916708) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3391821) (lf 1044957168736731148) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1187973) (lf 3408255) (lf 118757188632596) (lf 1187973)) (node (lf 3959857203) (lf 98959670804508) (lf 3959857203) (lf 3959857203)) (node (lf 990910679371776148) (lf 8855464075059188760628) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056437) (lf 1044959918186889238) (lf 2056437) (lf 2056437))) (node (node (lf 7674638256168252850316) (lf 131950321729580) (lf 846766900636844064) (lf 7674638256168252850316)) (node (lf 1515681) (lf 1117018059967332380) (lf 1515681) (lf 1515681)) (node (lf 15101305037) (lf 1008918473160097850) (lf 15101305037) (lf 15101305037)) (node (lf 9187586568371679461560) (lf 16845766704) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1279038238836817932) (lf 131950455947318) (lf 14765293604) (lf 1279038238836817932)) (node (lf 15638012101) (lf 1080981565829988396) (lf 15638012101) (lf 15638012101)) (node (lf 135805726941351) (lf 9298276018015710412876) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195173) (lf 7231790286609372577804) (lf 3195173) (lf 3195173))) (node (node (lf 1035920284480454790) (lf 1080981567373705302) (lf 127556503011396) (lf 1035920284480454790)) (node (lf 8781650092016033906830) (lf 117656200593454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 1022398488668962828) (lf 1941613) (lf 1941613)) (node (lf 3227993) (lf 999889286759481358) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 14899331086) (lf 1138821)) (node (lf 12416524453) (lf 1080990363332509798) (lf 12416524453) (lf 12416524453)) (node (lf 132505178595533) (lf 918833285130797108) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211023) (lf 1022401787338113038) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403045515) (lf 112155286536197) (lf 7969822184643240591382) (lf 10403045515)) (node (lf 101716973625493) (lf 136347495350300) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 136347495383094) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 1022418281220735008) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925139) (lf 131950321729582) (lf 7305793446681575456800) (lf 12147925139)) (node (lf 97926681079912863791333380) (lf 136347495284780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179297) (lf 117656200593466) (lf 123710025179297) (lf 123710025179297)) (node (lf 25636626542) (lf 2056380) (lf 25636626542) (lf 25636626542))) (node (node (lf 1826967) (lf 125353386082362) (lf 8560118009296671146032) (lf 1826967)) (node (lf 12249124496039062568972) (lf 98959670804526) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835916005) (lf 9298167937122211463254) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408183) (lf 7231862344203410636812) (lf 3408183) (lf 3408183)))) (node (node (node (lf 303109) (lf 3408241) (lf 6789122476433113088020) (lf 303109)) (node (lf 59926672416781) (lf 138546921832453) (lf 59926672416781) (lf 59926672416781)) (node (lf 8855378520966094717072) (lf 1135006070465839156) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129454063665) (lf 1022399588717477908) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112159850864772) (lf 136347495137287) (lf 7674566195271317061658) (lf 112159850864772)) (node (lf 31339772813337) (lf 1026932871938015260) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769417) (lf 1035945568885194806) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147447) (lf 124807187562532) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 927840484519739399) (lf 122060555943968) (lf 2214797333)) (node (lf 98531217821735768226848774) (lf 117653515976748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859779) (lf 1117024657037197370) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 16846028880) (lf 3260685) (lf 3260685))) (node (node (lf 15100813457) (lf 9060728890) (lf 14899609648) (lf 15100813457)) (node (lf 8707854109071898132620) (lf 136347495350318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579047833768) (lf 9298194964217533874272) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3547567) (lf 990899679556829196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335879) (lf 3473785) (lf 999900282278576148) (lf 335879)) (node (lf 62125695688749) (lf 8456077340) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832787653) (lf 8265105214304626065460) (lf 14832787653) (lf 14832787653)) (node (lf 974965) (lf 1022405086409916438) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 3892674565) (lf 12617728026) (lf 3288604689)) (node (lf 1116994424494424216) (lf 1080981565829988380) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101272217) (lf 1080990361923141686) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466033208) (lf 1044959919260631078) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822190145161576596) (lf 9060171830) (lf 999900283352317988) (lf 7969822190145161576596)) (node (lf 5436416069) (lf 927853678659469356) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 8855446073854818779212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293463) (lf 6493893502061884063756) (lf 3293463) (lf 3293463))) (node (node (lf 810740302977712260) (lf 1035941173053407310) (lf 122059750867024) (lf 810740302977712260)) (node (lf 131406606508239) (lf 1026932871938015278) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941707) (lf 1135032458879664228) (lf 1941707) (lf 1941707)) (node (lf 3359055) (lf 81373390077966) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1253521) (lf 3539327) (lf 14899380244) (lf 1253521)) (node (lf 98968060313746) (lf 963869282075574300) (lf 98968060313746) (lf 98968060313746)) (node (lf 1098999269854576788) (lf 9150620987438333214772) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2056439) (lf 1022418280818081818) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 138547525812268) (lf 6789149504627947126816) (lf 1812127763)) (node (lf 12685025441) (lf 1117019159478976540) (lf 12685025441) (lf 12685025441)) (node (lf 138553499295948) (lf 1117004865827602490) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 1022425979412856888) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 138547525812278) (lf 96768163708966) (lf 1319067)) (node (lf 1663051) (lf 1080987063388209196) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 9150548944137946316878) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375405) (lf 82472767504396) (lf 3375405) (lf 3375405))) (node (node (lf 1384489) (lf 117656670683222) (lf 14899789894) (lf 1384489)) (node (lf 53331750412361) (lf 1135030259721961518) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194605) (lf 1022407284762116108) (lf 7584194605) (lf 7584194605)) (node (lf 3391835) (lf 91268994875406) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 999881590580625428) (lf 1204359)) (node (lf 15637881001) (lf 1135033558861054054) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353743) (lf 1080962874132054068) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449927727) (lf 1022408384407977998) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 117656804573212) (lf 107762206408726) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 113254932627484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 963882476215304246) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040053) (lf 1022425977802244128) (lf 2040053) (lf 2040053))) (node (node (lf 10256632912558071889926) (lf 138547525812270) (lf 8560172043696106668064) (lf 10256632912558071889926)) (node (lf 125907840311491) (lf 98959939239980) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 1117015860944044090) (lf 123709890896033) (lf 123709890896033)) (node (lf 3416479) (lf 1022431477910601798) (lf 3416479) (lf 3416479))) (node (node (lf 53328528777241) (lf 126452897726522) (lf 12617908272) (lf 53328528777241)) (node (lf 121509793849485) (lf 1080962874132037678) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835915977) (lf 1026938371241181270) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522871) (lf 999890386136907788) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1351813) (lf 3506545) (lf 999887088138846228) (lf 1351813)) (node (lf 11068532859376786292748) (lf 98959536521244) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728595) (lf 8265060178308352278580) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 1022418280415428628) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81605370723237347941498886) (lf 138547525812252) (lf 90170288537626) (lf 81605370723237347941498886)) (node (lf 66524279119897) (lf 112158642372636) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297584074776) (lf 117656200593462) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 124809469263908) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 1035926877187244037) (lf 127554087092256) (lf 5972959257)) (node (lf 127008023044291) (lf 136347495350316) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 136347898544186) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260687) (lf 14496325720) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 1035940071326973957) (lf 999906881764360248) (lf 11208532131)) (node (lf 44535523106831) (lf 113254932627502) (lf 44535523106831) (lf 44535523106831)) (node (lf 893003) (lf 1080987064327864416) (lf 893003) (lf 893003)) (node (lf 3260741) (lf 108861046964236) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335897) (lf 3391869) (lf 122058408362004) (lf 335897)) (node (lf 11215841098488869093392) (lf 113254932529180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832836757) (lf 9298122882434240004148) (lf 14832836757) (lf 14832836757)) (node (lf 974947) (lf 1022418280549646358) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 112159246352428) (lf 999917874867535898) (lf 11879456911)) (node (lf 1414162721943142426) (lf 1026943867054456860) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930329) (lf 1117024657037197366) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775325369) (lf 124807187660848) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959644171) (lf 117656670355510) (lf 12617809956) (lf 3959644171)) (node (lf 7047094345) (lf 1035940071326973996) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 8486529206778466173004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375389) (lf 78074720927756) (lf 3375389) (lf 3375389))) (node (node (lf 1026919682362613892) (lf 1135020364855738446) (lf 1802428) (lf 1026919682362613892)) (node (lf 131406606491847) (lf 1008919572671741998) (lf 131406606491847) (lf 131406606491847)) (node (lf 1958091) (lf 9298276032309361573990) (lf 1958091) (lf 1958091)) (node (lf 3490127) (lf 82472901722126) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646745) (lf 138547525812229) (lf 6493974572352735019030) (lf 1646745)) (node (lf 11363446580124630417428) (lf 1080962874132037660) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 47834326425623) (lf 9298239976024551850036) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056419) (lf 1022431474957811738) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 9060728876) (lf 7674638256163890004000) (lf 14161191059)) (node (lf 4765294659) (lf 1135039055815114780) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 1008919572671742010) (lf 14967038159) (lf 14967038159)) (node (lf 25502392428) (lf 1044959920468590648) (lf 25502392428) (lf 25502392428))) (node (node (lf 14966595735) (lf 9060728886) (lf 101166210285606) (lf 14966595735)) (node (lf 614467) (lf 1080989262411497516) (lf 614467) (lf 614467)) (node (lf 62129454243941) (lf 8486529207877977800782) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522861) (lf 846761401736445964) (lf 3522861) (lf 3522861))) (node (node (lf 7046766631) (lf 1135030260326170720) (lf 14765654096) (lf 7046766631)) (node (lf 62127843434513) (lf 125352782102574) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389501005) (lf 1022425976460066828) (lf 8389501005) (lf 8389501005)) (node (lf 3539291) (lf 7305739393590442262542) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p35083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc40ae8dd70d0219dc0c881890ffa36749b2c4c7094d1ff635d844109ce1ff440587b110ea0b74972c5c70e3113b61338265010511de16e92df09d911be237867308ed4b7e3d987b70ffd4aee37a92ba9843308461a47e590aa1f9221cc4390fed209e2e7863925be209a610cc211906183c622837b165a08943058c710a5e181c63e85ef190a18542e7882d107a21cc97253638c2a1aec915536182aa086c0768082a6bf0574940535d8f6e1eca610cc2116594d3e41e881c98433084436885d269d4b162e792c50f5d308611287a905b209c4610535b868215ca9acc26b0d154d5e43587a926ab1c4c9a9c66305b14d46939885ca69f17bc37f534d8f9e4d2e43088048faf21b43eb52c98a624b229a4c6950bf24c729a3c32f0ab94bbe40492ee8e13181c384521b8c06029490d5345882e0fa2988c381076120a61b780828fef1fdc4149310a6870df49a0c44109c94cfe3b6933d8e5a018a99dc76b0f4721343d15339843216da3d3c8010f4d4cde2208482a64f130c99347258e4a1dda99ac6090c954cce9618710a66320b42e7532f814a3f4238fc71f10bd4cb61fa863ca58721ac43787250e3e21743fb92c3265716fc37f52d986f617fc96c5329864a0ec2944c80925124bba993c447094d4a263fa87110e4a195c944532590da1fd2977c4e909ce171497752858c421c5a404c86b10de1c9438f885d0fee4a12391c72310114c8e30a927aa5a7180496944ab8892112c01844a5895619ec25253218c4649ea98fc389070e00c298ec6f926371e0498cc6b90c361c4a2b0c5310ac14c5e29a862b06821b242bd5315842608342a853138a6a14e40f7531189ca19942e7530f8e4a209c2e7530d89f614aa380c7010b9e21744368826a6171f54405877ca6131ff490b927aa60f1394982c7230ff94c0e2ff9301a5fa1be497fc85d0e4a1fd44359260a5fb0df431086570cb61c4497dd2f309c94be643087f6a5b717cc30a92db0e214bde1c2838300614bd6274871125e710e43fb52f1a59e21c2977c6610e214bb629b853900614bae35d8710a5d321943e9c83d0fa54b9e2fb83f506f202941ca52e5a4f63082971c63b10be218441b52e1a43e20d296fc86d10694b7634a86f8a5b70dec96cc86f0e3e1fdc435872510ba1be432d84e4a5af185438952d58a661a8c3058550a5a71bfc968c85d0e4a21ac3884781a56621aa390c5310f561ebc38f87210f022064416824f0ac20f042e752cf90aa206a966c22904954b2e11182570495489e91385cea5930cbc2b047e7903a20f43f352c78b9e1fec962c83d105948f691e8718a4d3057493452c389ca196c37e52c184e20b6295fc5c10b9a18f412283c6a57b08a491052bb89e21a9438352b989ca0e543fa886d0f994ade4378710a56b1fd4959c86d10b94ac641e8784a55f0b1403187a50e5b20cc39652ad86060d122b3c0510ace07ba153c03f041a06fc0ed429d853a19d415352ab80a2083c0f652a98e8e4a9e42d876881ff03440d140fd81fe03f434551258912123c3455123a24644941a8912ca2470d4c1ae9122a54b00f40a68082a54715ac1b49298a25306fc0ec511f80a60c241c08342a22f445c894834f223d445e1aa835b222d0f761ee830906854a8631583810bd94a660289298a53f01441088082a53b03ec08d529b81f6053408d529983e200bc1a35297893a1264345529586ca0f4421d529380a60da40415291a27e18dc89940b1807602c23b7c85b0edd4a3e1068051037e07c2946c051041e07ca000c00f000a000403183310e4e1f0e42c87c2884b1094041528b8e4a4a2642e8700a50f1ea43d887250e4621743fe928589ce13a432d92838b7e1c02940c2df0cd213aa93fc6f50c161a8c384527d85a60b54041527b8d7a1c6293cc373010516f62de870110ba1c943d4884105b2172c33545bd8b7a170433582d9108a21543d647d18ef21f4493bd2430b9a0e5a93ac0a51f8149ce43687a8a4e309c435e82e124df492c389526da4ae141a21cc71f10dd10ce219807b0871486e1f983790729485619e80309bb30fcc2854cd795ea335c0ae8d2e99af3774697921b0e4a21745c28225243a376c90a8dd90d6249ac9108cd6a4d71eac3d8871f0e4621bc3fe87110b8a13a2921c603248549a631182290e2e48f692582dca46314bc34c85fd2479485634d8af502ba48c43fe87230f624852918c6f509d20dec9188d64a4cf14cc2a752658ea6213439e52638396094411d52618c420df492fc7110cc2139292ec22505b9496e16682a0a4b30db43745257a43e200a385c6f50e15486e435921aa4ab14cc1928556a4a71a5c928c6010df5493e38a87170cae16ec37d5247a48e1c9442e86fd0cae1974926c71505b6492e437924990c21eaa923c7a910d6491616d86630e29490e0528240a48309bc16c523f8dea1c2291ec1cf0a8d485690a82daa4770fcc28352398b821bea91bc85d0e4a21ac38a52358fea1fdc392871f10ba21bc919c6f90b761c42386c60f0dea13d438652318c1e13d4383522f8e2a21bc38f87f706f6180c916866509c948b6311822324571c4c914c5cf10de489e4308828a44b1a3c911c5ff0df5488613882dea43f21b4435521d8c021bfa90dccd724331af438a52178e4621d290ac27119ad484e1bc832f078516c61148225162d16be2d780810b61) (ReplayFast.packedGroup 6 0x3b5a4a6c94d00c5270643687a905b11fde34f87f6905b189c2ba47f794721fdc4ee86290c960fc420f89ff105a19ec35786c5143e186c388886b10da200c01e804108e612bc283482d8fee2774314864b07e2107c20b86e9098e27cc25789c713fe1fd61bd844109ca1fd443688030a0d206e36384cd0dd11fde020866f1422019400d807311ea1fdc50f86c50c4e07b42ba47f78d7217f448e82230c4225d40f38721258226ba337c5330cdd1fbe40d88550fb519be34e85a10a9d04b6096936b0b3228546ce87ef0c9219bc20b87f7105a393c47d48e3859a0a8a416c5f91c9e4c0447047f7947226bc50f88f513ba089435c861b0bfa0df43fb8861256d19be324803d008216642be852f0d0219dc33789c10bf6238c51c89af143e23d41bd82250d72186c2e7882b105a215441e881b0ff615741948edb06f601bc21a934113e613fc915c4c70945238e01e80410d0219bc34a8473098e393c47d88ed11c60dec35c92352681393e01d803f1c9d3b1641e88129c9f3bbc76282351c2127064e589c12456271a3f7c12d007601049b58599142a179c1da87ef1c9e272c4e0922b91ba1ae4781c61b25a5393e01d80411c9d3b6e26a84729c9f3cdc78e83911c211fbe2978a39135e287c4e386b90c3617ec1bd88f5044a48aa3f3c61b0ab91cae426872b00c507269b98062825b4dfc33786771b3a4dac2d685dd0fce194450a812d1c9e03a42cc857d0a761a0c33f85e90c5e1b3479b8eaf01b21fbc3738267010613440a4814f1caa00d47818f2906a24e240ef8edb251a07229c4c6950bf214bc15181cb0a8a1bec9c1c81110aa218a781ce55006a03641a3802f06063c741ab8edb9ce6011c781813d03de3b6c15581fd255d1fbe79b866f0cee03a475780d90d9a3d0c1ae813f0a0a10443f0884d0fde13029c0c14701054dfe1de8a1526d604b43f38e4f0bba19446ce86770cde099c276927d0dda134426f937e897f069c9c684be81d34dc407486eca54f1fac3a7c8590e9d3ba626f808281d305440744e4f8bba17e42f3804d00a60fa472786e71dd24e04953484390c2210c33553819e6e3ca41df8e34a54f1a0402780530cee12a44e78f4308fa3ca2774c04f1ce5393e2f3804d0bba014c1f4804f1c9e39cc77482ab1e053ba60288eda9c9f2574980897e8fcf4dac6ce8e4f0cee19bc3f386ed0c92244493e4eb9834a3aa69c1875292233d0c77786810cee013c026805100a639cc71a8edb1e5212a4123847d1221382670481111d0b1fb43a3c85b0e8d393e218842d180938261ac84c0980b13dc7a4494da6f61ca2482c76b03511f9e3f3843127011d0613080bb0f1a20043a047e78dce19242d684db01060134028804f1e063bbc7398e351db60aac1238904887303cc090412da6d616642d6857d142a36742ee87e70ca210e433b866f0dda253463c8c051d720384041812d09a2054c0a78e0907b23d42704c0e1018a10d42808085011e025c1c68ee91d0a3aa47278e0901ae059401a80a903461cce9538732980b14bc6098c050c361ae438c8873107a207426384db17da020c9a3842317c53ae64a681f31db638d41238eee98f3137c5c4c431010525362978a3b1442186c35c891f12ee079c9c4855e88734dac37385dd0fce19442cc85ad0afa28546ce82cd05aa14ec0ef843911ee3ae44a644398a76077c29786810cee020c2188423085a4e4c1a48439023a2e2475c8c87270a31e25c4cb89270a2e529c9d393023a10e615993970bfa4e6c75c8c8718f21ae421c4eb9839e0b9c75c539b986e073c76247ab8d721b046744439a732089421c82af0f2f1e5c43087ab05b110e66748ca50c361c641bd8438a73309bc1388c22a72f2d4c5c48b41172a1af4138861b0e320abc438879990aa1e629c9c6810cee4e4a9cac699108b2154422866aa72712a49bf5391909a1fba9c7c7670e73216439c538d8fde4e0e426876a8fcf1f9c9c153858d72186c9c284a8a7134bc438c538586521c64978855ca70719dc33782ed0dd927d69a787ae8fcf4dac32485990b5a15f450a852f1b3a179c2ee84af13ea28ec6f1938f1ea2131c26d8daf0a02020c22080df07d2304c194861f0d7e12043f3855ca6f7216c39949f5a6d619242cc857d142a14bc6ce85e70bba27d426d84eca6e3054c074c0e9010527d6026805314420fa430d86b913be1c64439883d103a4d1c26389f4a6d71774326866f0cee0bb43754d9d8cee177433785ab0c960dc43744a159e2e19bc33b937b0dda4dac6ce85dd142a4e0c9c2865126e24e249c6538f9e92143c7a8538d8cee19bc37686eb0b3213546d8938b8c361ae499953898cde19dc37585ab0b5a1bb42f385dd0a063d44263850104ce020c949804d07d14e1e399885b0ea14e167a4851b098e3d247a88501082e13da9c1c66f0cee4dec9bec4db0dd9285633b866f26f61bb426d936b0cde19dc9bd86eb0b5a16ac9b68a1514261bb42ee937d09da19449c0c423098e4dfe2808f50a6fb285450985dd09be4db427684310ca14dee16682e4a6f31304396c0630e5a1fc29b9d3730e554dde1ae813f0a0a130420993758fde4dce42687e0a6e33cdc2f3804100760ed478e8e11072226f29b7c2f30c994db65098a1501054dae33b85dd0cde168432682f30dd54da60708082a6cf05540414d9d9a562bc40ae8e8b1a56)) (q (ReplayFast.packedGroup 6 0x14c43f348238c324b2a2a1c52f0a85043e01a810e8abb14c42ae41d3806e074a0e8c03703a10c5e01c8316862b00e418a431980720c62055c0330155029e01980a6815300cc05440ad806602b2091c047024504860238120824b011c092411f808e047a089c035022502ee02280ba817f011405f40bd808a02f20f5c04903d507a602481e8822b00d408a431b80720c6a088c03502210cce0258332866b012c19a433180960cc219bc04b066d157e298855e8f9f21843e7480f90c2203a410c86d1055005641980148f7f20cc3df477390661dca39bc8330e6d202e41988228f1720cc3c5473f90661cfa3e4c8330f911f1e42688208f7b21343de4771909a1dc23a9c84d0ea51d2642687488f6f21343e3479f8f6e1e7a3bfc7b70efd1fa640587e88fab202c3ea476590161d9241dc83d2661209641e883a90232154429479190aa1e423e0c85510211ed63da87c08fe71ed43f947e38f6a1f8a3e5c7b50f95200640088248f1b20043c6477590021dd23ddc85b0f751d6e42d875a8e37216438d466b909619aa418c8490cd520be423866a9057210433545cf9062173a398c82f0b9d1cbe41585ce80c71cc403147298e5e018a393c72900c51c763938062802b1c7400a523d8c460574114923c8a8b14bc2a245478a5e151a184c0530611238e35088e2905b14d4416539d882e4e72945c609251504b637a812c8e131bd43844567841e159a9e0c0e501614c562999314a55b014c95653bf8c424baa1eec05307b944a61069128a53700f494d52a384264a8a94ec03d25394ef604880b083db01440f641f180a207c20fac05103e90d1e02983468697014c1a5434580a60d121a1c05306850d26029834883e701440f941d9807e076205ac03b01690c3629b830c823700f408d40c5809a03122bdc5350af504ae027812a816700ec05940b7807602da2a8c5330aa1155629985548af314d42bc45778a6a15da2bac5350ae915ce29a857283af00fc0eb41df807e077a0edc03f03b5077601f81dc864f010419345538a66154a2abc5330aad1c3e37a870e8e0f1bd4383534b807e4d2a337c6050cdd4c4e02893128e371c6c00a53bb8d3e1baa42fc6d310a2218442f86f8889f1a2c0859216889b11342278030a77344549dbd1d90a0a477290bc5e5242d382609d80391c11485e2f1809f25d91f7e1e6851108691c6630d855e879718841e38719242e1f7a184c3cb06120d129dac6710cf21ba29d9c69d2763168437453af8bfa073c11d535b8d8e18a429a859926b54eb602984a4a757187c35c8718a6fb0de41f983c6a4b31a7c9be51e983020664295516da41645b429f91e88a9f1a7492c854ea75343240b38fa6a74f41640b290cca74b1b1c34f84c70dd94e8e26384a49db7111c23946f38d3e3b6a378c6f10cda1bca9cfc52d1dd313747744f8382ca05ac7c144578d3e115c345539d8c520e041f55393a0e205ac7e450f3a1e640fc13e9108a69701ac01081daa5bb14b40bc8522a51718a420b8650942b1a7c26c86e8903b18a42118650883b18a42d5841d0c951fde166829c8f67089496087a98f661edc3fb4785a43e20320f7c1ef008219bc032801b00e61e1435082cd11c609ac33e81ed0dd643042be88ed0c02285411282d90f521ebc436883d10ba207494592dd12294a2e96e8965140e3676298861f0d824e8a50ac601132a24244aa899b0a5e1a540f3861f0d82157c40bd28b102d23b647688d511962364298861f0d82079c1148d9c93ab1a5411493a08a1b143449ad34b10bd1e160f780410cde019400d8073273e07b486089d5120224ec49589410a5e17e4114827105b2079c360861f0f5e1c8441e8785126927560328073003607bc9cf81ed21820104337939d0c02285448a8995140e088c819853103ce1b0430f87af0e4220f44ea87858f0a2074314824b2726157a50ac1ef273e4e74300826d0d2e28544849373844a4daa50ac1ef273e4e7400d86010d2e019403981ed26e6073c860803f142a266a9d1c1e70abd4e863118f8ca16300f402090b08e4b1c943d4539d8d2e010433788cb11b24e74474486b90da21ac98c539f924a0104337869712aa2594481939da06617e4946539b8c461af4968478f8a5e20343c78545050215f415986eaa72f1a542fc86faa18314d486053938afa0944326477b907a1dea920d15f20c209f48de50b189aa11ba73ac1691ce940d6858903502d23e22857c629083e0fb2819c22924813e1e8578f8702d240ca1c5c399071543de82081691f2543062cc86c51059411e860904702ca43da9c6d0411f2605a485c5389839e457a9bfc629083e19429abc5992567189c32650b58882139a7c6c6fb25664d5a3eec83d0fb93dfe7bf8f8d02d242d27bfc16502d63dfa9b9c22904de4dae16c928da5161ea2471c03d007e238a8a2d26f2581393e43b871891eb09dc345481384520b623fbc87726311e4e1408813107a1e4a0f7c8f500e601943fb8599003607bc48e8a1f007e25d450ac1e722891de640888550ef123d63fb8599143e247430f857d008219bc508852f007a00fc727894b0d420b34151897504d61b040f388f5135e157c1118a149c9f01043378a11039e23d26cec55f142b27d416c49ff8bc219424f9d2b10f5d27760e78eb68fef1fdc01f8ec30fee01043378a111e3614fc7a949c783f2) (ReplayFast.packedGroup 6 0x4c00583bf017a0cc4aabc7cb0e8555560798112877717442ef83b487670eec2eb83b2aaa70ebc1cf85ecaaa30d3c17f81112a620c52aa7c14704220b5a2a4c03301aa1c721d1c54907460c9a1f1c56507c60d12aa6c0d10066011c07987270e8e5522aa5c02b004e058a322c6450c7e17b2aa4c16b0221551e07a81650221551637383750b6a155c37395290c0a16d2aa1c60d0c125492355c6ab0aad1d663e5875887db0bfc18a43e787ce0fb2aa0c505240d54fe03e84e0aa7b01dc270553b875210f2a9cc0e7087554de08f801103d154d61b48348aa6719b433d8470aa631ed43a6552f82a61382908c637242154b60408079087554ae2bf8316aa531b9c2db52e38be64b8a387c3550e550eae353870e87370e6c1d585ecaa4f080c01b804702664cf2a92c21f06ea1b9c2dc552389c21a7c362868a88c3114c230868aaa430f54062551f805202caa8ec1072a3702440b15519820e1a2aa8bc0f3022154560e181daaa2708340f65511892a04aaa87c6e705ad54361e8849f0685542e04880b2aa13021c05e80a90e774dec39d410f821e535409040bf810e02fa9aad21f24e64d52a83c83b0f5e21cc9aa55058cbe199ca74c713242b492c16c444d889a53a425181292429534e10a81daa5c74b8c37c531fa63e534aa81c13129e203dc39e8753024120a602088289c8700d401c8e42aa03204436a54ff8d6a12cc24054fd8d5a12ac23954fb84de2d52a7cc6b70d6a32f2a7bd3830a8553d607b811ea9e7033406590fea9e3022c05e54ef81b2033c7f251a386ba0d5c8d154ed86ba3cc2a75c7291002164aa74c44d094d539e35c931925e21f9a42ac36310a953964088870a9c705749e954e18d7a48daa6fc71729bb495c28554db8f021bfaa6cc0e3016d535e17791bca9ab1d1c3a854d38c5617b2a68c0dd016d533e31187129a9b0fcc6a654cd840a4cf2a65c68f0df91cde39b874aa9930dec1cb54c3a67a530aa63cc671b66073c5bb54c58d621c52a61c7f10979530635d8714a97f17fc37f54bd8cc252ee2e284e4a97321d4433924ea96f195c37c54b59a060fcc67a54b3895e510aa58c6ad0d1552be0528396a95b18ac36483410ae552ae1ba85b8a953073c34c8544a94f17e469354a58d4e0b8c91f54a3839e0a02a40c5ff2901528662183f3189d527e97984e8a46f48dc37c549d899a523aa4dc38128bf18aca2f54998d56499aa19c69d2865525e2e484e4a92b15f46ce5493811e00c2600c62318011ff60ae87fca9231b14350548f8d8e1a82a46c6970df5522e22384a8a9131af435b8de6a8eb09c4a3a46a18d420b3437654878d2e521691a92eea9071af4404c15d101152063008b60a7574eac9788d9c9013202438a48598c4a2162a3fc6970df951f611292c09043208442e547ba50e1bf4910885d0b9a51e699284e8a67f4cfc0d15477a5be13a2a3ac26d1865496e350925aa8e709c416d5471a50e0b6aa37c21103e551b603d8326a8d7111c238546980ee10f2a33c7470e4d5196112826f05bd103e11282de83930d7c10581c9081d51463589450a8c7024c05854618d920d0422384c3094550ce3629432a8bf0d041f2545da8921422a2dc4e928b34c1443a8714a8af165c63c54558b2e1ba2a29c4410d765146347944fa46a13942df85c5289b4b4437c544b859a1baaa24c8051006511e38f921f2465511690f84e50b8a1c42a21c57d0dd151060138276a87f15f41948572a867165ca19543da60a139a8e1d1c308fa4262a19c5730af2174498a943303d950ee25786d2a8731e0437d54378d361b142cb860b24fe4cc42a882e305a650d60e181d6a86706fc2a8543186060d0a9e1d22307e64f0c433542f8df650b69a882daa7c74c9427244f389e64f8aa15c44708d950a6193846ca84f44cc89583bf1fd9509610981eca84703f4145811aa8431ef418d541f862a50763da8062a837182c3518706a83315f43695417859a1bc2a0ad135225611f4843454f8b4e153a190c60d0642499aa09d2f926ed20c69828830a7d3182c9f454118e3e2142a07c3790e015036a0286e8a81710842955409805a0d12a03c1b724f9501610f85b2a80720443fc540189aa4ffe34f86e8a7fb4be427253fb89021f943fc53f9829a046a9fbc1cf0f1d31e63068c78a7eb03f408d53f3a27e44d4368910a8f1b1ca43c68260a7e313bc29653ef864a11b29f6c74f0e394fae3549266a7d31a8c93353e789de0c9422384c30d5211b2994c415070218342779328a7cb183499453e38c1e1c1a9f0d2b521694f7e26a86f0a427183490953c78c1e1a949e353dda56a1bf2415c3f310554f4e11493d2a7b7182c95d53d98d1e4f5e2ff937727ab4ad437c53d38df64f469a882dca79f1f743fd53cd8c1e48fa9e5c4b3240d4f2630793c789ea1c1a9e2c48d09c14f0e3918506a6ef11049afc37b09c94d1e3ee83c68e0308a438053318d361baa965c21d0b654afe1be84e4a4271aa463cc32524cd21b6394878d04c5218625986d290b708a417047db8fb61f942404859844620ea1f3c5df07cd2156181834690a7489c40c484d86f620ea425c13d255d1e3e34c878e8e4318943904741819a1d02424c625257d211e2178c7890830dec9af454f8a66153a41ec0d926ed20ce35f93469057187490947df87321f7a38cc5310e3110e602384388fcf))) (q (q (ReplayFast.packedGroup 6 0x58d604780c4ac0f0d9cb0356339e5e141479d56319c921414723562f9d42059473f4e379c8a11f471b4e0982ca03d4704562dabee3d4a40fc5f1103d57de29985352bed584628f8706a54f048495384baabef57dcb08962b8b06162457556298afe31f20a3c143028d589e39c80baac4b1ccc0d256238ece1d3c08f487d8a6614e443e56218a6614d4570858115bd587e01280b28e83012412387409d3b14fc74e561d82620482b0dc0d710d95866012811aac2f19e434285350a6e12a425383d1068958567a996139e821b4478056118a6614d457a858115d9583e06183eaac1b0b7c2e684eaac1714cc29c821903b558260ae90b49003200439456078a6a14dc2468346ac0b222c4468082910f221c4448082ac073d0479a85051d5958061d095ff86d60c9aafec2ab1cad57e67608e5104fa3bfaafbc5330a6a57d65778afd0afe2bdaaf9c36b01ce0e9421e55eb8f5240caa9dce0502d6392a77aceb50a7e3bd2a88c0e72a7538d639595f29293039c21a487d842e076a405c6990a7e0a02396cf231e7611f473646e580fe01f42d945718ffe4d7416d449b86fa13a2235c3730c9203b421d428b8c2a0516358871280ab011c02a8fde80b31cb425d4057897a1f243f840559c6a38cc0258049201a3fdc145856b0ae211ac02a86e90dd6125437240559c6638d40248ff700964034145857108d6557402a87ed2021015624d853b00aa01247fb954f200238cc71a804b201a0a2c2b8846b2aba15ac80c855900b2015c368859110161fc443e81450255126e02a80491fee553c8008e331c6a012c806828b0ae211acaae856b20320a9c7f8849b20221b444a495eb2a1b09f494cc11b1fad24f60e38276893701247fb8e331c6a012c806828b0ae211acaae87ec88d7012c80680491fee0a2c2b590190ae2015471a8e330cea1a7c354954f054e40047f8846b202211842329009127a3f5a145c0491fee012c8068e351c660a2c0f8802b038e543424d929902555436025900d00923fdc14581f100561fb4808928f1fe2015434f86a92a9e4004235901906d216d2235c6a90d3e57f43689009129211ac13e8fd68fdb0524a88428b80923fdc9478ff100964034040807d0516404424a8347005a04aa145c0491fee08448008213203201f402a84af0da21bc44a4827d1fae051e07c811a80ab012c80695f500923fdc025900d00aa0a2c0a3814925324004808856b0da2406202ac279000e01541458119028a3f5c3f6874702250a2e14586ad00923fdc025900d1c6a38ccafc414580aa01640a281491fda4044a8684c090fb012c806805500b211e424a84bd20210a2e145804b201a0d9c1b1807f0d5a11cc223844b02550a2e03f86ad0096403471a8e3301f221f4800828b2bed21f6025900d06ce020403f807b0d5a21f2afec6d10a7e283aafdc7bf0fe124f613e853f127957e6095802d2aba15c41a3487d80923fdc025900d1c6a38cc43e81f10056071cafbc49b025521f680880491fee012c806804f1c6a38cc2b585712bda4064aae86d1025621f419d80828937126c250868aabeb127c80b55f38ed6069a94cc07f00fa4a62af8c21103e157be07c8143025557b62b585710dd154360248ff700964034282900f202e0d94a86849f005a00bc095807d03d957ae0a181471fae09f480055e9837e075aa7fc44129fd579e0a5811aabcb15eca128572abc7155c10c9266abc3100c1fd8bd0abbf42ec7ca8169208557760a7929caaeb1a44aba519d9f62457411a919c8c8f191c32185ecabb7194c17c86f0abb349f404185ad0de1575e263948eabab189c2cc864aaba714d436494b0aba311cc1d68470a963111ca5855cf8d761104a2755cd88825702ae5c6a50e115726ae486f109ba137c32ac4ed0ca719542e88652ab9310c428a842f24fa1bc2ae3c6090852192a419c5311065571635d944eab871a6c38455c18df24ad495f55bf8d6a12cc42f5411a8221b4aadec02b03d956ee41c8638ab7321944128638ab6f10cc90055b586821b2425149058e562412ad9c3f10afa18e2ad8c6bd289956be2c486d2ab5b1a9491f52a18a6a4a829e4c69f279149563549254aae755cc2a255abaae61b4aad4c7130b8e0b62ad3c6d51073204441c55a58c0e4aea267c5950c4e192a0d6c1ad099e14aaa05d30f0eed20be41d882e836306c4a0555a38432077aad0c46d08de19ec22593f90dd9112633d84490dd2567e1b78326ab3b0cbc9df88730fba0f0aacdc30f0725566695f9597a60a219c37f5581ab0229b2acac7d5107d560652e95811479564e171870aab230dec1c9558f8c2a17d42018638ab1b089416c558b8e3e1bfa532d31914c9562630794a4ab0f089451e5585864a19baac1c57d242556061129580a6c70dec9b155818cba195c90a8714903f18543588589103d55fe352870a903f207c389557d89fa14a2abdc31d061955e633e829eaae355c4439480f901e20daa80d50110e155de2c485452ae61b52abac5890a8555ce4078850aae3209431d556f8be61be2ab6d2e10e2155ae2f9948caad317cc37f5567864a11d240fd2e10c711e7e6ce81e7103e1e7c15855658b5a07bc0415563886610f407083ee820b10ec2cc83488207040c08286e18dc21b6c34555618196068a372c1470dca1b7caafc12b2abb0414081868aaab7023c06e80b0aab3) (ReplayFast.packedGroup 6 0x376a6efc5891bbd55de2f89576aebb0dec275575bad1e02cabacc0e5016d5d5e2e885df07615d5630c863aaea71b142ba5751ad1e4f02ba7c053067e00c2963d2c709d55d3607393bcae97160c6e5574986d25d1aa05c0a528155d1eaf185b724cd4c5698a81f0ae8b17dc11f57438aae578c0eb45cf86f6173c41d935d0ff6210297dd2eb08824beaba0cfb321ae5cfe04880b4ae7b079c3cdc2ad04964ac43cd55798cda55e2b9dc57d0c755ce606183e6885715f41288652884b10ac21257378df64d4496055018b12540414555718c2a17c414585892ae15cd611193aeae6717ec29781cf04464c3c3bb9242ae630decb8f572f8c4608a441d87af0ff64a02a05c2570446502c11f55a7ab4e18ea7cac0a51f295cb6111825724a61dfe9d7877f10d12e262178b88ae5752349a89032ab1b09bcac656c785721adc36a4007826e001aab2c5ab2ac9548e29a9522a63f14d498f444d89fe11329c2c531270956c62f995b0820b1454082569786b25b1ab35c1372cd53a1609d8e84acdf0d3cb4b480182662002229c04b2cdd11262298448a5730dec95c55fb8d7a4512acec3532bf53ae607b8eb8aab3033caac554d82625532aa2c6212b39541610f95448f3f1b043cf45c38b865412b84c3612e115c0609c9700adab033cb6a424381a6090ab45c0cf2d155a1e1ad9686acf704d4b3d5549826e5522a84c0c92a110fb61a983ecae5304d4aaa5529843e54a20d6c4fb035906c627e81b087470dcc1d156f786d25bdab53c1532d4d53f608b94fcaa1f087ca87568d86de5a32b62c2132d895a7e290969eaaeb17c4aba43e386d20f8a419c61d1065133e30284ce817f032405f5727842a0762a79c0cf29e553be06d94eea90317cca4054578d3a515a38cc6b90e3110e609784388fcf1ae43f35725841e07c2b13c0cd04c2589c3c34055808a0152b1ac0dd2c6950c61b1943086130d94184412d8baa04b2956c363255944a601f9128ae4714c49149318adeb09d4b7a57218b460c82b8fc15d09d15c762208476ae374b7c16f57198b761704a74536784364d9aa8fd51f064d57ee09a82ff08fa0c64afd84bcae2f039c05b57158d521552b89c36507a20d22b88c6c90af15c3e02381350e5552660eb949903b15c3634e8550ae170504395570982821b4426047bd80721ef4395970780120c52b82c0e527795c0e39980feae0309f408a56ff81ce0ea4a85410587a2123408284e0adfb1da40d152798f161db204ec21d24f1026e04e809b0bd95bee076821d0c9209a2b7cc0eb08795bde2b283d306895bd61398030ade700bc0ec5513837e544ab78c3d92ddf038421a56ed8c520e0430485ecab2317fcac8479784e21e5c15856c7ad8e0c52b75c37907255ba6a46826d10415b9e339867b0dd95b961b28344a4cb53c407b9264aa7b01eca9e424d8c320932b71c5990de120a6304821d0c9220a41d856e1845249c2b6fc67b0ce61ba2760c0f31d81545e0979516aa33574c08d480185861e9c08f459190021642084c1092a315b7604396dca4ab183492a56dd819202a2b6dc35b26795b6601c835726795896b1280a8adaf0d9c04156d581165a2ab69c16700660364b50c1312d415b460258904ad9f0d941ea83429d0b044474284bcac8f039cb2356b782d2022406a894d2d6d53f6012801f003200aca7e56cd8eb20cd2b65c27902254996932811ead93009405856c7abf612eaa87c1552a1d5b162b581f0ad8705a4b5a56c186d20d1ab5fc3ad0165588eb1181a2ad7b4aa40d156bb81c602c2b5cc3a508695ade06a839101515ad604480a89d7304c475c8120ace3087c04147a78f4e1d5a760c12f2ce23b02b59c5d707dd5ac604380c901795abe2d096ad8c0a1932b55c10102555aa610c92928fdb03e43f656a786e21484270470f80961c3ab52c019003e020ab51c017003a020a14cc29905121a2ab50c047267d5a7e1b880eb08690c161828326ad3b002c054569b82361a7c07e56998d8e1b141a3569780960bfca0f5695843e16d2aa3c1372a8d5a4e0848162ad230a5494d568f812602542f64007806a06a43b4876b0e8e1cac0038110ad1b1534193420d841a57a2b45c3bf0179595e01a9656ad1300d409d835d2cad5a1e17f855b06655a16278957ead07111c25643db8076038c04143cf879e0f6c2f65681869e0bfc198967f862a1eec3e2567d8d1e1beab3dc47d0241090e11a80aa847308e42e082428a97152c1535679809259de39482c18f4e0b02b3ac029018906ee0fc81bb03a559ce22384c70d3e11cab38d4d5022159be3e4933d00060cc271ac0d71c6959b621d84350c120ee2b35c1a525520442b34c36307c250c293cc0ed24f1599e01c83592679599604580baacc711f47375661812e4bb2b2fc47d2a07032ca81565d9d02141473f565bac963bc2b22c0cb1c513b06079811e98e320943fd4c6d8a6614d46368c710b0631ba4e3d645138e3b02b2cc13f026e3922b2bd33d0e960442b2ace7902ce37f2b29d33d0da21e9416354d38a6614e4a69565181b60334714564f89ea0c9ab26c13310d958a6b148c76ac97390413e8eb6ac9303840479647875202cab22c20503fe3ac2b21ce4102ca39e2b1fd63f0e4d590606880d91c015886b108ae4ac7f1d1c08a563d803a019c059563b852e21f2b1cc671247d58de79885051e79)) (q (ReplayFast.packedGroup 6 0x9c4409410f81e6043a996c5f526595dce30b83fb2ee55eee364983aac1b0c0c193524da4924be4b064a638e92545a15ed7bb057a1adc138924d14c629aac30c62907d1617e1b8953d08696176332935eb0b70fec31e5859880617d431e578f8c2a18e2bb2c6212ec954062ff85f9156d511e4289447109d49e693c81a2a8771aa490983250afa50ec23652a7826a4a9a1ffc3ff07854bd6365868a97af1a3cc024ae182ba0b6a533c5ff2f1d163629785fb0b19298e35b98249133177c1dc458d8c4608a441d43018d2209c415c81cf2b1a60643d642bd94c61c345338615051621cc43a8ec50fa6209439192f5057a2f5c2c6881f2aea100c01c88990601228627f95b48b1b2adc45588a70bea0dec20186390c7a0e54283850b0b1e163406984b9267d0af697a8a67051621c4408861514c65a1438686b71146228455a837b15c22b7c34895712a02207cad782bd0576036c20092fb00b12b86531870d2d0a4bd455a837b14ce17d41458873104a1f4c30a86a50c164bec5688ae10c76616452556c78d265b1ac2cc25714c14bd6533828b10de492435b827102ba4bd25ebca6324fd299e53186a50e121c3435b8bd7157229449178a6689c719942719857844a17dc41d4bd78d6e2f5a180c28b10e63b1443886b704e214bc34895712a02207caba884501b60af415d84090602507ac2ad5752b5e0c3c257846cab5f1a44ad75853880630eac28c0d7267d55f620f957caf7b5ef4bf0584f809e049c5c452f585c2171c2e692f4b09b0df4b8f5821a93e5f82531d7bb14c6608490c584ba55a12a2c24c4b30a0d608643792493041611e9ae88770f624c1422087130b8a13aac10d47d30422952c22c4a70d924ab2c21c15d15055eee35b97baafb3519c08957bb8d1e608a531c2e314c61a4cc214a6385c609c435b97bb10221e44335843f0d4a610c15c96c705060a0436b857d021a072c257847108e61c1427a830f2fb2298aa57c15d14a1298e138971929d2298c51e8bd782ba49acc104a63844a51f40e795fb0f5e2f5c53185c50fa652bac21c6b704e260fc51f924d82ba4932c1fd83f28f961060ae975cb07f4d7443b9218b07b1c8c91d583b868212b299ac629266960e61fd8506b06f188462747c182ba1f02c12c623228b08a48a2582384e25c6437d9823304960d62eb85df0c9960ce03c807705ad60c611286152bf560be21486528997189c2bb41ad89f606b429584cb09d960b6b1a819aadc3188cb70582b979e5ff469a58298b061f9ac13c22304ae5d9aba2c229014a095c16c87252e896096b8c944cb04721742e3927325812b862fa857d0b062b8493383f5061e5baac10c15d28e5607e31386c90b2a15cac0ec781272d606eb8c944d0b8e4daabf2c6272fc95dbe2c4976eb0331e441405817ae9e15eac0ac21b2549604e03b8268904314bc4109396b0230cf4186580f846a3f32c06c2252bf5602e0f387ad0f320ab2a1fc3790c7250fc1e15335882e4cd291cd2490e3e48e416c58098b064af44fa8d9cafcb1814bf2580786e610d2c02c6152b61600e0ae960ca92f218c42e8845264a525aad5c5892b5655d2c00c2252ecb0de4bb257ff842607cabfec1e70abd5fee2c1855caff3188cbfbd0b525d74bcc97557f58c2a4baa398c5fd0e615fce04d8162af8b1c4443897c510dd5da611285f72ed15fc629a85af1ea51de62f8825729521de49d75043839e410abf7d7d51f8d5fb613786b129d15fae0b2906ea9d3188c11494e8afd3095cab8480da4e62032bf3d2492b195f962ca864caf170df4bc557e3802a1db2bf0c6210e212b8656194ad15c15f7e30d8560a743089430093a0afbb219ca3f53d1a7a21bf26d8c5891b615f6e2f8883a9897312c61f57d98d461542bebc0a51f4d312e63383f518955f56b8b97590ca15f4e3038706ae6f0894b9b57d1851a1a2abe7d21f0eed5f360b2905caf9700fc01e82a4ae47186cb9157c98b2a52b2be3c1e70ac15f1642292f9292d5f0e31484170c9d5e7620b979d2ed55ee631197b8af8318542f9944caf7f188c96857bda5e64afabddc7ad2f7519ae2e1866b108a4d74bddc8712b51170e2e585c2af7318845ef57b7810e032405557b5a27241cc0b58fcc88ef057423b576b8c12105cbb557b386160d0abd8c4172f5f0e041da4d558bfe3552bd6d3971a315eae9f68120af53026cbba4b8596fe16045c257a7904a201abd2c60b0aad5e8e1a0857aaf43010401f8556af3f14c430e837d1075498e9318550af3b556c1f4579bad1e02d2bb4d76905bd5e6630683b4af2f1a74ba15795970615fc5c557938d8a15cabc8c57d0c1a5c32bc7c37910755e363c58754a81f17fc312940eaf17189441d477380a2014c2bd41e983d21dcc3aa57618c265d82bc4c37b07295e1e0f388228abf184c2c186b30abd5e169c781a4ac4b022406881672c495e0e2c186b30da95e06306855291eb00b401788f4aeff0fd4b75577d8a62187441d431f805e0c7cba1577b8c2e5dc2bbcc5cd05bd5dde99292732c195dd60848162aee717c42c48638aee30fd431c576faaea203e4078638aedb4c9427547c189d61724422472f8f821cbabafc3812ebd5dae1c083b6aed3199c41d482d8d9220b2bb3c0a50c0608fabb2c60310755d8e1be84eaa65b185c99657618b0618eabafc41507d5373e6f28dcf0b02) (q (ReplayFast.packedGroup 6 0x14fc8a858bb9a2a62e615e8cbcb1670af4654578baf16015abb8c5892ee1623631483e4b0470904069823aaf170af466d5445a64a5112b38cd07057a32baae2cd39057a3382652c2bd194956ee2fe8858ab6318843118bbeab270af454c54e58d620a2ca7295aea5df057497755718d762b62a9bc7810e2d541e1129220a8b3088c91353538e2e1c542e39352a8a308a4bc553d589fa0f9a9b0c62106f2541a95bc7d30ec5374e391850a9a6b185438b424d84ae0932699c57f106534c607684369a5f1af4c114d2586d208642dc4d1b8d6617cc2c1885e8abf17cc40b855e9a1f185c30c8be49a03160c2bf8dd299e7135434f86ec992716843294c3185162f1e201926c969b0d9c1a3499f8d8e1bba4cec5ff0cc2195c9ea935e93374b64a5c8715260a19849af454f8c0a1684b5793b30a9e192c9b086ea93331a3ca4247c586e659c22c8c37b25f5154630180a52571015e02b8d0f0aa234d435d945926ed154667993c71a66154468d8d3500ae343c35d899d13321f1425784b3096212d4698899b133e34bc96b887310de21d4412871f0e464e5c2c8850a933f34cc69a80571a1e1aec4cf8d250d2a17e491b499f8b4256143788cf3059a17fc6188697246d164630a85f30c7a18e410480d70b21266e69985511a36266c42e93971a4a267cab48d2e8f8b34cc69a80571a1e1aec3e28d2f154f17cca6d92d68f8b34cc2a88d1b1a6a015c68786bb0f8a141c4cd885d272e3494ab8899f8c0a0fc42d0864b0c5234041f9958519e5266e69a80571a1e1aec49ad325243e1c442e293408f8b200c90f87110c462f1a2d4c3fb0be6141c49a86f88aa334d402b8d0f0882154469286952b89154602b8d0f0d7615442778cf3154e11041bd85ff26ee51443fd93051a621f4c43a92d71a5e19bc1878397014a2d322a8c5511a0213f4906455180ae343c061c37d0c424bea02bc0c300ae346c69a85511a4a1aa42d48d33260633cc277988c8b53154469286a900ae346c26184470b5234c40618d3509e25694c46846d1a5e33cc187828b0bea0fd4ac988728b53015c68d84cd0d8e154469293b32b6115462a880571a3613c4ad28d2f0be256ea2a8cd330bf234d498080c280af34d42a88d33018662cc02b8d3108f216a49e38cf28b531ac4388886f25f20df443a872310e61f743e983f326fa4d7c91d84e90786110c22284b701160cd43e2875b0b52058202bc0c30aa234cc69a98b308f2324c35e871110e61f4c02b84f519e62a9c2d4d21b1699015e35e871110de4be41be869b0d9a4afc22180572fa634ba02bc8750e4621cc3ee83fb30720f0c2858353066a04fc02b4551818662cc2a88cf31a6a16a4698899b10ba487c38886bd1925266e97e93970df234942f995851a5d16a669a98b30d621c44437871f2a6d154669a93030187324c2a88d33256e34bc69a86bd01864b6c67940c39a0213fcc5985511a664adc6978d35317234c43638447098e128c19c84a7024e324c35e85f31336267c96b887310de209438f93970df2349434b921324aa30c42be85a903aa18ec31c8083089a09441f880c3035e02bc07758b997ae324a95bcd3519261af4c5992b70aa234cc38f93971a4a4ec4ab8cd312a6f1a3c9288b4ca7631aa436384c72761154668084ff0aa218a430393c7154e33cc5a697d5265d15466978c931a6a62cca9b8d31169a2f1c2fb86a52642088c12b88732ae21dec4128d250c76182c2be8551039608eaa9bcd0109fe34bc69a98b32a6e2d3464986bd1a361c4443988250bee2f1c12b863d08064f2467955b1ab6213eca9b55bbab6213ec69a8d2f316606cca0d85270a52349425784cd07e234c435895af0b1256eaad8cd2f1a6a34ccc5998b918621a5cad858b99a5e34d469998b3317256c6ad88c92b17334cc347949d1a6162de1ad80d3316b04fc104933ea6cb111c9b258b3978e188c69a58b1841e62be0e281ecaa6f130c22384f10d4a1b1ca0d93a50a461ba4251836528091dc63a987712a6d62b604380bab1571a6c38357d9827603d4bec58a98e96044a3e8c0a50c061f42c53c381082e0ec2429c8531b394ff61bd93fcb14b0094c51c077023520c69bb844110611d7600a875d02c1606692981cf3032218ac50c7b1313f4c14b9852638c0a5f942ca9262b13b4aa408a589b81e6595ac4cc7d32b215fc629997f0863f183418f555986a25562a30c4f928c15f7e35c97deaf631824bd854a98bfa52a2a94c3752a51625e30394a4b12b4a4c041804d07cd5ba634b96e8acf300dcb3c5595ab2a5e22c49c0790b711e4e2fe94a9039e1e4ac48c6090c99623e2ca9212b11b111c26193eeb11716046e85393a72644dac05c271301660ea962c229258a60eac44c6050b2a0ceac43cd9f16ea0c04630433b8d92189ca56864d0c9615cc133833b086962161b88434ab0f08a4ac345cb8ff21ffc422935d0b960b7a390c1e70e41620e20b83e4b10317dc2be986cb0ff07140fa587d82d65422ac9c7d32dd51a9e3539592890b012c0238484b0f7182cbd0534da69a141a2a9c5950aa561e63929242b0ef01dc21a43ab85c60eaac3ac3f32dd561ce412986c907317c42c495af107261b2c38c8050a0d61be37e9351307561b630b83fb0c7161ae3098638b0d3182ca5258678ff61ffc9ae9769172961962c48af2b0c70c3c2be93e8b077) (ReplayFast.packedGroup 6 0x201440183c125f2487c4c6935f263210fcbdd8056879b014c026850724760fc41f3898c849309244c2806500a6013425783cd131a0f9c1c083f107de141c31588030fea26da1e6c249130a0194029804f095e0df41e0850707f6269c4db862125f64c0497e89910bf2265cc0f805726321ae443888112746484ca0c89aa8783201440192f9243e49844db424980ca014c02684af07820f9c4c683f304910f0625783f1049321acc384065895e586c4c98249131a0f044d98577130a26740328541136d0196257961b132609244c683c1136615dc4c2805300a2007c00e80650042013496c886b100a141c1f8840307d2269c1e6885d264a4ddc4c8848f302e26dc98c8056879b48949cb89ab132e16841e6486ba5f21c7c9af865b244515de029804d07024d144d385f310d60fa41f88507100e201441292f90e3e1be432d94bb0aed21ae9a289a70be618ac4db805729b64c622bbd345134e014c028804d07d20fc431c857d242615dcb5489968feb21ac02b45418c2218a43888bc7134d0f062a089a72c36264c25783c11322236c4c284030fe9236eb0d806d00d24f2427043c18a82269c1e08997095e26dca7284c71355150630386a50e0e2254124898d0a820fc49a2898511b6131c4c884412dad236e124898d2c3601a403684ff09c11506124898d0c52014c02683e908a222541e683c1132e09244c69345130a0134314805307d2178c1bb961b00d2014400f801d00ca0084035806d0a8213842da848f302d15062fd86070a5e1bd402890c1098e1b8402b8651132209ac12886bf268220c43fd87d30ef6236c05294c90a8208e29a2c62900a601341c0934487830f04c0589a70cde116ca0d580b8782586c4c9941b098e13d44c88985112a110420196d78aa2236a1e0c60b0d4614cc37a961b132601a400f802100da12bc4d584e1224a26dc1e089a72dae0eac13b56d789ea30c44c243c18042182c35198972836116cba1424984920f04b0d8993095e131c4c896d7121555161bc95449217242c28356d787f60fcc4d395851309242e4028579a5f24d0a1e0c2492c36264c25789ab078226cc34793c3130a484c2be85790da6214438f925111b515e635889b6878301b41de899300ce007c00e941b278e117c4c284352c7a22540b183f31f8643740b4906c84930f044d983bd00da019cb0d8249278e10d21e0c9970d2a014c02884af136e0f042bc89ab0d625e4c43888110da615f42c0971100ad15e61de80672c3601b4124843b0af2265a1e0c3bd00ce586c03682490876265c034805107821382124d6d7136609244d5890b10ba487c4db97938c420512485d397132d09264cb96d7136609242bcc0510783430402b9349136d09264cb96d7136617e4297961b1326014c028804d134e185c1fd89b72f26015c36285790afa61b480791f1230e242c41b83c10492489abc9c5f9263215fcc398872adaf5b5c4db576385d21942b6bc6212c36264c25796d713561ac49e38711130a60f443a56d7877a586c2638500ad5315fc02b561bac3613f44c6561b89f626dc0618990a8cb0df497d43cd8c52175c1e6864aa8b30d9c1b883e4a5cb1664bc94de78c0251626f2c03f2d5135ae09c82c70f421d1c3b781130022074a69bc04f00a612b24ecc9db13b200c266fcd9d00ad31f602996d6971b081cb0d4afd95fa379c69b8c7d25de379457e8d3702ba379c6b584e7171a19849354c7d99be379a5c6c2e3171a519463e52c984de2b826b5c4e906f61c346b5524d85c65a1290ad2ad0949337e982887519bd3b5629c81f51da927ce30f89f29813103c6048afc9b9b08946e1c6231f19361e35d984698132e3469b815d1b86379430098df260a126c6c392151ad630249e986952652373290ad89f31bd370e0ae93c71ad602946e18c7d05c65d026e1d3c71ad608940ae826f05be1ebc3bd84f12486506c0e78dcc9b830df49a193cf0791337e90c8cde9b771104c23924d05c221bc9724d5988825d8a68fc365068d331e35f92c896f31b04c054ae5ab1a492c9df440f9b86347c5bc8225081e331c6dd440f9a3e48546e08ae502ba1a9420793050c0e356438358ed8a6a1b241a0862b2f761a2c2bd955d12794cb612b932cafb714bcbed58eb8d4a1c1ac74c85d0dfd4a3694682de8b7b199432c865f0cce16f2c73d35d10d21bfac72c22905b9638e29a85330b6963662ff9788a6774cec0d44cc78c2a57ec6635215a42a18045bc524f9d8a52a290acdc31a3e48542e38cc725824d744348877249d48566e186ff10ba487cc6c4f8d9f1a638c32e9214b1c71c4c32b8f8c881f2b94c7187b1081e347ac71cd1f04e2331ac70c8750f6256a613886bd2b51637e30082250f62219c0ae98dd8df6197416f440f96f2057420747318a5e089439849f3b076079c4f9824ab1b708640ec58d9a4f6331a964c61d2591635e2208844b1ab17fca4658d3812200c26acc4e906f613d46ac58d18cd21984937885ab19f072c0868284b19b1ab401f803d0545632e20c960e9a4b44a42bd8d250ae96326240933706660aa43ac811eb1070e04c4158c78cd2139ac62d351272d218635a8860aee3185cbb8520f8b5e483ac61c6272bc956ee1b483448463187c2ae41d18a5e56ea0dec201046206f40e858c1838208baa7bc5f929ee4e5ac5fc64b0c9a03b421a58bda34e))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc20b842d1962559441984d1197d25e629981db1cc2150c33c867110fa1bac37683750d9a14d44bc897d19c616cc0fb8e251cca3a3c6798cca9d1f3bb47808ead1e6a035c09e8409255d399629a8cdd0c2614cc66a85f90afa0fc4adc93969c4b076c730854305d6277633c867110fa1bac376837512fe14cc66a86870ba614d491f82fb02a638944ee85b29c4b176c2e9865101d655922a1ce610a66076c66a887d0bb61a1c2e986710a86389432686511a36277610c829f1686277461245438a6a076c66e853319aa339c2c097f105d6076c6738e610bb6174c31798710ca24c4c68d81f704323a3c2998cd50d2214d466e858112f225f443e8eed1e023b0c76c8ead1e82035c09e8e6519d217e49cb88651d8a150c1ac9679039e21b2732c5331cca3352747c53503b63374359853319aa1a442c084af1d861b4c428871f272e33a4732c2e31686073c6124e6185d23c52712c53519ba14cc66a936919cd374633c85330a6a19c490286ea980f14d429c972497ff3a3c74b4bc7822a012c1aa9466944b17cc2fc8dd083b728940ed8c130a662ffc2fc869516365cdc5e741db83b60b8c5e3887d1e012f1e5128bc7057221f433c853317fe2f3c58d8c11101a15f49984bc7944a2e920edca25180e21f47788bc70d0e19c47328e6103b6633415080f9031205f40c992ed1cf23a6c7128085027a032c05d8bcf0e720574764c7670345076e0ed8ba49cdf14cc29c86712e4e0a7a732c87d1de214d429c82ab1cc9076e29a853903b639960fa8ec883b721f477882b704f214cc29c82ab1cc239bc732807d0286076cb254e6f84f221f477885330a6a14e429b80f92c96582c0ed8f130102156c7838129068d39960c4817d032639e474d8e250196599439c87670346046cb214bc7809e01445e34e5d9cba39bc2ad8e649d1f57f47474c078a6a28946034eb18ba658e2512ca250a6a14e40fa8eb11db12f1e73082ab1d91289651282710a6a14cc40987af26ba4d3c4348d9d1b962f1c2e994a50a6614d46e58b8b101a31ea5e3d3971bc5289629a853903ea3b6433c867110fa15f437596a90ba6176c32698172c36192c34385330a6a28940f399091b96288cb09830106e22f1c276811905453ac602b81e7179d21f6a0c8f531e3250642ed85330ba614d476f96b305da1934b548ddd19c60b340f3887d29763ac2b59c2ed1dbe174ca0c85db0c9a303276fc62f32160b9c1768edf04ae5acac85c5330a6a301c606857f17fd64266f08ce703ce3042c83ced11e3d622ec838e9ead535aa4299853515fa622c6ee54eda9da0d841af8f2aa9db53b479e56018a6614dcb004ed19e62156c76859079d1e156c75555f1b20e3d4a78cc5350a7257c275dcf190a7e3aeac83ced90ab63c9a512c97f144a079c49159059ea63c6c29f8ec2ac3f4fe4277961ea9773744a5d8c80b207348c4068b7ca833640c166960b2832640c166960b0a6a14e410f81f10a66641c76c8ec303ce64145ff59078a663354c8182cd2c16309476181cf1685506629985351b9631eca0c8b8a81d3087c33c85330a6a19c4a0280e931e964165d281cf1635640e29a85330b5e087c68d85db0ba60bb4328484bb1de212a406d4a9101a5632c80c0e531ff5a8c0584e759cea63f60b581671c7163ee10f8d1ab1f30874c7158178a6614d4c0b8b82b1ef178c29985d30a6e593c1db8326b1eb176c2e986509d1b37d474982351d1939d673a8e3ab1e71a549e958f19dba3ad411a8dfab1df080c1038eb2b0e714d429c826503e161c62ed85d30c99611e33c86710dd93b1e763855b1ded60f61d28326b03f14d429b8495068d3b36758853f1d99605e5c985811715603e27783269d3b3a74746580b8c26185c6c2579584de0a02ba5cec31dda08d4707531384264c4ab6bc6790d0a1a1c33f867102fa05dc22755bb8a6a14dcadd56a98a6a5aa2b59c5330a6a5e52b54d6a90b1215fc6f056a98a6614d4ba58dd4acc318dc776561b8a6614e4b9354bb839e2e3aa0cc1cf1d854e8e0059548a6d31604bf852058dda0dd496551f7820259828b7c3750b6542be1b8843a8ef3088c3bc4d1b86e6638a5e3cc8518e6160463d49ab960a2bcc2c08afa932f034409b816b034526461b89368931b17cc9804985a1ea3e4c11a910491b744e4902850523fd201601e803b007e41147cd816b21e91fd61ad93ec8fdf00ec01f916f301e46d236cc4c70dd115de41587ef106515062ff868f0b0656e491143cd8b5616b404142498cda19cc69b4065879a09244c9806500a6013427886a50a82263438385d12d6515061248993079a01b4ad2806500ce014c02683bd278e10dc1e043cd8aee013402980650492264c1e68541078226322bbc2491326146c032920c8a8310541f343cd879a26ca23fc68f1a350f361e689a7130a09244c9806500ce014c026806d08fe26341f3851b241911fe1de83f5086e48021e6c9b7130a013402980650492264c857930313190f0690091f7077e405a124c9b700ca12bc1e0899104922614029804f215647dc23f935f264a200c1e6424984924f1c4d943c180ca09244d983c10c1e1bd400e804d009e150469b86730d0a5dd40cd82eb247d1506032805300a2013c25786af0d921b1c02b89ab12ae4c6427a887123e6462c85388110ab60aac36c43c1930a019402784af079a) (ReplayFast.packedGroup 6 0xd8c19384ef2c41028602f93691e363d1cb0094ed0a6a58ccb1b92792c62028477d820b1d7a3c8442a849f2a9a39a275ec20b00be05ac06880330a6614e402587270e8e0454b80827903ba3af2050c05f1e363d1cb00963724f258c40b5963301a200cc9b494ed0a0a3be410580a114323c7c02587270e8e545c0c58e669433017c78d853510aa127caa68e668143017c0b58f1b1e8e5804b1980d1014214d4b2e8a191e3e4ab41f095b8943303d402596569417286440b8a0aa83337dcb1d8dfa9c973a0c0b28e4aa6eb0d742069375097520f6299853531c616cc366862f10793b3e02580491d9d4da609f92af827a3bea92cc0d92c8938f601a80371c7938ee79e96631e49359629985351aca359c2c48d5e98eb2a3415e8aa098db14d46368e3b102e162463a4f4581ee4a9a0e6c3ad29a1017e02f81cd1d593cee2898f4e9e4714cc29b836f301d3b86b308f529d7f14e429b804d011e00c4342868702f605d40854e3b8a6a58a46364dfd86c6603a531c04d09d907360c08e3281d3192cb16405f9e3637f4074805f039927562f8976e80bf3c6c02f89d494bf5594afb49d58a6a0ef4956818526d1223679883bf1e49161e53782bd14e103e644a88b9057a223a02fcf1b00be58041b585330a6e0c9ca0c858701f1043e097810e8b0f03ac1de86850ce211c4290858708751d262fe89d48b0f176c34385330a7219c417582ef05e2624415098db089b596c44640f9808202e4b6b405f9e36506405c804100be013c07c8173242d017e78d84630a6614dc1b58327071a506429a83bd255a19e434284a900be1cd4b6e844d1c0d017e78d84630a6a0ef4956836b283201042c38f231c0e017c79d458788c614d495686850cf212a4226c5190a01017e0648033272201141a9805f2e1e524c1778e5e80bf052c07585330a7207dc041805100be07644e3405f80be07dc1a985330a6a16d436694bb0979073629a83bd255a010433c86850a6614dc74f83bf1d423a9c1b59419064e37d41c6803301925b7439a8749272207342318ea306a6113472b84a908fa5c3c09a8ad503ee12f42c386cd31c63aaa226c0b9009e03e40c59216839b38eca8b81971cad03a66fe8f1b039a03a474f844d0a6614dc1b183270a6a215495680b90bb6178c1f5849f1cae297c1d68ea494bf0e342f185d31bea0edcb6e84690e6a298c71d444d9d3e14d495683d11d4d03a678d85330a6e03a41b59419064e0e3422695091bfd1136299853706d60c9c29a92ad082e21541c69419017211340b995092c2e131c2d795f71c1503a605c8f1b0bb6178c29a80e9255a215427f83ea81d302e42ed85e30a660fa456285e30bb602e41f485331e363d141b780410cf214d444e8a5f0b6a03a492c8f1b06de22742be83db31ee3afa52fc21d04263b84767824714bd3d1605c85db0bc63d141f48f250bb614cc2e98535158e4abc5624f458bb6178c2e98535255a0facb03864b276a58b20e6cdfd1e36073479a94f70a6614dc1b58f45064d57f6097989aa9ef5064707436d8a6614d41b6549386a65c2a7a2c38d2a110db632492ca839b0ca46fe80b90bb6178c1f883e9039a3c6c75283290a6614dc562836d0afa0dbcb278ebfa6262b321b6c535158e14cc56285db0ba63aacc45857f1592301c32741cd9e36524c78d8dfd0bc60ca42ed80b907e20fa40e6836d08b605e433c8685094605cc3968ac086db14d45638533158a176c2f185d30a6e0edc193836f255e3d120e6c5e30652176c05c83f107d23c6c44e80410ba6485ca7b81cd076e0db20e6cf1b0652178c2ed80b907e20fa444e8041242e53dc33c86850ce21a1c33f844f01e2033c022845b039a05fc79d41cd82fe291c2998ac50a723934b4481f7039a076475f54f7865219e4342846301f212a456084691e7211f4735436d8d0a14cc29b8671064e0db423852af8afe192c5644dfd9e364abc6fe94f71d4a14cc29b83ad064e01ec05b54f79bea39d42348ea49bfb4abc78d94f71e8e11a46fe4e79ac2a2bf4720cf532cc23cd26fece7905d639040b48dfcab73580402085db0bc61a14343853500a64ab442a921707d611a424f810a9cf30bac73c55658bb6174c325444d8bca178c04f80410cf21a14343867f0a6a14e4338805310aa485c094844d08c6113aa7bcf1b2927038ca498f46a97711f47385493875a02daa36c6ed28cf176c29985d30a6a16bcc7c8650a83314cc29b836b30794abe9578f4ea6d33cbc1df8f22a6271a54a7b52ed8a6614dc04883ad28da5afa712c04f02023892957c1791d5949e678d84691e8d1cee39d80a6a40b0d9cc0f4f078cf21a14780c04f00a612a2778c04d29253b7e0a78e8f86e21382732c5d30ce21c1a730c0e7075202da68fc5350a6e347a712c5390a6e00ecc6940898112034c05349dd8ed21d1cb80497d8a6614e4c6d4979811e4f0212fc0d724f2097a43ec5db0ba661cc989864c908f084c68d48178b0215fc57e45438afa1baa268d45110c9076e29981db19aa21f433c86711cc2150c375857d13ba13441718b43184a203464d44d183b639842a1887d0cf219c437686eb0a6a33742998cd50bb6174c67485f90d2a25e43288847194e205c26848478cf219c443e86eb0b5a1bb44bd897f0bb6174c3288847199615f429a8cdd274a496465f95650aee207465844d18afa)) (q (ReplayFast.packedGroup 6 0x10346ff855b0826000c17f804d018e1a1c29a86711bde11ec23e8e0306e24d9cb0d8dfb054637dc13e82ab18391b3e0c78e0688f75b3421c4413800614cc29a803f140e14fc6fb4411864e03440658ded032a381a193c0cb064e38ca206c3d506650db6001830f1d76156c76643378d7a09c46dd43338a6a14dcb72432792f206a20f4c37306d9073617f8330823f07a408f41a981ae3bb2003c1f70412081400340039e36000c22d8f46834b4dec3a38410822b0344047d5470e6e114a031c3512679017e1aa933c8007017c78d85330a6e3d1cb00800306de0c9c234838d075a018c10e8115011e20f4724816b1c05045678d8f472c02000c1b7853300be0674b0185372c9e3c8c2be811480c73c6c001836f1e8e5804299853500c663d4a02411595be4c4c57340639e363d1cb00800306de018a047ce0102d6391a031c6790ce251b2003c5330a7207647594003800607dc00385330a72076478c89c680073c6c7a384690006392402f9659000e023c1998f1b1e8e580479580d929da205c740806325da380a031c00300be3c6c7a396012cb2392479580d9011e00d479e8f210e1e1dac03181a8811f018c02f8f1b1e8e58040018f2b01b2001c15994ed0a6614d429b92ad06c60ef4193846909de0e341d696591c921034701833702d61f84451872a80c73c6c7a3960100be0674b0140039e363d1cb00805f011e017c0018505000e3c6c7a3960129da0734199813f0a6614dc0d280350e4e018c9bd87470f961fcc209832700f622dc40b84bd2cba1b3408a950b1c01045678f816b2a92553408a80131cce09e419a954f320d104e78d8f472c02017c282838d075a38040b58411a74602a20d2c05f00063c6c7a3960108d258c2050c72726f6114a001c0071e363d1cb0094ed039a0ccc050805f027e0acc001838d08d2104c20883370e5601643b5847b1bde38dc726818b31fa069223dc333027e0acc19b937900b2205c744847b02d637fc23e8df10316381a23dc6cd14bd10467a38f1b2c0253b400381cd0a6e14cc001838d08d2104c4dd832700f60ccc050805f027e0acc2ed85e325da534405983e9010a104401a88170e5639f470b873d2d15104609f85331c8a38e470983bf2daa1cf43a193910e561f8c25d84c1006e274c208847b0d9e55da4ddc33300be04fc78d9601116e391c01a805888273c6cb00805f24b25344b2040039e363d1cb00805f011e3d1c78d960129da001c05081cd00060ccc02f813f0566104c4dd83371c1e1c9c9bd845313f211a472249f9ac0211a47238e39077e384c0c78e4c93773c6cb008469075a391c72283bf29a2384a209cf471e365804a76800701420734199805f027e00d4031872b0fc61dac4dd8e0f075a01649bc88b70d9a104c31785831ac926ee02f81a982d606a2229c1672d690cde01a8037006650646f743339e323b3a001c05f027e3c6cb008533066e114c45b840d0fc24e442608f270f6e1c3c00183330b0227e427789ba916f017c09f8f1b2c023c7c025847d1e5e399c0c58e7f102e11a4723481782ca283a229cf1b2c02017c047c0c724b2590404796be866f04fc25d87eb0f86114c06c80d71e3e3b8c19b8c071da1114e25d87f126ea114c78f41cd9e363d1cb00805f0a6614d429b92ad06c621541de832708f211a41c683ad09de205cb2081cc902f3d1c78d85330a6e0d8c19383ad08d2580402f96330a0a58c450c8e00839b04fc25d93750fe63804723803302d6228c03140a180be04fc78d8f472c0214cc29a85371e6258dc06c80a1255a0d8c42a83bd064e11e41c693748143017c09f8f1b1e8e5804b1b80a11c1637f479880d929da3c94025803312090286792804b00be3c6c7a396011e620364b1b813f29da11a47288035102d001e78d8f472c0253b402f85330a6e4da40508007039a3cf47988e0b2c6e036423483ad1ca20c9c01a83631e4a012c40bc0590e4e38ec3a38e252a8e3a1a0e6cf1b1e8e0284003805f26d25804a7685330a6e11a40e68efb1df237ec71f850501b20eb401a832706c63bdc02580590e4e11f43a38e5f2a8e389473b41cd9e363d1cb008469102e028400386790ce21bbc02f936929da07347a38f1b08d2580402f8a0b1e56392470180d925da22dc393965d0e8e551a505cf471e3611a4b00805f033a1b4450585052c6238041d692ed29a258bcb2e9259141f03d4b2b4a0b9e8e3c6c234960100be22dc20780d924b213bca688e00902f19e433886ef0bb614cc2e98535006a38f4724961b0da2193c50541cd9e363d1c05080070cf219c437796010bb614cc2e98535008a07343688a0f1436192c40b41cd9c06073471548b79e8e017c78d872700c61d1c3f997091c92380caa392ed1d010286299853903ee0284105820503b23ad2050c1f70a6a14e477f81fd03e23b5a003c0a100be034478d8f472c0253b445b8dfd08d2001c7284dfd80be3c6c0b584691ca122de7a3805f1e3622dc6fe816b08d238fa6fecf1b1e8e580445b80a100be034401986790ce21bbc9b494ed1cd25b4477b48b78142017c33c86710dde4da478d8f472c0253b445b8dfd08d239226fec05f01a200cc78d85330a6e1b442078dfd08d24de40258e44916f028402f80d1006619e433886ef26d23c6c7a3960129da05ac7348ebd0da222dc4824ebd9d7a3c82734c5330a6e) (q (ReplayFast.packedGroup 6 0x252c34d86af0f1d005e01d803f1f3600f48228019002e05a40b190be9147240444997ed11690e3e480891d044618bc3a489af071e228c5138a110aa6250450f494b84de53a24a0c74914621ac44a5862312ea2504136973c91471d241c789af1296247401f81cf11460ba48a848a3807e457a1c7c9010c46247411189af0fd61d241c7893b1376563413787af29d24ac435886b9049628347098a06871f2404311891d044626bc01d803f008217f452f89ed1386073c4518f9b071e45924e1c9010446188c445892b13865d9a52fc01b002e24744808623044626bc303822f0dea297c44592691255297e2fe803b007e01040e788a322a23b0c1bb8647076927b648082230c4624bc4c193af13874d543bb49afb12e257e480891d0446188c3a489752bf626ba48ec9010c46243e46c82292bf62352480c9010e9224744818909057a1fdc48d490192021d2448e87eb122a243c0e788ca921f01c40378019002e00fc0398075121237c444348ef807e0104bc0474992be243c42e921f0e9223bc96b495f921e217490f87492fea4c844af890f10ba487c3a4803d008259cc14589709313219437f490faad21d26487898915fa1a3c35889170c461d2496892229313243c48b86230e9200f402096730b2227b2487ca5f13121d2452f85ff0c46243c474899504463e32487ca5f13861a549d0939710ba487c990895491df00f402086b10d76246cb39890e91c31aeca2647498e9223bc46e803b00825ec44708a5f15a9370e31392e4938723644b588cb137b08a46e148ef91de1d2601f8749122e270c92a8a090d2a4e844d1474994be1d244c4c9151212240c34a8d2e8e93297c300803b0082188c11187492f623e3498089888e9326f43a489828aa7181401f80410aa5388e3c0956e924b60344924e218d5a512a70fc03f008218342ab4e1d8c0e62aa70cc69527ad1fde01e803f0fed385e0528f9a9c2b13c48584e1383c24302513c041142219bc5134e0b808e57f2701d58b106d38063628dff8b321ba26fec16702ca3dd26fdc695244537e6a22885c9bef12bc3744df182c6057485f4ded8c2a16426cdd7930f0248926b2c03b00823f4c8f783912405333691d92572f25202e405923098db198496b4bff90ba487c1454ad592d64c02531c07100de00fc020807300ea15f42c4971526d9297e01f80410d52286e30285568fef0b8c3fb4a198a5e4e52505c4412b3127e622085f32b3115c62b884e693a73db481c81672055271e09e9054937726543f589ae92f325943f5897492d717e430088e892d31a3cadf494192ea252c15c8a30916f18049b9473b810e032439d98ac914714bc9878777275d20f605288c28fd71a8cc3d436386c658323f1c0e106ca0f54b3a83448fc301e403e961901611f2e09896228e873aa40d1473788aa119434546cfab262c0a209c6bd150d104654386ad14e209b434686a90d3e1a945528aab155a0ae4c0c8a4286974c0454f405b8822016caad97170752104c178834a8ab70ea427b44139dca0334716441186960bbc208834b00b600ec001830f0bb61a1434385330ba614e4338847302a63afc209972705ee0a8cb2d855b04ca192c1ba99008ab7104c29985351ba216bc6368e31019e3cc2256c15d185510461a5805b018e1044b64814b0d0e14cc29c867106da046c209972705ee0a7a208c34b00b610441b682f90827594471080cf1dc5104602d80c72d9110361e8833286db00ec29c85371de1016e707805b01a6032471081a91d26060c773405d80060c3c342867108e5016e02e805b064e347c70780c90352000c18785330a6a07a41b68c0705f2395c70c8ea31d56622c74f847d1b363a740c6963b1cea2b521b6c05d00b606a42068c070cf207a433886ef064e347cb0d96150a6614d46688cd919760db471d440d980e0bc45ff43278cf21a1419384a880bb0174707405b9c1e035479a805b1c1e034c06480c706e20d2c0a984111c4201342068413087612b423d8017018912b633c86852a5e060c256447b8bb6174c1e6864c8827104470780d3019238841ec8ee688230d2c02d8e0f019210442068e3288230be420881e9180e397423d84131c62389c2ad8e1e88f7301c3438533007e00f4c66847b06da3b1c49d82f72c9511ee34398cd007a00fc76b95f91dfe0aac492441183d20dc434385330a6a301c17c8411082600fc01e8a07319a25a44a095f900060c3c29f8ecd1dea0aac72d4413809a07a40a983710cf21a1433893710dd654bc2568a6307b254b2208c0030a6614d470a8e311c3e388c155896b199a25a429f9371042a38721a5c1a91d59016e70781a900b60174290851b1d49017606a8f3480b7383c06a86790d0a016c25484a709f20ccc79a405b9c1e06a41a5841100ba016c72b851f1cd50176751851f1e71016e28180d30352016c02e800308263a4c74f81e9180e0bfc23e988b066a1f0c3f584ba8827147c7a344119c1e03540d48ea11e5a144c797434b9c1e032406a85350a6e347c1a58e2907c23cba193c3652c2d06a602e80c70006034406581a9064e59046f681e9180e382c6fc840d1bfe0bfc2ad84111be21b3c6f980f7082611ec19a87592c3911ee2068dff00060c3c2f1847d1c0e380c1ec851506e2117cb364413864e03442088df100ba59040658ded0352301c6fc81e91c16) (ReplayFast.packedGroup 6 0x19cc224401b8bea5dfa007c01706ea08749b8400587221ef439a80a9000a003c00d454b8d5a152a031c0d900c524769cd9222923722fc44d92251171245e36487728f0b0a2c3c29574922b111c26388e8921f17442eb83e8921b014c02784c70d8e12a2484c13f027a1b5a415d377279e20aa481c22531b90a8e35682a28c8f1104bde40418c12370c8608535025a4d5caea80413162447c32349018b3a4aca47dc01724f91f1600b87c4814300cc05047c9827205ac4ee80fe86631cfc3e480bd001e0cc218cc2ff069e0c62478c03301921c72477c4470d8e48aa476c07b00f216da474c69f08e1114e068845291c700d40198f6291bb1ad425995ae91b3185c41287dd07ea50fa46ac3790c2e0f0a3d3c1fb06ba050406d8058858b07f415582c50f4e049236cc6c70d3e1b62467c40326ee4c944019848919717dc11182570475230e112826f039e1a642fe886510c62174762877b0f2249cc918823b30460904bca828505be0d6c10381690272283a45ad06102d63eca454c029005a058a451c16701fd224e070952091170d6418a47ef819a034c7ae463b812e058a2aac0170cfa1a2469b98110061150e01b94cc807b059c01e447788060fd467f42158d3615f42bf86e90d8a015a0f7c7b126ba4c14434932b09d5027600b808326ce08743754075802e03b404e93670dd501ce30285a12e1901c600b804f270101be35682ed053a0a8410a81c303b101063048627084e166c325403d80660344b50401b80720e441ab941e802f00f400b826b319a1ab417397ca802f11dc00d86950bf2005c020890304524daa020c017003611dc9cb885d24e660ec451403fb18a60ea01dcd9d13ea60ea00bc0171369006e01e86ad00de00ec00d803f008201cc0388909132a1aac70f85550c0a07b44aa898311b209a44d1825700ea26a42cb889300ae02940f38f9c80eb01c44848041007a265446c803f0d5618144d182570c321ab42aa857d08ee1a3c97140718fde00f401f8041115201c435588e912ca60ec3d7935d104a21a403a8a0d03de282430c82570a8501d6b3e847680e31fbc23b803d0d5a01c44748e1f11aa237403a88f130764d449124075807a2354138803f00821ab42aa857d0b2e23b2038c8a90fde11dc03880750c32095c7018543807a238c33e82cd0d5a150c31d407588ee1fbc03a8237b1ce60ea038c4770fde22d441b807100ea60ec9ae88690df61a3c4458a0c80eb2594302896c80e300f4356801700e201bc03980750c32095c11b936c916b11dc924871f30761bec34789708fdf00f401f8041122a1aac2f787ef120609c445a89c110b922d637f8476915311dc01e803f008217bc355896a911700fc020803d0d5a15542be86ab0c0a11dc32e868f10262bf43d78597269e25b46ce8a168eff1dec4c4447788ee005c51c472584465d9c392983a83df11dc0f746d58bd60ed22a9c2572e6900f600b888b0aa628ac3bf89e11152218c408885d264a11dc00b8a390d2e00f4020934313ee59cc4bd8a3505721adc53186d49153005c2a98a2b08ee28e4ab5888a8eff005c2a98a2b111622a43bf8a0111f611dc00b8a390be6248430c92532e5a219450988250c7a18ec201857d11de272a454c0171242095c47d477f88ee005c51c8921111601c4037803b008201cc03a88a9139610541c083b511f6183411192530efe4db2454c553002e01bc01d807304d223ecbeb88c28f1f56340e792730f1d228e00b89208aa7154c23b82e48aa7005c2a98951002e23ec03980410cde005c038806f00ea4db401f93888aa7005c51a85531117005c4a84553802e23ec00b892100e201bc00d803f00e601d40f6897b05ae0ae48a99179039e079c9b685531445221e0b581651ef520f611489f28fef1a64a5147ef8452089446547eb82ba628416f45b98d6a20c223bc01708ee4f1c4e54477802e11dc4a887eb142600ec01f88fb039e20f47cd4477802e1fbc51a84770fd6284c037807300ea625cac485b9087a28ac4e585891ac91fbe00b87ef0fee25423f7c017278e272c020803d2ce627dc9bb87fb0ef61fac5098921118623ec11181cf248511de70a84768e93079c66344778fd611dc00b807300e201bc03a936c88ef1fac038806f00e601d423b891b110e56942dc8749278e24323a4d5a5122e162401d84f11f9602944654477ab4a11dc2978503181217c430c88b5278e27141bd940b11e111de00b95a5145649342c489510ef223ea1c7c22908ed00660e798792b19005e4808623121e240400c838f0fde222c4af8749044617f40e780169117251412b88ce8fdf00644af838f00de01cc134888b119e270c49784f50fdd222e037801900e609a401e803f22a2414c13e919905ce467a3a4c06f00e609a43f5803d007600fc50488e91276095c8a890531f4e09f48cf919905ea22a40b59104871f257c00c89010c461d2401e803f05c60a74159838f0d62222c4b6897911aa1a442f8858904ae569a445c01912021d2415e89a311b25fa44dd438f92be1fdc480862311e225c4c0689a8846f00fc02097a10aaa17bcb9d401992be0e3c48e803d0076625c00c82351f663dd411b880584fa0b9c7d642379202188c492892a803324741c798971202088c01d803f1f36457c11b801711160bac40240178fd6240431180171152224c451826f26aa)))) (q (q (ReplayFast.packedGroup 6 0x5c7c93597789457142c0b397888393036436b86d312120722466c61707f62332513d43d0f3925b632b866112d91c5e3ce87150e2e4c14a5e4a099412139c27486610cd2173493582df00ad1dc63fd87ff26ba5da208fc035026e035c38e400d83f61dc439e80bb0016003408f4a2381925e144974a1f8882286250ec6bd0d8e131c9d284470db20acc2be82af023a4e123cec8750e2a21d43ce871693031b142cb869d0dd51e7643a8d3529721e7431186bd176920561b283d52ddd1fde24685008f3b21d438b88150fee1e7443a86210e2a486435d8a1e902b1e7443a93192432336a3fbc79d0fed0b86138815d05c11fde43a94c5144d1e7630382ad31d51e560ae8a2a8efb057492e42ad94464f1c51a898110ea4c6469a8a231422335c36285350d361bd43be82ad143a1c1467a8aa90f2a165ca1b845724cd1e565a78d27039e490c2e3927b19290ab651a898110ea4c6469a8a231422335c36285350d361bd440a927f053a0ab434584510dd215f451c42ad84d6298c1358a23130221d498c8d351422335c29a86c5053a1a6c91f85d124fe28d43ca82b3055a349c3fb8c1f0d7a1c4c3118b9e855b21d498c8d3519ae1e745bf8b2b16c22cf429786990d7a0ab4bf0883103c22dacbd18b6e94c7288c4c08875263234d45088cd70a6a1b1414e927f102a4cc49d2857d14be14bc531869929522d845b786bb1061298e62d8b9f0d76533a52fcbfb2642333a51ccc33169e52a4693429da4fe1a6c37a82cd0d424cc4228845f053a1a2a2cfc6c50b3e285214ec29d04e6636a51ac8751a6a288c4c08a110f6228ac0ae94af28fa2a52515c8750f624912508c87526321ec4c4b898f00ae2844922498fab86181c4c74981944621d469a94c526321ec440a850315fa181c515989709ea284c51a8a391a2628c44c0833a947316c40ae82dc946b300c02b903318ed288e43a94c51446289e4338a269463623cc444a278e2a1c5c90c86570b761be46724a2390ea34d44338a23144e28ac94287150e2e195c2dd86f9143e3382515c8752981289e43a9218944721d490c88750e2e21d443385bb144652dc38a4a2390ea4c6466d4a1f997a4d6c6574a1d85c630ca50bc2e314fd284e5298a812b1a2aaa508c05702ba29f4ac68a4e931f1b142cc935705e64cc24c0cc3516a215f4a548d2892e705749e8492d8c52181c32549298dea189c30385ec920f181c32848f98846583a479c6a508e5235e1f283732ac5234e2b4928e919b141cbd3863891934ddc0ae971a912f180c3bd87d3014a49da3e8c2572ea91dfe08d802b03ad183e01784ab0619151e15587ca850b00cc01c8fbb1f521b447da427f8a8e09fc14289ad11e628dc30d980d12e50a1614288d711f2183c30d95fb11a51d862f994db2fe9183e11488c8850b0a141128223120d0a163008033006e1dfa13fc2e327921a6c37a8039000600cc01b8035050a2604448892911ae0dec3e886030f2253243e693252682263c3638447274a1a2c159826b04fd0a160198039006a183c142892d119a0574301816f256e5322307c033006e00e444b888106f6180c112824126160e5a142c033006a0a143b0815d02dd0a161378037006a1e443078284941f1b1c26693b2941b0dac21b4a0790e61f7446a497592ea20ca502c1b309fa06c4295841b11f5137e34e85a1305e5c8427684df140d26fe27d88ee936b1a5c9eb493f85aa0b4c4da84250a5923ae32a88af8dce0bea3afc2251081151e4578033006a151c2e085bf00ae05740b7875f264a49cc94047638cd20b7a307c65d0cb600cc01a815d02de5ddc3af45478a8e196c01980390c1e26fc1bd839727c61f32307c68d11d62874307870d09ea1d8c502869905c624fa3b1c033007200d419292551f6e418c14d9743004e00acc5180b08a8f23ac50e8033006e00e401a8a0902de1d8c76287d30a8e532450289bf0e1a13d419292551f6e418c86c829b253a01dc9de4a0982ba015a481d7cf0e2523ae47588af0c0200cc01b8057044a09043bb877b24e621940ae8902929b17e49cb93831299281e16a86f0940300cc01c85ff2991253601b80390d2a151a3bfc77f0481022606981fb129a02223edc1f303ea0204017834488f71afc197861d06fa11043ed83c2802f005c23d4991802e26424fbc01723ed0f3600b83cc93eb005c63e454f802e153a32ac0170ca927ce00b989493db005cc2741ad802e06b24f0c0172e9d109600b84249397005c5c449c5802e5bd24e1c0172bb1270600b95c89377005c98f49b5802e501a227c017089d26be00b92169353005c9cf49a3802e3ba2276c01709d9265600b92f68957005c2554989802e4a7a4c1c017252500c600b80308107005c041497983ce25e24bdc1330f7925e66638975a5e24efa4b8c1f328de084c378496da7ba139a421c52f0d3209b442140638096018a481c6011205228e09e88a2834b03440d247cb81ee1f2a00cc225003125ae025949292cb1aec6dd495f8be25dc2410c69510412496314892491ab0fd446a49558a6a3b524a8c62331a125161c098ca8abf1a3c2af41cd869e07324a0c0cb2cc924ee30a8d0e925f0324c56429f8d5a0a7a152c6ad05490a8635682a0921b111c486492b808e42aa492c3812f390ffe30b83fe8f271a643c949218d2256aa082c37302091ef601c966e8893) (ReplayFast.packedGroup 6 0x1ebc3d686f11d8a1e44159880a85035694140857d047628442bb880d2b860c4c06382e711c915de30395c305d2387415a88df0626031c47386510bb60a0436d85ab05ce1a6c37a893908a2136c9ac88d08627570c17582e905021b6c11d853b312e568c2d5898f0c0e387415a82e711be2844366827f0d361bd44988577044a24e49d28451069228f450f87af05b209ac138868b0bb6000c43e8ecf2faa0c4c746884b31e128f653a8c4902ba0decb8e4a1f8bfa14bc1bc97652efa31ea49cc23b0aee17f4508822511be0ad4c4b898f1876310449c979f0f5d24e6c4b82b514220b641388c168aef0a042be898f2b86625c15a82e711be2c845918b292b4a4e945938577164924c6ae18281047615f44c782b505ce237c508880d127220649d289310f5e1ec49828a1f0bf628f4b988a46947b0de451e984d149d28f6419977d04522c4250fcb5716be20cc5ac4939a49224c6ae18a11050215f411d880d131e625c15a82e711be56949d292c9149629245278a3d0aee291a493d24925910a06ae182e90501239e28d98848503263cae18607312e387411d82b505ce4cc436388df0a76116c22f862f0ca65c5cb4f851b143e01e407081df03e61404140914d22863e647f79157040e021c3a048dfb12e181cae1862911be543c9b748df8c0e570c31488df05d2193246fc607083a387453284230a36239c508989711be09c426d89270799237e2be85ad11be136c468c5ad1422625c1e6960511a208949d288c91271239e2be823b14222034472c4db079a239c47288fe91bf0ad411d8a111262203446f8b0892630ad4c4b89311613136c04148e594224e9426d83cd11ca22142208a9382ba289a532c6072b8618a4bb14a3d94e6203452248fd805a00bc13b47c98d7a48f23d4d6a32d4a058a044d15720ae47048e28fab219645ec8ca804b06a208d40b4808887b70f6c00e96ba8ac3158409c813d05d640fa2b0d05705d604dc8844323818a066a140c2810a7e447483291bf0f923ee2140d13b20ea473c3e48fce849f188438993bf26321af465b423b9422387460a80730b424fa40e587a9049e08940ae877d0f5e1ec43bd930505020e84649825104760ade2df84e88503570c30398971c3a30542d093e90ac2284415b8271049e1ea43be935d10ee1ec498287ad0f22057403981cb0d3656949d8845b064662fc37486f10c22139c35782b30cb61104389828118c115862d086292d5e0bcc22d86f0856f093c50887a9182a16843be93e9061e01cc0e587af112e057415a8ca72762361c64f42b589ea3872127ca11056a08a43d4898f02ba0b749ae824f10ee2d0c98c8b3a856b1ea4508989716122c2c964824f94224d7443b824f0b8e08a493d8b1a849f1ebc9a792b11422570c4c7827f312e18bc5328b2f171623f458d86c10c3e079c5bc883d1b3a093c2b082b5056e28f2532d35d10ee263c6af9319162928f6066835510d91ea6508898f14ca290451e8a57149e1ea4c1d4a659422561cc4b8a6505b256341388a6e94cb1b34317898f312e570c13f8a110f5e4d3c6a5935d10ee29947159319152538ae366862f131e625cae1827f14221ebc9a78d4b1abf1af49ae8877299d352e54d8afb118a29b454286c10c3e079c5bc883d04aa36742b082b5056e0d54a754c15982a2bcc5268a112b8605743be87b1260a0b9c27384e908820dec9e393a51a9530564c78a11149a30543be87b1260a38ac9e397311abd38ae3d4877c9c53089430185ce982b0894c4b8aeb14f614c430d93c72b1a2adc3d786031099287e329864d0c526212508ca110b424fa4ae18e1d08b60b9c3784a11931e015c2989897182a284450f8c9b1a5a30e49e386d90d821a6467d88311a2d287e60a8a11131e015c30d86b9312e4f1c36c931910e221bc97c8e2719e2309c50f8cec9c4f0dec2728441168e34346158aa12e662f02508d8970cd24f1c714837b1c4e4c1c5084e29991209b46134e27993609b461c4c159c4e625c60a8b1f04da2cc260ace270afa263c02b8531312e30541368b99185e187c6ce8223278e17f440c922706f6309a60ac98f00ae625c60a8a87174e4f1c30f8c8906f638a2713c98f0afa015cc4b93c71c4e4c644398ec5269e1c647158e3729522cc46ce8b0c9c6f2e640f38c149c5732446ce8bc49c4f14c464d8b55187233ec3608e269c5316846489733174d389e2be85a11a5a1e4c34c82b310624e9468b4e258d9214d4a5882732bc9387e92492f90ec70574b8f84e70b9a1d8a50ec86f25f221c43cc8a3f149e290c522826f26ee292450e8a40969710a49f84a4d949a2d2a6ecc8750e4637625aec40329b929365ae8a4c97034c149af4a4d949a2e0270ac6971a5d2e0e0d581af079928ae1bd85f5080628ac2744a4d9c2a29325aecb8316ba293226ec1b7036a387c1e684dd0a42195270fc1b7036a270c1e6842f2bb538565c18e1382ba491a5aec15d278e2d741bd879589d24c143ca4e0386aa59326f8cdb50afa640a6ddcd23044a184c29885f70b9e2ba26b2c57f2951343e0d0967699b7187cbe34c7d85721adc36b421183da084410986ea98ef23ec9d24c0980fe51a2601c219043e0a8a600c5f5080661aa5fdc5ff2b2e4dda13dd15d04f6417a5c4c26f14312dfe25988610b0607225b5c61b0c2a3002595c29303ad2b560ae826f14c7)) (q (ReplayFast.packedGroup 6 0xa761408b21053a309a46cc22511910c4e189879586f61e52425c2d50dba557a418c4c7088e1b1c0a3969b26ca12a427f95ba8fab0c3cacf800311e91f362fa84032b2a563a3c7c7d32f1116ae2d581de8c631ec4982984c84ef009413b429d853a310a136c26d191d15d602882130105138e83b816522790c4e5288a4b149e4b5c439882518010ad670f886f26310a766238615301a305a13dc37b0c46088c42687fb10e6497a10ad8270d7a240a0efd27f04f6077c69681df04f60c4c51e837b09c649fcac687b1260a5c7c57941df84f60c4c2718a3d0d3648fc2f781df04de563400c878f0f5a1abc3638a1908822b720efc27b155e0c4c271827b03be0a7411d82151a7509ee189863109c628f40ef829d0d3648fc2f7927f04765a1413d8d27154a3464052879d08061f54bc4427b86f61a6c91f85ef0bae174493f93cd056a029410a8d1d0f3a4c143ea9377072a344423b84c70db24e9427f898f11ad08560e7927f042a478cad1915e842b1a6c91f85d124fe4f34385857d042a15fc22f805704f61b148948574856b2a8c55484031a6a212c15a88728c63138c51e869b247e17bc93f93cd047609bc112958d0f5e4d743bd88770f9a14bc00c880d0f1e4ebc42686c50c62186c57a47cd8f9a02940ae97408f9b34d457643138d36138c51e837b0f9a289c3ca826f24fe293434c852f053a48fc2f785d1279a08ecb428a4b14a2290420188311a6a185435e884b2f8a29244398a1d095e10fc36388d911420c4a515d4432f1d1e560ae8794944f1f3451e8b310d7a08ec5a786150e2621cc43788752d0a1f4c97c8723169228ac52147cd96aa08ec5c7927f149a14bc51e869b247e17bc3e68a570b9e08a458d47cd8c322c6a271ca3d053a138c58f8b2f06f60a7434d870b2d0a2c9c51f8a35260a5c7a3bec7d325f21c8c51544e3947a077c14e869b247e17bc93f823b2d0a289c2718c6b150a100c1bd80a5072a1f34939877d1871138e30a84e318c629e44728c2c89c718541bd879d1a6a4c1439187d510e64d7c2748a2b09c629c2513cc33144e29fa51ec1df053a1a6c9e68281184e29cc513c15d21ad09ee0e790432176577c0b294d921dd077eb42827b03be056414e823b144e319c63586152fee131c62b4a2784f6077c0ac829d0d364f3451e879d144e4c1422084e906f6131c61e4a3d84f60a7434d93cd04763204623827b03be0a7420184c7143f2cbc5428c61141311042a8484ba4da34d213dd685109609ec34d93cd2e7e056493f828106f613a43ff935d143e56345048d18943f292c9648b4894231854bfb4a098d364f34140958d039e3e54551484b853a49fcaa581dc84f7077c14e869b247e174c38586f510960424228827a9097064434d93cd0a060a0438581df08be5cfc91f85d70ba208ec45484d92d32558c1f2817723ae237c4984421821209ee345944102c5077e0c8884b0d3648fc13d8a090842077a4c7c6c706820ce4a0641df83be09ec34d923f0ba249fc14e884b25364f34b9f81590bae0bbc0c683ef06c611cc21f88df14ae289c52541df8d3649fc14e884b05a6077c9e6973f131d108616a82d308420bbc29544218842106c0414a098bae1744026805307dd263e176919c84f75a1413d472584ae1c92189cac514ea291c1898a9e84f7212c177823b0d364f34219927f053a212c16981df2536056489e8939131e0a048eb827b08ee23441bd84e925be216a4c7c4331896475a49cd541240123465fa83f517bd212e11d927f0de21a6c37686c50dca5b9c14e929d11a208ec93f86f10d361bb436292cb02ee0bea14ec2cd0d361c2c91f85d3053a19f4150845f0de21b1493f823b2af208642d9837331b64e9401796c1249a212c8f085010306243a498c40307e62b22425c2cd0d361c2c91f85d3053a19f4150845f0de21b1493f823b2af208642d9884b05f5249e5718ab507ea2b0a473c20b027a4cec16348e58a5e38a2418c6c31061237e7d8905f02d6444a468c36f08e5212e03d808104d1204e363936488ef11dca5a8d1c88ef11dc67783fb19d51ece86490dd0c6e43a22fec039006e00cc7cb457782ba5fda140c28110de15dc924958d04de204c58745778aee09b46444577968a0a042bb85fd10e64ac464480572f0e2ef22fec23b19e915de2bb84578d8a14d437a941b0b2e50dc22b93e88aef33c43628281243e1a6c2bb42b5895e3b1410a94a885030ad467d826f056a08ec6b68281056a17dc3d98d530d8e17f23d9cabf0ae3057422085708bfb076cac6927304f21a6c9fb8d6324fe0b9c0e1d41b0c161a6c37a86ed2662114422d86e12f2e070c2ab45778bfa4fda15ac23b0e2a1af469a8ca2850308ec5b08d3516c908ee4c79897142208ec15a82810aee1ecc1898b5f16ca4c644c78577056a284411d8281312e1ecc1898a45124e21ba3d9cb211882305c3d98c468aef0a0411d8a112b86625c4c7869b0aee212c17386ed0d5e1b1c46f88e5183a186c468871291cb51f43d8935d260a21dc98c9897141229f246fc225312e30945428c6104e22322468c2250bf614bc4268872909715dcc4b8b1d131e2ca43608a3f14222cbc30d87131017387c4374577ab86284411d828106261a64137852f131e15dc5278a410d8220c452485ab85ce4e922bbca1106f64b240ae9476862709bc406958d0afa) (q (ReplayFast.packedGroup 6 0x3766079812286170c2c23a4dcd817a1ce47644dbba0f232dc856405f8096017a6b5c039058e1e843d287bb2e0e4cf26b2c3612ca5357e073843c8ddf1bbc26d84c70255352e30498a6902f1a749334009826e551c40b874b00121efc18a4d27826e0594b5e9546996f138423c8c7b88725354a8b4c6386ce125462bc14909c1310601c941e987f11f44f54c3d86ae5ada612c3bf2daa555c0e640a981aa1c7439587390e6a5ac41f980a885231ab4148868a983b30748c9820122a9307610182072295305660a8c1d041207ec8be4c1d982a45cc0ff9196982b07f4105820722e92e5e8bf81fb23312e2e0d1938f01752daea98831896c303ecbf94b5faeb202c4306968e8d9f1b3c5564b578a220e9c6044b318d46182cba493e896532bf420183fb1a8d2c9e36484a89643527c0a24b1d8b1220324e9cf7f13a50036123800c858b04cc1624b15a3fe3f341c891ea96233ff41df91aa961f3f5c1df90689617080c1039150800b0d5c0024ae1a0b23f5c8189021209604cc5884ad5857a2c02485c4b312152b161668cf2863b0c740184a5fa756015a51ec60104460df43128a39947220ec3fd8865257e196c9284a398cca1964ae04a358f024942513c5af06d24ab4ba34a1f932a0ed2307c60f0061287622093fb2685285e266930c93233764bc9454f8d3a153a421c84310dd0e4e2fa88250fa60e4cc31863892cb054407587c4920708947c648fda4e6487cad448e98d5a5f4246bc6011b99232622384c508e5212e201837b0c7a20dc97c985d244d1f560268990838307040eb47cd86ba3d123e4c6750d1211b23bcc13b027e050481b469b8bc6176c1f4454d8a9a5bccb4645ab874a5c5a2abc0e706d65ae2224c54d22510b6628381c90a110a7603e9812850305744b2427b844a09bc0ae82df0f624c1456a42778c2a15da11dc22504de057416f92df2169077e0138276837b071c0f8408983be0b8c9e381bd27b613c426a82810112112437888e905ea4fe4296802d2bfd08560b29076838704e409e901a837b4f1c0de827b0b5608ec0e18bc31546323c68e8b490c3208520e1d3c7037a09ec2d581df05c608ec14e81c31672292c3e48b128387089416c935d10ee070c5309321151d070e0ef822505b24d7443b87af0ef60b8c11d92430396070ca6387792e8a073c5cd41c38d36182c2ab81c325a91de652f974517e116ae0ef82e3146a36d46358d2315d200645be427ba78e16ac0ef82e3047606f413d877916aa2c6c52b8b75053a08a4464477986f61e74982937709d22924372c15d168d09ee0de85ab04761b94301837b0f3a4c1427293770cca09ec5d68bc130622fa2372c1bd0b56077c171823b0dca34ec68b8aaf08062822372c29d044a0b643d89305313e4ddc56e45fb8056046a2d9d6e708e5158635e86b90d7632da22bc45f0dd90c4e28290dc860b100c2a842ad8d7a2902136c26f04d90a76331826f04e2240c5cb923d18490a0634d84f109aa5682044d3c703be0b8c11d869b0dea070cacf8449005a0a0404484f109aa33cc23886c50dca046a140c6dd0fa9022637a869b03be0b8c0e193c708921f5418780032b3e23f4370802d04761b14372811b2a660dbc2d98079087a1abc18283630afa16ac0de80890a0206641f48611142e0a0414e871310e621bc76288252492563c1898a38853b0a745368a5716021de4579429d853a1fec3ff8ec526ba4b245aa8d3b00ae3594696429d86f65c7c7134281837a16ac0ef82e30476240c1408a1f08063202140c713055a21bc9828e1f1c4d06f60ef82e304760a72044c1df278e070cacf8029016a22a401682e304761bd434d84490faa1b14372811b06de16cc1098079087a1b34187800311fa1b8413f8a2706c64b2c2b0808905d607dc35783050afa06f48798939158a37c20dec57d278e240c3e682c7143a235c3d086110ede1c4c50b886f147a24e48b8837b0a5e17ec88181bd244d070e0ef82e710964f6c9e3845703be0b8c18780030afa08ec0e186af050228d4562cb6b142d28d69e393db0502115c11d8b7d1b7236ec6df4a17942e2ba45be8db91a4614c47144a178e2621cc3bd8a17154634745a498271785285e389886f24920c4c4818a1718350c4eac683128503077c1718281187d212ea0d845b03be4f1c22b85ab10aa11a49ed853b10960b8c513836f04762b141738501077a064417486cd15c2031c05b843d161628d406c80d5019e036c7c481831ead28d65879149146a4642587c0d301ae03347c781831eb52c2e5858f7101a6413a585c0d501b63da2570c2eb0d9a06644b88b0f2e2e29945858a3520822b848374b1185564992587cb09161628d484c910b2392400486691c32a052c2e8448ff121ea42fc8b3965f22d52c2682c904120623dd4825902102ce151a570c505027e46bc85190dd22d247c48368201008e0d4c40b4ac58d9a0b9c51e484b832e212a532d10b239214148e3484b83be0b8c513830f00064f1c2d5823b0d361bd44258ac503be0b8c0a38a64958b567c224802d0faa04ac36286e494cb1b3429d8a3da3a245c483b8a35840609f46b54a278a9a568a3e6c433120628743e68c2708ee49d458f4a1d988e4cbc59747cd931e285c60d8c17183e2c7405287cc942f09c435e871310de4924570498f8c2a60da481ca6f142e29c45429831147d) (ReplayFast.packedGroup 6 0x47ac09c80cd2cdd277683691c722d2277471b505b81ae03648d647338e6611947a48f470e6e4156247920ca09f17742f383ee8e670bac81d87331c8e409a399d03b098a18bc399843d018e409a399ce31098e131426484470c5e0e347fc904f09fe1ccc0c997bb0b5e36ee72d8dbaa09f18bc81787329f9b44147d39053022a4322451ca5314860af45204733961e439489c9073239a3f34b6187331145410e1b8903f81d610ea81dc1912419097e0d1825f0ece081c39c8fad125e4002087d095021e414a81ac56b0fb540be07090ae88431bd417184209d0f178c2ed83ea8e6b3a1c39a502d89fe0f9a39fc4390ea21d549bd873f20575edc12b892ea05344147f680cd00193e0e8f78f83234d401ea8490189ceb41648338e7520d140168038355200925ee8859105210e44ac890820712f5409e83991391e4a3724872501da40248448db501b8d061a1c39b480fa02e54247e84545901e15127fcc6a92acd39f673e90eb040643f207cc0f9118d3fd6884911d210a25ec8934fdb95ce17cc7ed4fefabde066a7f4d0e320e2059489b4fc99f92438c0b391369fcb544c0fa8273053d0ec61c0890f0761037e87f80df209d3f76ab6863c9fb72ba45308ae7137a2a8a7e7c02701613f2e89c8fcd02ce43927e1c3752e8e16ba7ddc2cd05f53ede05789c505c93e5606780db1ff93db67ca8f6c9f6b13bc2944e2b9c562932604c37118113ec606980d5235d397e0698e5e916b22d488a4f8d9f1a3c6a7b8d38d1bfb37f47b890309f533ddc0b590209f4717cc2fa8abc9f133e248c24df181120b92587cdf1161d3e7628d84329f3304dc09890209f2f0d6c1aa91e49ed704dc09e90589daf3b5c0b381651ed52266872907302d23f32230c5db08c222627cad0a3230e0aac8e34f8f838217b27c6cf5b02d63d527c4c2ab21412266345845111313e160b58fa6801b44147f68f85210e003487d4f85a216421c15590fa9f0718dc8f34f2f82ca435a443c88720693c8e78d87b31e4605947974c3d987a45da7c0cedf08c60eca227c6710d0e1a142274f7f85ca0bea6f8c0d71be13dee0b48fb296132c247b9c1651ee305ac7c24f6f9fa641e489f811521d1394685690950c6e428a44cc5d1113138e67288e389edb46bc8c391c72146403c7b4c0cd026600327b2c039006e45827b1c02916993d7623287369eb73e9c7e986371f853d5e036806909c13d567aa9052981330242704f55a0f218dc8364f3db17a46e279cc371087930f60248ebd1f4e469c8cc9053219207f461e4f31843250d206fcdc92189027606f809c9e5f414c31b90789e5b44cc836816521b93cae78f91049c6338c489c4f25a0e644e40b290e49e471ecc78d816520d93c7e829816521913c6e9489104851b0a34a1a4effa8c6554a77dc38127c93be60998e808dab176436a4ef7870a027a771d1111f5e059c86948879dc6221c0b38f68817f02fc77b8f7102ce40b277bc16502d63e0205fd0b71f1e05a405f460f8ba6178c1d8431d932a0c743074ef58d1e5732778c9c505413bbe613840318593a06155800c9c4f011c7134c1584e60a8a478cc151d021caa39ac8f10e6a451c10291969dd323a474e4e319f0640bc0b38f72911b22347184ee3910e409a76bcf7d02d640a273ac2070f7923d647a83429b630204a9f450d974236c42f9850d0dfd37ce73a8df51bdf63f46f781651be51cde39b828f1da13b56b03869a88f72f7c5f3847b17e539ae82d8165219d396e3178ed49263396c73549278c5e249c49883fb15613b56b1595f49da3053c9fa4ddf81225a4a594c5f10d2255ccad7473b8c2a602a122cb29081d08ce11982450e75372671b92a92a8d34060a496aa974334046ef8dc8973b2e7412b8a4d0b122cb25cecb9d0b122e82766c04b009201147fa4ec986ea4ce275ec035007200cc7b74e9d83ae545474e4e479c8e3af2713c04b1c4d39ae735901b026640da763c62f18960fecc294ebf83ee07cc60a48f18e6a23c2723c0d71c8d3af672380db01a63e3a75dc035006e00cc7b2436786ce4f12759c38107d13aae47a83449b9b022c6e648f58a6e23d273fc0471cfd3aa62db85af04325e92740c0471d01394606b8e509c7338e47284e5b826e396a73ec201040e43b271cc0db1c7102b61ad853f1cfa02b239ac2090402081c7439158817f40ec22f912e814f021c019872b017e1cd412b80a69d433a848d2834f23513a861ad835523413a7e063843d1c8d23c674388f09d3b14e43454e8783ee57a460a48f18406082c8a740bf91e21ce405f4e81809601248464e7f809201147ed420f80a2083c0414e7da8421cd24dcc40307f626e273bc0352c7d35961058d64938f1de44e34db19b62103a735c139026e04bc8404e699dde3bb434542c385560b0a733ce6724060d548f84e6786be0d448fc4e5f819203547fc4e479c8e034406c8fa29c8f3e2406a90fe961f391c7f280c91f112b865878ae09cbb41ec8518fdf2daa428272dc13d0262407272bc1d905453946a7994ef1ff136c62c18db09c9304dcc4e81a29c8f03440658f569c8b0dd42704e3f8ac21c4a1b7c36f06060d8c2cb83449c7b2ca490041c38266070a468c62f2bc223445ea4e39819a3fa271bc13703452f1e01a820901ae04dc5e34e2b8b1215fc5c340ad846a02b2713c0451fb937c606680d31ea9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c05f80ad0c5e092422d84c906ea117c0cc8b0f01ea42fc077808f0aea2c22056c3750492117c22d862f09920b9c07f80d701ea42fc10a808f926211e404781a3015a1d9c3a780d50722427c65b906681eb18bc1c6808f1612084ca899255295502fe0058249098e117c317849718c6116c06f80bf220a42e4895904122163e4c89090f701ea012c09c820701a60d3cb2b40bf8c5e002c24b84c70492116c06f80be81ff117c31788870a8643248298e9f1b91037ea92950f05260a1c35585d5296102fe1ba824908be052422d8ebd0c5e117463184910916013c23c8193161e037c0e6857301de15d40418ecd03ee08647b583c107a603fc20080be839b0e347b58e751ee6097206fc193161e052422e845b18c61244245837508be18bc44381cd0a8615cc07780df0aea30f22b9cf39086623b482790630c5638922a1c38d1f99085610a90e68927038479c440186a200021e9cf6b1d762c3c4ee840104b9097e17f834f066909767b591b707a6097412c825e87a73af402a81a3267e1da49bd8493069e40241e98fbc892b0d4499f4493a1b641a4b618fbe88c33f64123907c87a71d9c3b4873926f640aa162c0d7058a05ac7d68fa11d023d7a0bac931031a2c3c0ba81a2858b4164162904a84873e148294211838e0842053cfed226642e48908c252255023e4988479011e44147c980d3014d023e04790951f4e432406890b0811f035c04782430345023e06b902120f6023c7bb42a78872048407b902284871d9c3a784390242431407b8f6082eb1d9c3b4874f26f60354b6e90c51fbd03567ba84391eed02b672390a3226642c486e40ab95c2059483d90cd1fc63a0486140a7a0823e4c85c908d210d004688290411f26421c39f8fec80170bac12484c701aa002c31783d309ee1bd421994ad077a3ce407080c700f2116c223845d06e2117ca8884790022125c6318ee9014e0a9c4c28e2a8023092406a800b0c5e13dc38286f508660ef479c80e1018e116c22e837108be544423c90bf0486029c055400b8492116c264844708ba131c06a837108be18bca888479071a484c27a8011087654b406381750d921184055800b1eee42b484a909f1ce63ea40568ee92111002e31783712a22002a230c6c918c615ccb8885dd127a11820bac62f01aa092426384c908b6484c27a838d06e2117ca8883f1095e11e40ba818906e2117c31795110c6e02aa0bacf6f09261432008c38d06e2117c317951107e212bc23c83bd295a150c587873702ea143405384950021150e1c6837108be18bca8883d50a86124c0c386379b7600467d4800b80160042249cf6f1bfa396a1e9c45b27d213da121c49307a65ea2055c0ab210d05d6121913e81ab0354124845f0992131431b84c71eaa394465b817529b25cfc79141758492117c7aa812f01e611e421c87510e8e044c13c874f0eaa13242628cb7008e00d422d8f5b1f1a05a43d981751cbe1cd43948f828c6f03541c6824908f2394480e848d0eea0eb422f8f550872399c7c187510f760c5417f91f123f218dc8d54775a03a394426382491eb61314264845f1eaa1dd465b817902d21eca3bac4791ca23d5421c874f0ece3d6c4cb8f1a8e6b0bd439a4729a16e1c72198c43906621d522bfc2f50dd5150e78d862f205e0ef480341cd826e04f482640a7854e029c7d391ab234e07347fe42a79fa647e48f781cd2031029e75e8f970412029c00081371eea419c7eb81cd839a021caab80bc8003015439580010e3a1cf43e180bd039a4022053c05520d23efc07f900d026e029a121cfd320f261f480c410f9f2e082406b804b1d7a1c7439387c30f76043c8f641eb8ed2265a087c2ff2a560cd207fd06902d63efa055c8e3008e3e4c820913f220a448409784390412034c3fa40118262011c8298fa72372469c21c80d102d60d6c3aa810f0a86382c13c915103fe0a9c8bb400b81ae04c41c6862f2a22002c7e9907902d6433a005c0d70262011c317951107423af41c6820901fe43647ba906706b61ca4393871d0eea4dec3dd874f0242002c00880130156090c18b8257208a15fc89481eb209543660988047087205ac3aa96db1f7903fe06b81310c5e54441c683a101fe433c7ba40ff8412035c09884391c161d3c1ad876701fe3ef2867c1a3218b1d9c3b4874f26f65a7409050bf9e7210cc07084ff033542ee09881a2a16f5b641ad9202a16304c484cc0f70e860482846c439270e5b0a842c0f72c3936de12b8b5498d337146908c692bd636da49ec1c703d903f607e893c8803100499f40d589224072002c0d5000901be174806ea03719d480d4fe5a8de3f924e3c137138d23e631488f88fa317dc3e850758be661b20d2c16b03493b5609795549d0f3b547434dd9825e37622a6c2190a9924a629a8928a0df18a4c414b2b842e2caa4fbc04d13ed41b633498c880eb0dc403a506389fe63b282fc0352fb1028606880a08a83184c2a0505b9afa0fd46ae50559fa208d48b84e0582ce3812803d12b2d024482124c2e704911cde1de94ad1cb6401c7e94249a0aa09242328f491e8e1cda81dc48f092e066a124c2eb0491409e9e380b68493092481d913920b6409a399d3c729a10926175862f0e6613146af903b0992039ca9c84ff088e57cc23a8249010607dc1c6955b03361254839803520e647348da901523ea) (ReplayFast.packedGroup 6 0x1bfc32e866310ba487c96b8bf927a6348a717c45f24190b6e37f885d243e49cc16d8d231a3a4c8c64747b38f663c6c0b38f5a96f72deca16956892ab3bf47178ee71cda3aec4aa4ee185d63af60c291e09d77033477c4d1f8bb6347c1f745d78c520e7c2eb94590ca9175e2eb85df0c953ace33e93ba9b2b1ac491e4bf59b7e2b8c6ca8d1d17ea3aa635d923c9d43348cc798db49d3f1ab4150867d0dd53a06339867b0dd539d60ae8d2286172d3442a830a940727f44f38961140627444bc89129ce70cbc50e4e6983fa081c8bb4e5f80fe01dc21d4313862642e249cc939227916962d285a30105397620b86292d5a57fa371cf512aa51b7637186dd0d15396e1de85009ca7393c6e24e5195ce2ba4a298ad09aab17e46aa4e4f9b2e3484664833782ba0cda723ccef1aba0af46504e438c76103a5bdcb7b044a34846e28dbd199218549384e2b8d6a3662712cfdb15c5382e09a8e0a860f0c1caff4dc981ce3722705c141210137f601c803721e131a663491011fd6441c8418ef921f137be09e8131212d087610e82689b9b0af452d4dc9ae2e518c1cd4dbba8a631d23e5c0d90f95285634f8a151acb19ec2364d258ade18b2546c6bb0d7a2a3265bc5f30bee2952652c07b31250046008863498d331a406b80cb1ff531a688080cd1fd530f60a08d64984b04cc84145439d42091c2a141758c0205d260bc5ed2d1e6302581ccf9194a35ba394caad0e522c0a605c81118fa33a25d4c6bb0d7a32ca335c6990cd52c266858cef1bda3472168c0111b7d0976168825c95c310b4213808295ab01fcc3b49f7819637324f0d2fd2b9d27769bb8997a60a1e721e9c3d31a4124f660b894b17510fae2eb85df0ca10256aad80b52e2e02541f548f989ee1fd4aad939c8e6f1cdc57e48e3a7264ef47f448c396fa348c6e28bf90c02057434793d2877703fc1dd97a881df10b407747f589ee116cbd84775a0a205ac7d2473f811e117c7e4473795522b5454a4735a1ce3f440b490768e6736d468c82bd19811ca6ac98b068803348c6358ccb1b7210045fc43d387a63712355cdbf1a3a0af4662401986020af46508b3918360064660464f985a2d2468c8c8f04da0ae43c9463b95d218de54782bd154518d66b683f31b1515fe31489068ae73f5c123904a8487407c7ea824320ad15962ed85d328ce192a2a1d00506b60d3c80544d18c021342286c37506e2193a180cd2318d62df466583011b691346112928c892f3f7c1239092891718a41f7445d81ae03447d2442186ea0dc43294409a3d65a048fa440185722de21e9c2bd19910efe69c8c7f1296302a000c34f077e000204ec09d0faa19421d7d0c1107a27f21cfc04d00a60f9a1c2c6291d650cf69ad805686370c3c33742cf87321942162c6092f850a9e47c85d7103909ae9cb85f909a10976167808284934bf497f86fc84873a048244215916e05d49b541cd98d22fda0bac5f91499047e27f8432821f1704a46410990ca230c92741018c42180c112958d26c24d7432f8e4e8017002c89e409d809a027207ac4f71f95035619e8030815b0e1406240118022416c1fd8d48811f08549c6400ba0ee05ac7e8400785d2002c003862f011e39041b882492a2214cc29a853901120b8c0ee8f532e9638aa003c249001619e40478e4106e2117c31795111dc2000c29985350ce212bc05680d51ea6383c003835b01ea14342bf8eac81eb39c4aa68e5281ab18bc72083712a22116c2ed85e308f2124490289f72ac60fbc1c690431dda3d4c7568e531e4e04dc08740ad8c5e002c0478e4106e20924a888ee10a6614d425784c708be02b46f7850d2fe102b629985350c5e396cbf8408f8c5e0924005845b0ce2174c29a84c71f85002e175800a8023100c82d400b811e131c00582490c5e004422e845b2e7e035436480ac81ab0924317800b098e023c008973f088e0dd4a88845f08f2117422d8091071a54740b197751cd203c40808e431ce63cdc7578f1d01ae5874023813106ae1d443aa87bb267a0c6c0fb853b29550046008800b06ea0924263845b08ba18bc06a8ea909ed03560088249088e023c36484f708ba1082008c24908b61324223845d011e002c1ba84c708be18bc23c838d015a1b240c480d5077603fc08497a90c761834aa180ef00223494498857502ea3ea412181911eda03d416240ff8baa179c1da40f58c6a495422e84f502b212bc345826b20aa2934a728691172a50bc5aa40db857a2eba06ac62f0492002c263845d08b602b41d3808f0d9206240c896830aca3d44bd440ad8b5e18347e140a793c25a0a047c0a7049218bc00584c7011e116c22e83752a22117c23c80ad09ee0b9c49880d5210e4414820910b224244cc02382a7006a081c1ab80db27d903567cc862f08f20e341d7839f1f86035424681991c4e38e407a87670346069c78f8f2d1cea10240b2811f040e433207acf990e721d3c72e81210872037e07b903081ab066ca2f9634815b111c22e8733207602b2053c62f0492002c263808f08b60dd4a888c6301aa11e40c980a681ab18bc0058249098e023c631849106ea544422f819307ce0f0410a80bf959e2b2c54f82bd151502b637a84f505c61a2c0ef80b4811f002c1ba8249098e117c05f84c9011e42e4820908721ee32da047c24908b602fc00584c70c5e02b424780df0016)) (q (ReplayFast.packedGroup 6 0x1aa4ba146558b1252a2134c6972b9d023e134808f1a461a9432a8d1d2fa6625c27a8b49185a33bc4fa8603014a0dec3fd87d30ef60e5c5e1830f0c46088cb9992431a32072c50d46558112103c145886f25f24f1c4fa430183964952047c269011e1954207830111d628646cc8e750882625c3d68c6a943309a447598970caa103c15e83011966306c0ae844111f242d24ccc4411227172c85a48f984de1a4c2e548eb8caa103c1808269011e23ac6cc8e7508821eb463582e30e1a3574bae87ff26ba332ca838b7c8f5b09bc34985cb3082357427a8b7d044a0b7c3d68791143236d41929255319e11ba475c655081e0af435582771965230e0ae8d58914b1104c204655811209a223dcbdf307632aa134c655178609a404788a51a46323c990886f0e3e34849cb8d1908f61684a0b48a58caa2f0c6918d0b0d763484616885ba99e21bc38f947e8cab394c32a885b1186103a42dc65504d2216c43288a500e619bcac281cb061e357444b8b7c914b332c42d88631b321b0c1388db50a5e1a54c6b485ba72e36d4ac294bf1ab91956452826908f6023c572885b0ca92296134808f114a11ee23d840e914b166436293fe90b7524442d8baf17e6186cc068b1290b726f4a7485ff0bf209c465095851981195632a826f04e2306a32ad4e930361a5c5cd44e38d56103a134c85b04d21954207428d8d1e388c1454269851a348c1348dbe851b0a3457284e31b7a335c30d933289c70a347278ae5154d0a3604784e31a3a342c69097f510de1c7cab58c2d051a5eb2271c08f09c636f46628d2f0d2e1a54633828d1b65138e7278ba9154d0a3635686c528a909a666582711cea2dea121c85d2ad105a676b8168811f090c0478e42848709a412195cb1149090e174824304d2023ca9e8db1081e3b8445286f50d4a5f4c3039897204e114422d845f09ea138c6f986290c9a15f400c8a1b2fca0a3497a48a5811e103c23d88c28c9f1a3c31dd41129950c063588e2a84870564134808f081e090c35297d30c0e625c22d84f52a965d0c18040198032193a180c01906022f0cbfc8d0a89c7140439f4243811e54f49de82431dc22294047953d277a090c77097b51dbe118c58a8d5d19de356c5ad88d717a9090e047953d277a116c1348ee109ee5ec4280824288f711ec15e84e307a511ee68594531a4109a6047840f0c76023c23d953d1dc209a49e388eb08be3dc4a9e902691d702dc7e54367829e0d9a134c47b011e54f477093c72a1609a435395dd2f6909a66d8954b2a7a4f1ca858c090d4a116c22f88b505c61c140eb9743295609a46ab8b77298e385a134d50b04d23e3223dc08f081e11ec72848a59f025ed232ace750ca911ee047840f114a39d45fa847b05164b0c69048a58caa22946cb8a111b79229635889988cab36646e293e12995138ea298cb285b74ef4108408f8112023c16d84db09c62b9c26c8ad10a0218a445284ed25165abc55a8e1915bd138e5688ae315ce1d8457442db81120b6a22ac6c304e22112185d28b0a010856138821485b70b6c6e28b7d1b3211046918e75287a637a16dc089011e23e42808d5509b60b6c94593452ed60e0499a80e510510b6e77084e311f2023c2808d5509b2136c1858ee305b65c5c475430b91f23b84271808f0a02355409682e5061638c426c84db08aa0a3ca918ae51226188c389886f25f248f44fa430b825a1a7c26c84db0c520b6cb8b97d52ab619542e9890f0db616647ae830a9b27392c7524d879d4a38147414d5589ee136c26c928b268a13b2632c05717e6252c6324bf1ac863a6a5f3d0611e5e4452572c6bb0d72364a561d801149923aebac88ea951f0b948ef40ab81560032501d3a9220927d6685937719dd244e5e187fd17cd23e6044885b9ca611ec68e87611a151dd635d933288f705745fa8a1108f5138e0c8808e891716ec37f447b8c2a365c2f99288875f3a9c726816b1c0d0b6e9a2963c848738bc005421189c6439a0b4d0371f1605a4859420f9f8241ac0b591308207533c92598e4811f0b6c047826704a2136c26c84ed041e258448983af1325023e04780ef95d229845518a8f01231af4c12408f81220b6c770808f01de18a494580951f91023e77082db0122136c096808908be13dc47c8609011e60b41d4812b0ca619442ed810281df3fa47e495ef305902460ac809115d22b445308aa31b0e6392048cee105b627d47dd82cd09b606346808421095e02449de8b0f2a9622a43d481f70b5a3a049dd8653306a0844b4c83f103ea389c245847b044210d414d838d11c624c422d827f1fea1dd471a82430a8605ac7cf40919dc20b6c4fa8fbb059a06346808159025a02241538a0308c603ec3378e5302c625540488f5d01de1abc42d4a0385b63b844fa8fbb059a0634680812d0112552c454895515864e4c6ef974d2a3a280a561c06700f2116c27b866f01de3edc72b485b9aaa216c7508bf890b75ee4389886f24921c7c37d93970cba346442d8bf084231a7c26d812d21821b14108952293eb136c0c682db08423b84aee8df105f61b9c1698653306a5d344fa82a711be2ba45688aa3149629e45728ac293eb262486089f494071b8432949f5810627d42458a029c4b445479790610cc7117c8ef42db97ea02247128e530be60b6c37f8e7510ba487c96b93230d7632ca16dc5f305b6) (q (ReplayFast.packedGroup 6 0xd1c4548f7080e301c41358d3b19c636a40ae844103de09c416f8225171d19ae12e86ec84d701c404780cf04d62f3c04781b309fa20cc67d956910ca1dec20dd82716a909ae1358bef02ba17cc114861927a616f434a85cf0e0109ae20d81b309fa19ac419826a8cd709c4a5f885d0cd64c94939865b300509ae5ed822904d5106e0d984fd08820574ab4885d264a5d744198ca680e3033c0478071083632545e48d110d8606cc27e86231a221c4c419886f282633d220dc7fd19720af457e8be930761ebc9a789ef09aa106c50286f1292a3682038c08f00e2033a0d8c2cd130101c60d8807112a232345eb8d1292a3573c30a86950d1e34a499488fd8b2233da038c4d500e1106e26a86c50c5633cc3b98a04836318542bb85f3137a55a442e88fd175901c62f984fd036614ac0d883f1083655a443288252f1e15f43788a0505aa0b4c038804d0f52066a44bc6b10d76344a419c4151f691f0634786b504de1f04a3f47019b3e4ca46a944df980645ba135c44102ba07bc16e424bab0634aa09ad8b31aed033e06781351a82345422086bb2f7a341a09ac0cf026a304c6d78d91118605743ff935d257a33a209ac15d026a35e45f6837d12a20e3a09ac6bb0dd248f45f140cf811e033c125813504d6345c6848d3f26861a3c982886724a22d52135cb1319fa2f0451e8b46826b137c0ae813517de35ec6d6862506fa1a3c1358d9f0cce503c3808d528ccf199432f866715a11c063478429099e369429887010c022dd209ac83326864c14c6f8135172520ce6c7868f106649445b648338cd632c226fc24909be35dc1fc8bdc89bf1aeca29923d17c1092e04780cf1066092c68b8d0926861fec9828867136e4e5c696866f00e6137c5aa830f0396225c67d424b906656c41258cfd17820df464686bd2fc25ef443786651bce2d1a125c8330d76191c35d95b1177e322c220871310e621bc958934f25f24ddc2728ceb0b9a10a4020805703ce3674215824a906720cc4b98bef1af6189411481b3197e60ec3d785bd14ce13545a58d5292e725cc0ae88c3250e4c14c6f8b4330762c6a4b9cbe5088205744b992bd196125ce3d8935d260a21a4c2093971a9256146c148338d3e135470085610ffa48f45d6815d04e251c2410c6bb247a2f4239dcc23057a320a346cbb9057a303a319cd47057a327230ed7930b0b1e04a6544878d62533a240c08309da24021ffcbe517c20af45d543f98d1e08a44b943c5a99609de571885c848749cca394135826a230a067c243019e09dc6d48daf1a2e35ec6d2873b06fa14c4ab4886530ae2dd213bc0cf04860f146bc8da304ee34521e4c86f25f261321e2c0cf04860f14688898d19f90f165ad8d751b4209de4fa984c819f090c13b80cf1bc6364451b8d411bd20cbc30e86bf0a6211041be88c30ff61fe43ee934f0fca0f241e183ff10661204243863307f21614b8794512f3e1cf411680ba819f09dc12183c51b16033c4108afc826b4c1443394ca819f362c6ee832f0c3a1afc5148a2d0d9a11041be93431b8228743fd87f9260a1f749a787e510ce0f0c4198cc7090e4e5c1af80cf03fe04d4a7543c5878a342402b832f0be64d0c3fd87dd269e235469988332b9a33ec696857d0d1a31e21e2c5f3141611040ae956903de217499284eb0b9a4884658427784ee0f146c486211a724bac46143c5848609dc1e2477584525c8a1e2c73b078a519468343c58e761aec388886f25f2230c35d871110de4be4220815d09d61734afd8cae84ef090c3fe80570c361dd2121c08f04ee090a19bc61707ea257c00d83190789090e19b8d171b5e36a41218d7b06fa0574a3c433796f6345419b98b91b550cde6bc86211a2a32f435e871310de4924964833718bd2dee5ad82491ae92d6e1248ca90d7a2a9a58acd4f057a327a562cd2f195109de13b808e93f359c46c648098cba0a02335c2710d861f0219bc6c5158909de335827710120cdc6a08d911bd2185c0ae837d30ce230a19bc6c3066e191c6834809901227e46848d3b1a7e17cc77a49f9901209c436189f90d1e532c3e0c85d264a218c22087c090131b0c4048b13a8a6030c6824ae591fa5c64c744a198882057447c934293f32bf44fc8d8e9087320c4a58c0e84ef09dc6748c99195e1ba69df886f25f2230a13bc66b04ee1ba2410c68f27ba4d0a13bc2770186322a2bcc57910dd09de13b945315f91ba65728ce284d714bc135466b88822c4c36186c50d3e135456286e90b2e2084335837d14321b0c6a08d2b108630da50cc15d09d61fe498298e11bae2e24643466b9b22341c6298d8104e219aa410c82126864c144338875272e51fc9df8c72904320846c594750502340a410c5f32ad2217490f88212fea3422410c6c304e205741408821143231ca421c843277d2c4e362869f09aa2b143748597162632646578ce918464e64669815d06fa1aec34c8ad096272b9467189e119592b962f9956914162174658921f2fe92b8e93993250ec50ade0ae82b7154511ee23d8cfe9437110450d92be8f5b18343d64aa38df62174992815d09d2139c2e686692519292e3159752811f023c5258a618112390a525c08f1546292c5738ae911ae298256fc67d0dd92b462e584ea956b1b0cb744a1ba60a5f7250cc6970df65ba442e85c92ed927d6979931891d7188c2c847ad864a) (ReplayFast.packedGroup 6 0x34fc11c8b928397040c47c81cb04964f643e08cfa8397072c64348d991b242d247ccd7117f637aa475c0a50c0651142a893fd0eee0fc443786510e2209442e3823e912f181cbf744ad8d7609a4256485b9782216c68a468d8d1a2f32421c15d11f1120e2418c87190a18eea6586b509661a3ca084483890609bc24286b509661a4c3698e1f10a112166f589730882057437e896d292d120e69f8d410d6a12cc349863a877f1aec2418afd28a60efa241c6152fea21bc97c8483090a514c2bb8c36890b1aec61a92ef0959120ebfa88750e4621bc38f887110221f9430a86bb2ad612b42208a110aee4beca7f84b330921a4cbe284850906056c4d6837f06a2142436b813316fe41b23facd3f1a8217cc49d89688f1f09ac145477d912e33b413592d68aa7154c3be88c31d522e7a3beccf511d62f222a9c5030c2a5fd443a87230aa61ba4c2485771ddd1ba62bb8c348aa75fd443888110c2a1aec2a984b30d2631f46188c8912961ba22a9c57711f9139e61582bd183112b64218d3c872f11040ae86b511f2139a1a3cd3b19f6233c69f424b9a820d1c6f541cba7b2311a081c0710efa040c3048417268a18a41c0850301120b94096928b266a3c541338b830bda4ee4a3187f512a1040e081808903962dbc62d8da70d2e18045518d108397022408181cb0c2a0e5c2f99289049612b21cbcb730f1e3452125c5f325861a5c9918aa31919040e3be81cb01121aec0818441288a2174125839718fd092e35d8441288a2174044947f077d040e04486bb04961d8461b8ba33086040a125d7f510de1c7c43988250ef61854ab5857716a62f343e88553049523660b385089197484cad98efa8f1f60c465e477d8112122a2e4d7670b8e1642245c0710a0613dc547442b8d761076220944510ba0e5e2459332863746dc182d18f23a2405c75d90aa84d721cc437877d10e908e613788d8839701c428181db0112072c096823907024d1420b860925164cd4b76841d2baa099c2768b8311f609aca3197b12ed621543fa986108d206540ab4239860a36bc6308b751aa627d4300837b014a219476287d30ef60e541cb83f1061e19bc11c8d9e860b0c146438b2f188e180c052937727ae1fec34a87d318e60c6ca644305860a2e546b98603014a11049bb92b90ff60fc476287d30ef65324187866f1bae08e60e794a9085608e2182c69713ea21749928441146e4f5c9a086010b9227ba0e5c089060a1e3c6d78c6116ea36a492988650ef620940e58bee8f1f02243c78c39190e232c597478f811208ec3c78a2d9a762e3c465d8df02ba4c1485a423b9a8208ec5ca478f88821a5c2f9948d154621749928a2d2681072eb9688cb0fa2072c6cf4305811201c43c78df10a0613dc7868441060a2d946238d6d1ae617dc4f7478f9b5e31845ba8da91aa617cc4fa80a508061e3c43249ef956a329a182c441060a2fec6434305946e4ddc182930513de37a251bcb95136a2d92190c69d0b4e0c822f8cd3b1bd232045128a368a8b17c42a24a378d2e2a8a516cc9b0b922ad2087d287260a0b7c433810e906720cc3884a29816a629405b4a1d804e1eb204ac6292ab64e7404a4859814a6362419c6bb1065197e111837d0cbe198433292292fc1197e1be92bf2f7a1fec32f885894331a3cab749f3965e27cc64249f5a4a663545b249f38d1e49424f7c86724a652342f98b8e8397072cbc843b7885218241db49b7a43a532ca5f8b6293331af465e4973990a1a5c6f54071819e01c44b9808e93030894bb38777264a49cc420466786f6199c714452989e2493429385292e2e25424b9c4fd09e24f1c95d85d1012a493427e81b30a4e2546bda95dd1f95106e1be837b19d5033e06780710836023a49dc57d0b12484c696441bab4a022420d8d031a76344444b864688374f6c9e3924d0112254449d841b179e2f046f68bbc88370df44b9841b268633b45a38d0d2e6630aa20dc7fb260a1dec43a828b083633ea4b9ccf71a5230d4b998b5092a3342467e8ded19d524f62c48b2891cb05744cc48c384de0a02067c08f019e01c22e5c26f149a110446186990b95229615e8b3690671ac435e8cba8e0305741bd86672e5d1ba62bb8bd2871f0a9c5e940cfab4a022492693c727b64aec2f780cf15fa0e3c6c58c0d1ada1894419438f8d620e3c91e8be8871f1ac4374815d08820dec452838f11f22e7a374cd451432310a067c5ef1276033c38088e5310e32fa067c93b019e0af4358828b127a21bc97c88a5026a2cdc0808c18819f033c35d86e891cb1ad4410883317ca28645d24833845205741bd85cf0ccf196433348218d6a352450c8c468e0335c45c988e51ba91ba66bb8d4f17d6033c1bc8661071d0a9e3748820819f30844a58b1717b223945fe407180e20a9c04780cf1a821c045e647fda7563262380c4fd03661c044198cf88e0323ac68a46eda22a3ecc0b390d68cd71ab433545d79742373a153c08f019e01c415344d38cf611ca153c2a707cb13f40d98832868f05746d78d73190e1ad422088f911490a9e1538271068e08a40ae82e10f624c141f296e11b5d0f9614088a51ae50d1e1388c1305022fb2153ccbd19d23aa45dc426ba0de4e74b7688552ab61b52038c0cf00e2023c0d9957d083e13f42958629073e20cc26984d708be025427685d7054e0fac4f983e50b3a)))) (q (q (ReplayFast.packedGroup 6 0x10820e4c071021e040c0e580c30392242a0e5d3c7008107261fd8634826b04d4020808900e2043c28181030a024f1c2198e3d011212cc061834703960dfc4104135808201c408781030112140c9e38135039208ec11c86210d760e5c47e83f3088205742a885ca872f33dc20e8d6084774f1c09a85350c0e1bd4313979b0a06140404484b30d6a1a4c11d8ccd07e620147e2985f1f8104d69e38089026a08e41cb83f3105628245c343979ace0ad467b4135811212cc11d8ccd026a072a11dd3c70476208467d423b8af25e4a0e4c6270c0e165426786a3317e0dac933415b87e6154209ac3f31411043e03881030882043c62a8a931851043e08180710882010408786b50d2612cc09a815b288a200c42788e50a0e14244c3898b039256c42c841358d6a110468488430905043e0448d8f11863412020c48b021e040c09a8c4918c208ec62d862118be2c9430e92d318ba1ae40208c588477043c0818135189231844c68c5e826b043c09a810318a6030c6434135821e040c038813504762784081810f026a01c411d8b2f04d31804505423b871a315449989370d761d84627823b18a21a3c25994490a0e1424a2381c8847701045918f03189904d6081810f026a2784623813500e22cbc1cb921c826b2fec61d410f847609a40878daf317636aa087c103047609a4087947f10ba487c1df813519f90efe310883284d3040c1df82690476030c4fc43bf847609a46f5810300e2364425986932686302c3fc437f87e64d3490d42698d2e573c08180710476286c34b947f10c620446c784b318fa32c211dc23b04d20dfc68a8bed1332252a1bfc2690476040ca3f885d243e0efc31087110d5e1af41bf8e3f218216646e1862700a250c42a782e5041a474c8af91e30a7e32d21bfc10300e208eca3f826910ba487c1df86210e221af435788650d2e32e441285f306fd0efe34b8ac519f909a611d810304d2030c1df441d8d3223921dfc8c31a0d08ee081823b1b5e043e68b8d7b04de0574087984c847708ec08180710d2e0efc50d8d091b0a1afc47243bf8a0614041df8dc3025a167cbd9841c877f1a5c1df9457144a1bec42e93252686120eb048d08877f140c00883be883b1a7c3628dc30b3e23d21bfc69f06fd0efe21984f723f90e5e43287d324350dfec3694b30b5109466198b9f183e60ec9a894ca84831104a4b423f8d2631f20e5cb93072e2d52081c1030396090411f8c5d09ce318211fc23f04a24f1c1bf427b8d6209ea1bfc6070c525f5416c83010d6209ec67680a506f6180c706922d17810c066a98d1704de08943f542d99b5a344c3ca8d4e84a32dc45a388a516e908fe11f8c6118ba316c145886f1c3e30aa11fc23f04a20b6418086b104f6344430a85f7051621cc76288250caa0dfc686430195fa344cc188cba85b32dc45b7828b10de387c5a34251847e01c412882d90d6209ec3be8d1085b32bf46898d4f02ba18541bd877109d109465b88b6f0f1e2d6211fcb751b5a36a468b826f044a057416f87af0f623b14412989f0caa08fc6a942418396040c1208b2518ba317c3478601154630aa120c0710396040c120825105b21ac413d885a85b336ac961871684a32dc45b986b10dca521a120cdaf18c21a5c5ba86011546345a11fcd9f16ea484c2be87d117dd072e16c80710206072c11f8241278e1aec220944510061ddc3038629060212cc20e85070cba0fc4140857f163e309c12885c886031aec2208b2d11d63112120c2d900e2040c0e586bb077a1104a228803109e120c25985090a0e0efc1c682411866251c4a188090391090635d8441288a200c25985090eee1854a728a110aee4bec0b38b1f185e17342df83010481120e57e86150dd10dfe27a88ca85b301c408181cb047e1aec1bf84b30d260b6449a841d9006213c28386d307e215f449642d980e2040c0e5823f06fe1a4c25986bb077a0efc1c684411186056ca2289a513420b621dfc0710206154c0e5415b8d7612cc2209445109e1b4c401850706be1b5c2c1815a86ff4f1c46188fd0c462f2a11fc23f0206072c1bf94530e7630da1bfc6bb083a320a125c4411bf108fe1728103039612b4349807109661aec1de823f0c5e092c1c6945308822394a2289b1135a0b66401884f05b1092e34984b30d76140c27b91db2a7a02dc7d7945311ca33e40528b52847f0b940388503077a477c27b838d077d056e35d8441288a200c284819f0c2a5fd450892fb2f8a21c40ad837f0fca41b20e5c1cb278e040c038823f190e27cc6428953129e2cbc347886310ce1ad425984410c021f944088723292e25a4a7f93370dae14241aa82a90266082c687423f80e2040c0e584830afa092c1628251090a12cc11d87c128fe2d545e7886510ba219c30082230ef64c9439188d9047d121669f826f0909092e241857d04761a5c90985f1144a2a8c3fa41cb820601c40e58239049630e45978c470882233c4c08551190209441f8857e849708e434986b5100a092c352870911f120164728b55014a33ea125c50304961a94a9e80b71b6208e434986b511f218a4be9845f1eea225c7b8954b03ae20147cd489785ee5a9c483424b84721a4c25986b5122618a444b8f3f088224ec67d826f049524ee34980a529f616e2489c2390d261ad447cc34711cb09bc472424b82ba244a11ccd71190a) (ReplayFast.packedGroup 6 0x91a0b4c099031a06240c8831a813302640b4955b03020ba4376416981320bc404c8265008205a427d819b009e27b40d64169813205a4bac82e91dc609b6ae584f682d34f1c04c82e917ce05a422f8a8e82d3026417482670dda051c0209463274a17249dc86430ab60c9c788839a8133026413681688507181c329864d0c52621421a836b11e509b617595ca848f091c0f642638bb227fa0b4c169008202643178479030205f4175826d23760a0ca898c1d2336434c84d915b1f5e1fbc09980f7024208d4131428382d20a0c04c426d81325364136809902d206bc0d58609084e0a0c02884811f9e07d2141c17d0302071a136c09902fa06040b481af0ca615440e3416982d202640d9804109ee06040be82eb04da117c141855b02690a0e30481df237a400c84e91811d76467a136c447094e1b2424584a5251615e423985f1084e0da43294169830a026604c81692419077e32886530c4e5ffa00cc019081d026604c845f02d2084204ccf7f0c0e4aec7bf81690082026408e81471ee23984044860712721944329840f068e189c2be93c70802391c0ef87951785077e358826d18ca252c3cf8c8e8133066c25281df102a224c3f18399013224a20efc4a50336181c32886530afe189c1f18447255a00a401688f331460c8a0b4c2fb008205a4141848f03be21f47a48f5d1e490a0e0b48197008213fc0ef8f7f0c0e5f4c3368673095240d495987da848f24040fa41df82d206640cb81c7a15246348e691b51d7640520b4c04109fe13ec17d93a502d2123c3fb848903be21f417286f50e061a2c0e398c303e9077e02093a502d21224247845f08420bec12387031ee21bd473085650d16077c9e380b4848f01049d2816908be3dc402084fb09ee4e940b48199032e13fc3fb845f075202aa0b4c04109fe3dfc37a860702d2091c43e94252ffe00bc01381c50c4e17b41c58906848f05a47bf82a7032e010427f84fb05f60a147b8840f00820d1c349826d0c0e043412386510c22189c20086b10e2621c4437879125f24924141847b309a0ae4647428582d23dfc1538199032e010427f84fb05f60a141238f70850b139c8148f6d0a0a1cea123c70308d20dcc30386f5278e2b5421a85cb023601e4364802b2e8616d20b4cf7f0c0e0a9c326862702d207cc0fa807d0056046c7b841699efe181c32686271d7e194c1f88611054e06640cb804109fe13ec31784790ee2103c1a393c7080209b47238ad50d623194389887310e221bc3ee8791249211ec1bc83cb07860ca41968285110e05a41cf82470ae10a163498b0f021a11a408d8283050a03c415f841d08c11dc61538f71032e06642738f7f0c0e19343138ebf0ca60bec38186f5054e010427f84fb08f21df42e58ad508d2127408d93eb005603c40ee87708efb4f1c7bf47718bfa1dc2230ce7f222e23c499e87890eaa048483f846104c11dc673f8b0f20521de4b0e8755267a3e5c3b892088ef341ec0b38f768b93103c2e4885d243e2b8ca628d228a9f153c74a47779d16059c708477186a60d648f2473ba1c212660b38fc6854f06640cb804109fe0bec39d8f7f0dea181c3818e610ca2194c31397ff0156127424c82a6815738e44988f2b01563cb239dcf7f0e034f1c51442d9888e0b62374ce7b1cc63c2c3e68f0884c75e3413146e5a02646cc8538ebb23151afe2478ed0866b0bfc1a7967f06691a363468c128c6b051c40945a58b4a484a242c6b10d7a12122f8c14708be579ca0484a48b972b5419393f486030c0482b45c9881e532c1e945a98d6633722bcc45b242915c615c8bae8aa7080410381fb228115467e794248a9f396470d8e991d763a42273c245033e31a21f9c20707e5133e25284a70d920d1225fcfb902d641921fdc14713a50e7e1fd8f8681ab0e7c06a83e6895b0eccbab955b2ebd122e3368673094d121635c8cd88907103c72386ab0b0617d402b8db90e022fca20ec1a70ed61cac02480472116424484786d1097d0fee1fd8f6702ce40921fdc16b02ca3de21f9c1fb208d0efe1df912d06b244621dfc35d06ae446a09cc9c70ef204e21bfc37f221d091609f8e0a814f1b240534239848a08e2056d7af015a0ed209cd107027204f481e43978b2e205a09dc397207204ec887439d809201147f94397827e04dc82e438f9cd644321bfd7cd21a10d1e2078c6b18360af461642d1acaa3a6a122c245002211dc358894b057a23445da401180220b42128cc7f04a22bf2180d10902d63eaa16cc14708be129a02cc35d00b10a9e1b48eaa847308e4625427b86ca10ea11dc2710ae108e62818ec72941083e0728efe839711c41ce8472826b04d486b41c982964fd20add5a3043218347c741359ef64182087c3652df1040e5ae97f48083010409a81032b4a023a081c10f0082040c04493c705b24f1c0ad8c491af633f413d8b6682b7056c6308c2b10165e4a0adc5030a02056c1f897171fa207241808b7483930df43109793164221d40b38dd282b7140c280920107e633b46a98d95071d04d60388041278e040c08781350a06140428195b6826b04d46a184031ae904d61fd8d4c821f0104038810f026a07242208089278e31140ad8b2c839301040e48607026a0224038810f02061a949e395ad2fa6140c28093cb03960fcc62382a7184d072ea9e845f016e6214107952f05ee)) (q (ReplayFast.packedGroup 6 0x556cba88197315e071a200c3bf003217842ec85e92d1e17ac1738400877f0ba41df44819fc23f9c0b38f5884c72b8413143bf877e17a400c82e30d5a09e40cb819903220b9c232828f0536116422f868b09021b24c3f81dd0b911206587808f00aa0a740ee81c5284a068423485fd187a11ee39d913488cb06447b843bf877e3f2a230d1251dbd0efebda85e10bd217645b040fd9e5a0c4c07e9041077e417c89a4401982e100220ed8c108033054117437f827a0dfa1b7c49106dd0ffe3d2878b04c10feea9e88da87c7449476d43d5a7e61b4424c416b9caa38440b58eae820f1a0c08397f28797000c187973f2e9a183a1cfce69172d0e762469860873719f480d438b9c1e3ab40b38e8883bb280c14e81dd09ce40a21bfc1330282420a1b7c50d18ad07763bc81dd1d76430c0b38fa0868b54ec752432d81d64a52189c31321c106aea0a81aa848b4f1c12243278752252216dc34f06b23c8216ccb031ae50916352941b285107767f181671ebd07261228def184a441a0d0cfd3227e059c8744127824e13da0c3c66d09a504ee2558220824f5ec4234976a80830f5c6e4401980820bbc00c4041827601042638126827707240a381a10276061c7b8413b834204ec0c481c8834300640e49833028e068416d41c9824e072416c895083930724093845f031a077216cd55b039107760d08210839300640d0983305ce066c94d93bd116906beb39836f11dd049e00c81a1024e06bc94d800a835f010409381af03ba3dc20d7c127008206840d786c705b106be0938f71024e04ec02081a10032051c9fc814d094a009416b82ed043e224c3d986531272138a09dc1a10032066c17383fa824f06841c5955b008206bc00c813b05ce0bb47308e39024e02241a241279cc2068419380193066409c093413b85ce477a093c04103420064223840f035e11e427b83d30392088409d81270312553c39982d7071e0dfc1ce894d03ee01620d7c1a10032051c94d955b033506ae89190411fda421ca138331225506860c8832d03560e6c02084ff0032022417289d302fe06bc0d0432d808206ac00c814d0db220c437a82e51e2d06ae0c281ab07363dc41cd8041065a117c1728ee2835706141cd81ab1ee10a0e22393c7300e0a0a0d5c019073e4f1c020814d073613fc27d82d7010201e410f821b086a1ecc3298afd05ce06aa1cfc39b05ca1bb21cdc1850796022402083cb073e0e6a1e5c01907964f1cc1980b687970e7c1728be6873f010400c8479028e4fe40a687010fc20094b5d80b101ce0b5c26386d910620b949dc86e8834324340d0859f11f50e6e27d8f711e4a0d16223869f098e574427b41a18d8e111cb3984c73095067e0d0819f2f550ce635b85a885b301047e582d91ee10c8e01a803920cd0a7688590cd02ce3eb2128c0d92db1077627d81470646066a0e6d3a722150266b7f88b48033077400c8041039a06cc261852709de0264bac800a813307340d981dd0082130c29384ef003214ac04c8147094a0d9469883d504a2066a0e6c01905e2077400c82e9039a084400c97051169073600c8041274a077404c81cd04a30a7494e41cd828e0ba40208447033607349e394d10dd9073602081470336477c22f81cd0949077600c82e9003207749e3975905e208e60c886ec83bb0774178801884430c94354847283bb01049d28019008213ec174819123be17240ee855b0dd9077671293b883574ee4355410fa9b2226200cc1ab003206140bb810f278e536439a41c9888e122cae841ab80824e9400c82eb23be00640d9809905d605f40c081770736043c0d7831b09ee544c92a919f026a49042a88251173a478a090c055267a00043aa8438821f0e6c020801902421bd435281c90356046c9e3802b274a051c0d781b301320604175927f2afe0d140ee85af08be088425296a5021e0ce411c8f6c8737061400c41c98a6a1b240e441218736010400c81ab023603c40a3847905ca3ecc8cf909d237a034c02382070266477c090845f08d21d548ee966723a50e6e00c81ab02360094b5d43479b6e2f3a193c9391cc2483200cc3270032002c19380191efe0d1c108438b8a5639842934347a78e5cfa193c191008213fc27d80191efe022404c8f711e4a39841a38f2c81fb1414bf590e080333dfc04c80fd0e020104223814701120c9c94e95dd278e01fc03e8077094e552c294843d0d92075c49c84830b6e4b5400c4327828e01040cd8fcb05b2117c36484a50fc647a449c840f0d5611a43d98b310b5d03f6020838b093a064427f8f7f05f61c0422386f51f960c9c38187db0a6a03f4345438b80823dfc1968447028e2c9c1a2832780823dfc04c84fb09fe0c9c0cc814701123db41a3d3c704710d160f981f500fa17ea196c6f508ca117c73286be864f4f1c21941659caa3a2c0b28eae8647130c99384a50a561b243f141cd894e1abc36487e31272103c1a381cd0d56100434997c0857f1ddc7574285a0523db40d6c505202246c48528ebb231105a61ff8bbe81371b948e54001a142427c7ef80012145026604c828501360afc30381ac8137010404c819103120a1404d817702d20ba4b8288de8137181c37a929d01f65774223807f094a129c45481630cf21b2404d862906890afeaa592aa850b0a1404c82e9054f06448f04285813205dc7bf41adaa96) (q (ReplayFast.packedGroup 6 0x19e42f1867100ea005c0c28181215e4e9468f420fb08e07660d0800f01d607641b888fa83b306840a8800f01d61f149da400f9e8e077c0d086790ce20764107800f0dd5083e0ee81df03b2027433c86870a6a19c4375820f0afa0a7c22f965b14de29f452c93ab03b507660d082f903b10a1617781a083e3000c75b853f1e2506860ee81f1050a1a1c73781a100d2007c08d81f129a60a140d081dd013a11320d0c1df09b607c433c8671050a1bac0ef837503410a26b9382a4850b0bb40f8c1dd1e1e077417d828503e20ea40ef86e70511083e33c85db0a66174c29a86710ca2083c37541d98dce63d472081d9013a000c1878533320a2bb2142cf47050a077c33c86710dd607c41b885d30bb6193428d8d5f0513076406f41f183be131c29a853703be2d3414286790ce207c4375428583ba22bc0ef41dd9e8e077c22f86790ce20774375897d03ba022434382a305c908e648f8a21107a25da06fc003061e14cc06f41dd8a6a14dc0ef84c7169a1b9c0ee809d00060c3c2998f192be2641457541f183be1b9c2ed85d30c96027429a8e4115ea3c64af841e98a1e3d3a0efd84705ce3c520eec6790d0a19fc2998671042e0a4c74e41a983523a4c0698df483b3000c18785d30a72085ca4c41cd85b6000a0d6cec303f23b620c5c1ad31de080475a40ab839a4abc751409d83ba062c0a980ab00320b341b886790bb6174c33881d90dd62e0c2d6809d03d2013c0c28954815702ac0c586790d0e14cc29c867103be0be400c86eb31b60a7a0efc5d30bb6194400c82cd03b302ac0ee86790d0e14cc29a867104721baa055c1dd03e2062c0ee82f70cf21a1c29985350ce20bd400c86eb0156137a0c5c18b03e207720c5c1d903160ebc0ef818b9cc200640c586790ce2512a0f8c45f1e8d062e7a781dd03e20a140c5845f0322361a142c1dd0dce4e920c5c18b003207740f8811706da3a1c2804239853e083e10c916e83e3077437385db0d0e14cc2e985350032300c151916f2c3619420efc1911be5077633c86a1003107661a283cb1b2507360a0813f1d2d06b6c778edc834313b46e8418b9e9e053e28184fb00e104860368067087901be0908001003201bc37a86831e2213dc0a793c1003a0bb4072829f054204649e085a5004e5c9a0a7c0011e221bd427b83a90bba1754328406f8242000400c86ad0316053c0d085d10c86190491f84f724260774037414f824206b430480010e1a062c1d48019039a053c1d686510ca6189c0ec81dd88be4ee42e441d98d5a0f8c76d82892a09073618581ad8316000400c86ad0e1213da0d0c0e5041e02da0cfc0292d81062e00091de829f000417d4121800208e207ec40f13f616044fe400185d6000206fd9052e962932055c5db0d0e174c17a82a312fa193204fc5db0ba60dba02dc5db0ba6027c326404180da01acc71400185d2016c020801905c600040558f471cc2062c1c5405b85d2010400c82e30002016c055c5330a6a16bc0ed8e412fe22bf466b85d7170a1ac4781405b800214cc29a804100320b8c29c805b2a5a0ccc0ec81f10a6614d42d78003061e076cbf899052be2175c6bf861d1b8d016e020800107a20f641de805b000600e47388ead2fe23bb47938e331e8e04c4104870f1cc21cf4b588e0e813f63ec32840418032000434385d30bb60ba432686511a36300c1b98041022e07dc03c806b10fa18bc2f185e50a7213fc1998435063a02140c88199013e39847728ed30e8238b2020c5010002176c2e982e925165f540c8838a80030bac0004025ae5254c41f6400da9aa3b52000c001032200347a4801905c6117c15f8e611e863abc79b85050b91003606f81910032000414d828f052a003417186ad04f20ba4012845908be1a2c0cb81990b9201040558e61075a554c5328121161603f436584ff0c5903f6532837f062638e402a856d0ac615bc73390291eda23c4b3b85050e7a3e24b6a901081570774055831301fa15a4bff40fd853a1ecc0d083d515f902ae1cc83a70bda0f5c692404180321ab422c868b08be09e430481ad0c4e1b2c23c929708d201047308a6503be03f2020ce270c4e177c304838d161e0ed42fe863f1d7e0a744bd81a10ef23e5c61e819f01ee4382012c0df0032000414782e30156053caad85c9039a236c0738dc90082397c058862d004a546428041cd80321ab42318461224a0d9c1d88500829f06447e540ab85d2037c0c8801900020a3c14a82e30d5a18240558fcb2ab6065c2e488db01ce02c40138247038d048601c80371eca37f4282916281bf00641718c050322006417180df2eb203d206fc19100320004147829505c6065c0cc84f701bd03f61bf828481bf00647e581c7016e02d4b8b8079077e009cae981f08157053c210912509c10006174801905c60fec0c88f2b02ca1194aad80551cc238e400686ad032e0b9c49881cd040e13dc1c683ad2aa60c8c07e847909fe3b6c3fb85c9015625ec00082cf1cce067c09080de81fb3cac0e68207032e556c02a8e39003209e404780fd1b6254f405880270a0207b41ef80aa87f7064479243bf87f6023a167d513182a50920d6c609059e17b2006c5d90bd217841df97511b921004241946308be006414a80792ab638e41718197315e3db42e484e714ca06b400644838032100414a83bf28c601e42f085e90bb2) (ReplayFast.packedGroup 6 0x18042ff8a4485a32b049ec8ab082df05bc58242c395764ddc56c42bf8d3e04b415f84470d8e59cc9d281e90db10afe34f8e010cde0afc5838abd15e22be456d8aad08820dec30d84e5260a1cc452a42bf89fa0a9633795010d3e380415286ff10ba487c127c24f26322b1a152cabf15e6386456e429fa72e1bec34b8a7a853b140c9868070834f1e04243418baeb21bb20abc11902ad05b60c5816d15fa069c57f8b0128a64c3456b41a7831605b457e81a7052757146f441a795fa069c6b68ca3057a33d20d3c68f034d06b669d93011a05069e911885d24e64c943b18d3b035a2f220b6c16d03161ca40b6818b0a0601c422381a705b2140c03884fb06f61a3411682890d9256d425183290526057414e8ce9195e1ac4c10429d857a1c945ca42939a8232646838a0726410a26bc58de2845b0dec2fa85310b0608b40ae972f301233a2116c7fd1a81069e6b78deb19ca0dec35e8d3d02ba516a0b6d30d02da062c0d3828884572afca298ab2834f069c3478dbb03e32a6c13881a9916e295a0d3caa128a62aba0b7c68f157e4f5c56e416d80321ab42f9818b0a0601c427d84471db604340d4868f2ade219c3b280a3017607c40ae816f02da00cc06881a7260218ca0d3c68f2ade2174939932510c620444e68283194e0df435b922109d62424115822d088a110cbf181a683e333ec9808cea81771a3cab7885d243e0ef4145828281471a3cab788670eca2174939932510c6204443288250fba1f4c00c86ad1db60434223850306f628040f8829302ba6104420816f02da19842228443045208ac11680a31212069c3b387690e721c6c3dd80bb066e278c15e895a85271a3cab7885d243e21943e9828b1a124b9c5aa41f189f656d40f840598d1e55bc431881110ca20942f9847f0abe1504bb09783009207ec203805883e31a3cab78865269e02740f8815d3056326a0d4c4fb088e17cc1498d712602351cada95690f0206a2149c09d03e2057469f42899576027458242858c2a54dcab441cd8d660732141c68f2ade218c4088865104a11e42f989cd13923524ada8d690c26160c23f855f2ec25e0c3d3863880b3050402c41f186f613a498288672ad1062e0c581f1041f14ac50b8a95160213f456b86bd0c8e2b220c5c18b03e2083c27d949d0c69083e7d1852b09fa083c30a81db048f4c0404e8ab0841f1b3456e8b07157e2b3c9bb93d707ea1fec34a95ef23f6479c85187dd2b3a23520f8c5030032527403841e980060534a1186dc83171bcc33d850319e614ac0c886cd0315077e5838abf15ba26d4542418b85ce062a0eec50300e1076e55e859115b50766ab4885d243e4b5cbfa86bd013a327a0e6c6132ff506b664a891d19e906a61459319264633620d0c6b12ae1062e83091dd222a435c70491d282a718543108ac881fb19d456f40e9a556091a06fc415095902ae72e86528153059ca84400f8266003a04fc6b10671027696c899d25ad01d602280a880bb17d4425405b81962e2a020c69f0ddd005e3008902801f07f416140058d3e16ca001cf47001e19e4342800300da0014020851d2a5e061469b4005800601a4033801d00da003c0028075002e017427084f50162027427f988500b50176001800500ea019c00e80b1013a017200bc003000a005c03a404180063c1c007804100a6014402785351e8239c4af88c3f1e4d01d6007804100a6013c33c86850a6614d469b8f570e5a27c44f489eb0b023d2a00bc0750006007400b9647013901d603a8002813b0014001806900ce01ac036800f00021ea4168405d9e0e003c0208053009e14cc29a889f117222b445885811c75016e02680530d36003c02085330a6a22e445688b100ba227200bc005001e000c02080170002027422f805b03b10276007804100a6013c29985351e0e580c4f380fd1c7501762c0888c80073d3c0018f1480b71a1c299853905120062001c2e9013a00142e986710006068491f4003813a0174002800f0a6614d433885af0e1214cc00785350b5e176c2e9865108be398417581db0352003c29a85330b5e016c05585db0ba6194420681cd108e3b3c29c98db03160004001803911464cfc746409d830a027402e800508be027c17d963b01d2398406f40e98ba6176c32685331c82580c0f88db2813f003c29985350b5e016c17d409d800a017404e85db0ba619440c88e6105ca066408b89ae813b003c000815280bb03a475880e9000a003c02e86790bb619fc2e9809d0a1a027c326856531c6398403c8db105060f640c8844e813b003c000809c81d3061407441538a6614d42d7815281d306b407481d982a606445f841ad81d2017400785330a6a0dd4b4a82fa81d303a400281a1801e00040a9c00f0bb6174c326962c81d3003c02e837531c61a1c60182e4800b00142888f4e800b07a4002409d8a6614d42d7962c800b3cec0028f14802f003c2ed85d301d100162958191002e02741798c072c3602ac1c580031e6a383c0d68004813b0b9c04e401780ba13bc00b409d801e176c29985d30a6a19442d78e78802f003c2ed85330ba614d4bac86510b5e390457e9615052a60ccb0f400f802e174cc55800f013a01d62998535115a22c445f86950bf2223c0ed86c1246d005e0ee81df001e117c04e86870a660a1492d934b0899003e00781a1041e14840a981d901d6))))) (q (q (q (ReplayFast.packedGroup 6 0x13341dd86f104361b1c40d86731e020b5402c89cb07610ede26683bb0de20be426683bb0ca614641db43bb941e1b1c1da812d19e60eec1b189be8777111c34f86c7099a07a476d42998c1218a414c928a876f0dfc26e43b5885213bc26a8523030a2d2a1d8c6f105f214b21d7c4c7133d01d6043804501a200cc03a890487573fdc1558fde87330bb49d242f585ea2ce21c5c0590a4d0036006843886ff013c9d6401189fe13ec1bf83990022625c1c540119afa0df46df861707160b8c3868ae91aba004473a84e90ff620944af83931b690e6615e84fb09fe0dfc1cc8019312e32ac35583c905150e6627d863687170064574437f86fe13ec1c58ae91996371473a947a87170af427f84fb19560af427d9793258633221bfc4fb0d1e0f4c34984ff09f60dfc1c5801914f10e2e34886590cb61ccc30583ab312e13d43558e470bea0e2c6be8ae906fa185c0ae92c687170af497e8caa86ff089427f84fb16d24bf45be436f80b214921b6d287044a637c16f9305318d0d9e6a98ced193e2c5435e827101122b946a84345a632335a185c6c70d3e111c05242f7857a29ba179d3c715750b6e2978589104d0ae615c8a9a85b34c1439187e9216a142428387cb266d0a9652e8a6d054a0b46536958114ba34bc52d42a594d602246e68a68853f1a2422c82a0831706140a7806f00320b340c8818b05f50a2630b930e83430684127c4c303b9068627886a50e0e17bc38593c727b6569426a84c3095e0b8c0d08b051602295c5798aaf163a2a120d0c2e303420a2439b829f1bda093a14fca4914ee2b4c0e7893c85132bf456c8a5315762bbc5558a810c2a14bc220837b044a09bc34c882e849f539455b41a183422b7435a8b04836b13bc1c083b709de0e043048629268a4dfcae380e51052135c0da8b4a845b1a3c42f422b8a1e01620efcacf15f639cc56e41db89aa01620ecc57d2ef505be0b78a9c835f625c00c41a9a4c62bea02cc4f100b1026604c8be682db4e5c575415386f21f4cacd40a3897e447202cc0a300b22c1c0b684ef02a610c421781a918ee1b3a0d4c41f159a18840ed415389de028c02c8b0702da14440a981af0d9d054e1858afe80b313bc051816d0a22054c0d781a900b2107c05f86210c3a0b64451865f14d1016623c8503041e1cdc98080bf28c201641468abb15ee29a41bd8774835306bc5578a9b04e22c1434781a8835f523c0d74153814605b428881df02a6107c16882db083e10bc218869f1c0223ec378824f0b4221bca80871f054a0a7c23482be82a707641158a0502a508ae1158cf283bf0fc455f8add045a10c421781df26ee1fec3e99591061e0bdc4e188fb02320012116cb0105ee2b742208abf06f617fc55783f10a0608b456793772572185c7a6913d240e1feca28813f14464d1a116ca9b155e281467986f10d8a15f457d861314da14c41148852835f4e9436c8635140a06ba115ca8d0d8a2a9c57a8ab915ae2a5430d930926ed028e27780a302da140c1a2801900e25274581822b13f21884346822d02ba0bcc5a9422d8c42126c3ff930526ba21d4c7287130d6234f2115c50300e20064a4e841f28c21a341158289045a5712115c22b1a7a0bd45c84345814605b46b98d4106ce3644609862506890d9e2818071083e51846f48de30c260d1617a8b948007000c32241078006041a037c00300dd056e001815a8673000c9fa433780061b8a148c00305210cce00183ba8647000caaf431d80065ea216ec00311d10b0e0018b5e853b000cbad429980065d42141c0032dd9091e00183ce8487000c14c41a7800655720b4c0030dc102ee00185ec814b000c34540a389de05b4281801900e2523c05180a501760924a6581a702d102ee05d815d0b620b749ae8869136d02ee6828cf716a256c45e585ff0cbd029600c948f07e202ec34780a5048e057412142478c0217fc5b242438df64f4c42e82431775029667d841b16aa17fc052925125d20e5205dcd3f1ae2363c60885b10b7a17fc31285ce81470064a4784470a220fc4281841f2b6a028c24282470d1e02ec0ae9484817756d402b8283017633d2141c68f0a82488c43287d310b22d3a123c511088e56d400c948f07e2107c0518485154e2bf2051c4472b6a0a7422383bd0a061a3c16182830146091cab742c39a7635b42ff86fb10ba4c94939875f171d0a7669f8d7115fa378430982f51725091e432830f313105b6277816c8457185430d8dda841f17cc2ff8ab882db4c340b6416f95120af455d405991222a74555805900ad05b60b6829d0a560bdc0b786ce83b30b0c115830a82db4c340b68469053a0c740ec8abd15b611049af930510ea14ac35d97e109fa2b320ecc52b02da0a742348467063a076470084fd048e0dec127886f25f213949bb865b0cd248e455041d988d20c740ec820e863b0afc0ef422b83420b0c115886f25ad091e55980c31561054e0a982470b7e17cc97d8ad6848f4c041238ac8861718540ed42c395fa2bfca298ad684571c7c97c82c3244a08aa17bcadd160e2afc9ec8b0485eb057433342f38c06197a15fc2cd0de21a84166867d0a9a0a8a0b6c52b09f605b414e82bf05e62af41bd8adb088213949828875160e068438a42f382da0a7415f816f89fa05bc16d82d18d1e0b44bc9886f0e3e488c11542db83422b643238aca85b3) (ReplayFast.packedGroup 6 0x410186cd10020aac8bb81f30d8a115a00ac0b7212a10348828131019600543ad96fc802b103405b9095220a04c406581a300fa02dc84a80f701160584114813f04f2103488281310152032c02287670ed21dac3b687390e9e1dbc3d180bd210a01e431286c3088209c40bf86c30c4a46643cd8297002a00dc8a8417f881a441409880091dd6151c8bb92cd03da544c3c181b922a22c2c42281d30d220b1a09fc40d016e056405c819b07da04fc72d840d220a02dc84a8019026227da09fc019081a02dc84a91050262032c09bc479213102a60ac840d220a032c8298f2b015204163a387691c6d02a6829840d2a8e441200ac479077a078c0f2933d002a0d3419582fd068646aa03ec159081a441406589410e721d9c054840d220a250439e8753016e4254842847901ee056405c819b00fa0fb48cf8137236a0064047800108be1ab40824137881a44144a087390ece02dc84a81312ac104162069105236259ec8d58505235e57b4b8940c980320a548cf40b7832e46da03ed177081a44144a0873d02b2032c022807d22a200dc0fc80b7054a46d45018019233e0a548cc8e61027a46bc395835d02fd02de39c876702b2103488280a9a0a63cac71b407d881a44144a087390ece032c050807d1c6e414a03ec0a1081a44144a087390ece032c03e840d220a02a485d90948153103488281432bde02a48cc813d034502a6206910500120b5c26381a3027e46c2050c159081a441400c8f1f00fb0a6c8cf4079826253d203ac1bf2d890026004804b83764322004c0c900f201d400483a9236900260508ffd0196015409b813d00f201d40ac804b03ee0fb48d78009011e11e405491b51e3e0eb403e845f016d00268d7838d03ee14148da91b1075a469c1ab845f0012414a05bc7f12362468c25d40a988f2032c75c83268143556c03c407d87520eb48d78251234d01e603a838d02b204dc7d38079220a280c09e970308a501e610f80c91ffa01547d38075071a012c09b81f700fa01e41f6813d0152589405083bd07ee46bc13d860912024ab48d3835b06b246e48d88105236d01d6025813700f202041f682171ffa103403a843507a246da03ad105027a05640fb8079235e0c5c05b91051f4e280c03a4327a12a127c8db431786ae0c5a10bc2170302441218bd1a706ba46d422d91b0842f012c1f68815235e53447d381f7236e065484a83cf2da5012e02580c9881a4412025c1bb2356012c09b81f7027a085c7d393a9006603440648495235d0326040807903ee04dc8d580c90376432410b8fa7275246d418b8ffd07da5bc48db431781a200cc09e8327062e46ba193c35100e90c5e02583ed086a0ef4a78873d0e5625ac1a791b108b6469a10bc0c900f202da0ddc191236d05fe22f91b0819346d48d5804b026e07dc10b8fa700660c5c882817f212a04cc06491af1f620d4438e83270e724324b6a8354819304dc18b910502fe425409982171f4e0e348d583a1234e06ec0648355843e3ff2193c179236d0c5e10b8fa7071a46ac09b81f7027a034418b91af07421ef48d34317a356012c1a880a10a92432439c83172d6210f47fe4317887a2c4210bc38d235604dc1d483ad235e469c18b821722090c5e8d5813702fe425409981bb1f2a087e0c191b6842f04f406c81bb83ee1ef209bc07d00f202048cc8989042e087c8bb91b905de441421c8355064e46bc0dd91ab026e0e348da83ad234e3cf417f83170f721f0cb4383bd2c6a2c4209bd1af043e0d5410b915100f2020403e898922ee46d40fb80792a1643241f1813f026e106a1f1c0d9006e012438e87392daa0f8a0ddc43900f202dc8cc8217043e10e48da91b903760eb4c5e41bba332087c21c8355042e454401b8079010201f44c4917700920bbc8828327235e03640fb83fb0e4e1dbc0dd827900324cfa1fdc131027e04dc84a91b10fda414a193c43901020fb41fd832723690fee8cc84390b5602041f682ef220a0feca8891b487f70ef410b821f1e7a469c1aa9151006e01e4040807d131245dc02491b903ee0fb4317928b2a160feca6890c91ffa53c439e87b70f8e1cacb438593026204fc8d586cd212a318c8d84355a3720fb41af835b06aa46bc8d391ab0aae57cc18180aa887346641779105042e454401b8079010201f44c491770092087c8dc8fa7087246dc0cb8191033242548648ffd08860d7c1b0835b06aa46bc8d891a7235612341ef444381a207dc03c808107da1c74b6980a10e7246bc1c696b1077a10d221cd105027e04dc8d8843920a510f60c791b68873117c8da441ba362117c829440d85d6467a203c279003105fe0bf91b687db0fb48da43fb81a2032c1f18fa687db10341f69095009e12bc1fd805887db46d41f691af0a2246da1f6c40723620d7420d8ffd07da46d4281805900a646ac23e9559254d101e20391b488370fb48da804d080e0162206d1b1080f143c8db4401810207dc1a182fd18810fee28991b687db46dc28991b487c753447fe43df87a250c21eac8a314ad0f3e1ae835106ae46c48d591a707c21234a18429d853a1814a8f43cb81e6549c13e98a88793087c4c143bf83fa530a1ddc15d15261e743308669260a298a1dbc6bd0f3a4c14b8f85cd0b8a49bc17043b18c9214b210dc4cd0d8e0eec40d86731e021bc410d8653085e10c447d421b876e)) (q (ReplayFast.packedGroup 6 0x2f34125885d243e4c945e792610471094637a95c306164e9415282870031092e1178bc9044e2f045e5939727622f1211cd319067a2efa117cbcb179e089c5e0822f179a17cc9808bbf09fe111c26395b52ad24c6c02b422f81122f2a115c3930151089e5e58227179e1aec125921d1619089e0448bcc843f13ec0eb405d8c32100c02e85070a16096c12c84b9096e4cfa0f9c61904520b6a046c08d0452089c3ae41e986f6100c1c941a38682068a0f2c45d2206034c7c841e384ce019a0b0c6c70db2111c34f93a503d22452007c00f02c102e600780b883b7003c11541d7801e0e2a0cec00f06dd0166007805882b3003c0ed413b801e19aa099c00f04c50486007896481f3003c09d40f5801e169206ac00f3029033e007825c8167003c57040a7801e3bc2041c00f09b901b60078b8280d7003c49f4069801e1f12033c00f07990196007842480a7003c4e04051801e26ea027c00f1351013600789a28087003c4ca4031801e12aa011c00f254900860078030803f003c041401d801e23ea008c00f08d2045c50f400f809a014c028804f07ce003c00f801d0042008c03389d900ca01340298051009e0f9c0088043011e48049e389b88087010c026805300a2013c1f380110a06033a032c065009a014c028804f07ce004403389cf13ca1d844ef4067809e014407a4065809a014c028804f07ce003c032404f8022013c04780f900ce0ba417681d680cf00240218011009e023c00c8051009a014c280890f294a04cc0078159050a269c0078a2f12de024448c404f829e010a008c0110366013400884fb009e02cc0cd4011921a0144007804300a6007c00e8021009a004400080d506fe001c032c3c113b50046032804300d2019c035806d0022029c3d48be6802301440268053205a103c4e880110781029e3318051277201960c2837f00a201340298043205a007c00e8021009e01941e080a713ca0ad44eb40998132477a028c0b3024206741f8800f0086014c00f801d0042013403681e3207e5be41778019030a0e0417882eb07de00243088051074205640f2837f0aaa117c15041e5a9be023a0acc00f12460564517405180a2013402781c683c704840218053009e140c28c8521094a01c2099c04314760eec4d941218086019c00e80b11ee2010c033801d01623f2c09982e908be003c0218067003a0084026804f00da066c0a787df045e10ec090891107ae0e9c05d41338086019c00e80b10dd9017e0ae836c801f017c175805f05de017c028804d009e0bc4007840d03ae535c84e8f69230103d6029804d0781017e02f80b380d2019c035806d0f51017e021805f0dee013c026819b029e00740338133016603d2099d3450086013c026819b029e079403740f98086255c1dd897e80bf014c0f986cd0112370c43f89b3123e288411488f7043e09e44bb80f90f5608e451d947d03c61e5c12a82530f5e04cc163934f0f4a336c02f871883e709440f98a3a84a3625c10fc0190085085e30a8fdc83f35fd41a241f392ee26cc15e8a3283db49b438841e5921a14020f1c9b316f228820ebc051009e42748c082ab237903e607c891e82b3095c47f40f99442079c4bb40118022264a021c043117e022407c4043911e2254463804311661854c0688848087231c43c805100860134027862f03ae22c435c861b02b20bbc1788713073e002444a82d1111e003c4398497002e4eac0f380cd269e5f7c701917e82b3231c0f1804d009e066c0ac889505a25b8444741e383c613ec27e889f113a231c31086bb00a601440f288b10996370c2ca88b9115a1a3c2fc944c83cb223c46389791111078e0f1890d0a02231c0eb88b1263221bc9a2886b1135078e37b88c703ae22c498c886f0e3e246c9a2889d2602180444241d7918e014c6e186271172245c34795cf113d074e30089bd05a106ee30b985a837354cca35846f09461aa41b141a3a8c252b41ba931704261b243158773088e5eec0a480832e72111cbdd8149295a131c364862b0ee60dd498b82130106108c20c87d52956558c82786a9070e0e240b0906282ff12cca7f93410a0e0ca41bb83f13119058635689c5014904fe3618240824b1834ba340c98c2e0de41fa83c6817b623c57e40b98a2608aa05bc7af10e64d4a054c7fb10e631b427240a180322a02045c4a50916111cc22942a80fb4c5ca568ca50ae901e68319317295a09cca1240638ff621cc930400386e601dc3ef80031cbe2d5c1eb80ba80ab19b46b2404b96d60442007c00f20020b9c801400f801e014402783ab1fbe04cc02587570249012e0258051009e0eac7fb81fd1fbe04cc160404b804201ac13c805504f2012a007c069003e003c13c9299001e09e4010806b04fa01560eb8ff0801f013c7ef8053201a405c23e901108f201447fb806900da01e402a87a5001e1b34270850f20290156029900d201e0d44028804f075621ec7ef901708fa40447fb81fd02660154031933d1fda145c4b083fd081610144ae896f070a256203cc051009e3f7c029900d202e11f480884791fee01a428a8e8f0d9a003c3d087471daa3f5c22f9014809701a400f950c808b57cc3148948806f0a5c10640158e8659ea004c0091ffa06648db4009809602e4206800907da056405480b7212a066c07b813f04f21ab400a91b5014203248cf91512332) (q (ReplayFast.packedGroup 6 0x1aa419295e324265ebcaad805107b60da40c283e680a30c9430697af2ab649540ea82790046032435495e32652484c092807b069a0dd41b485a70b46518c10e813904420f9c0288e39053e3b3400082a500120e7c73b8572824b0c9430697af24aa075401186a92bc64ca4909801f320202bc07c803101ea1b6c16e82fa81eb1834bd7955b07020494a9e839d0129008e30686a9064a578c01197212f62033407a99011039008e064814724260dcc30686a9064a578c20c801f0232052c01184f52df63dfa0a3c32524aa183435495e32f5e03343bf921305360a5c0a380e501c60a5c14d82fa828f556c6f2821d07ce061417d40cd80ee046450e80b08193183435483252bc6484c1c083b92622352c07380b106e663fc01385b709b65e5c08c846e808b0e941b580e7008a0a74af940bbacf61d6423e825e811b12ec23c808e81170c0cb7b83a32d8a15ac0e283090175017636a8ef680b71b142cc93ba80a34c54ade80508037094402d801b0e524c0c128805b00361ca4582868f244621944128a57265a0a9200dc24b071a18bc00d805d00360e34317808b09aa149c29181b704b1022e045801b04a2092c26a869f0bea13ec56e93770ff61f4c41296eb061e11b40ec96de8117006c125838d0c5e023402e84fb011a0e3400d84d5293a022a05bc1b303ad023600d84d50d3e016c128824b0bea023456d93bf2a8a21cc57c88250d8a28aa00dc2510c2e092c00d80b7095e131c064808f03da195c9e140c986f2185c2fa8ae92786141c32c880710761f74412825a816f006c02d8251049602dc066832901922b74363948b291e17d41c68a85028e55ac043815310c903361bc86170bea0f0cac587d881930ca41978afb019221946fd943315e50326362869f0c2e17d441294430c7102de00d808da606094200dc05b04a2092c5838241117622f41bc86170bea02343ec87dd0fae1f3c403883500360e5428598392b1e62dc31e408d917622f41bc861707860f1c54c85f50d7a4c8c10b81ed10e621d40668353104a1c8cac798b50a15021e27b846e80b70224128824b00b62c141bc8617010e08ac577408794a614bc1bc861701526004555405b816e5a1402d405d84aa02e4900405b8dee09441bc86170496090404383930ff6201c43997931182231455792bf09d2141c285866502be12e4ac383790c2e17d402e922700b60322043c24b04a21bdc12081cf04a21bdc1209773106a487cbc988c50bea0de412588370f9e0e5441f87230fae4be430b89d5062200e42c4852f119a0f1c28584b9010e4afc27481e9088a023402d41cf86f2185c2fa8af3114e22ac3589793199a26444398217096e12e406b87d30fba209400d83c32b1e0c642c7941c816f1a9405b808904a2185c5828aab14a6603454b40b784960e3431780b708663ccc17186f70482094412582330f5e21ccbc98aaf14ae563454240c98fb2032205bc24b016e1c1405c862f071a48047ce961100b102de044825106f2185c12582e32836097405b8a4314e2073c55240b786f2185c2fa82630c2e207c2e18ac3016d098e52b8a8515e60894297872f0ca909765558a5301422bbc11297db0f5e5632119c3790c2e17d43e987dd104a20ec1ca937d046606ea12dc8490549096621b8a0d06e6285212ac4331f3a08ba128c255017f2b3405f825084ab0274567424b87ea092c5674253a64a4dda125c24b07ea094c565868f24460fd41298bff1595094e1fa824b04a6095442e921f26462a2a12ad8d514e9094e1fa8ded15820e34a4e892684970fd4566824b04a30224565424b87ea02fe36680be848329845734239955e4e5c43186950a5e110422a8a9a80f31a3c12588610afa08e435a84b30dae1be4431886704821f9403c82d884971a3c42892f90e3e4a0c9a042398bfe17e455f921315e506e656e81b915b62a8415288d71491073e3498589039e15120dccc7501122b6206fc4fd01bd022e223808b028e06e2117c51f00b1089e00c8aae83d30df4144417b8112028203cc2a9266d001e0bd80071782089c03c8bc3096607a45e6989705c62f245e78c310e1a2ef20f4c2270d1e001c5e095cf179d05ee00c82a480f3140c00380710549001e5e78007045e2f340d782a4800f08bc5e6807909e2001c1178bcd044e2f2402b85830d9a506c9074079844e2f2400380570b0601e41178bcd17865e4c439882518025dcc22386a504962ef2003c0791792185411386c902f65e4c439822f179a089c5e188252ee62f1435186f503d22ef422384f50e1a0c9405280070f9105ee1138bc90d6208bc5e6817b10e621c4762881109e2111c352985527b62f120bdc0792f26089a03ccbbf00f208e403c8bbf044e2f241178bcd0b0613c40d083e5177a17d45d3817b10ae5b1c3538b9882f7160c27c8615269e2094c14863906520fc49ea84a502f6067203ccbc900f2089c1288873051509461178bcd0d4a111c1138583178611e4762934f104a60a4ac79681177a55d4125c4f50e1a2f1400393ee80f32efc1178bcd0dea015c36484470d4a01e4052422f845e2f242f982270d1e1be442e921f05162f3a11cd46100ad08be5e782270d621a3ca27843f045e2f142fc9397260221745df921f09fe4c6402b81a383462282117d2c3044e5e4c98c8bbf2f92015a113cbcb044e2f041178bc904a2) (ReplayFast.packedGroup 6 0x548ee80dd213a00f423e91d5004a47641ae800520c204bc01a80470e964cf400991bd079607f410580748027037484e8047000a418401a812f002a477401291d906ba1d2c99e803d08fa475423c802327720be4004820903f6004a01ec01523ba008c01291d906ba4ee406e909d000a4184079812f008e00f402587450e9a1d3c3f98dd9097a0aeca6b404b81ba42740029061025e03cc01bc111080e044a012d1e101ba4274002906101e604bc0129115013200da012c0230a06014401291d506ca00548ee80dd213a001483080f3025e011c78b80eb065a10d41c6804b08f212c4a1883432e260f748e982fd0c4e10046208315003e1ed40a8874d237a044c10582792482056c8f1404b81ba4274002906118f605e4034402580a2008c281801523ba037484e800520c203cc097804706a611f48f0803d011603ac03091d3009601fc1c68407004901fe0c58432809700548ee80dd213a11f41a9800520c203cc0978e852aa2012c1c6858b300e478a028c05101ba00548ee909d00fe475423e83bd200600148308331002a47741a991d500ff0f448f0405180a24782030c36b00fd0146011801500a24754046806080ff07dc03f8151003d023600a91dd01ba427423e81830117001483080dd213a026463d40518046001483080dd213a014463d805107c2140c00a91dd01ba4274002906101e604bc23c966923a604443a587bf00c203841b296cf086a0bf41c6888a80a30054028806183064ee2028c18f00d1008e011847923c2023c05c91de8047014400a91dd01ba4274002906101e64a9c00a91dd01ba4274002906101e604bc1ae835906c20d4c01191d923a6478c8ea8099024246f403081230ea21d1c04592411da9022eb4683a123bd018606e909d1e2e0aac045918080a3014400a91dd01ba4274002906101e604bc023847923c211f48ea81110e960184b44966701ea4762030c0dd213a001483080f3025e04443a687f3002a477423e91d500c2130406491151d820aec8de82f90119032606e909d000a4184079966a802b00548ef80b923c1023600481fb0412080403ad18123c601d48af4015a3c2064400a91d9000a418486b8185222a0364693403d806a595c99e80190e965b2a00ac0151d7a445200ac01521ae477c7308fb300d2037484e800520c203cc0978111022a1d141c6873904da00f2034d0d7000a418406791de802b0014034801508f20146002906101ba31ec84e403d86e2357c21984931f660ef40284015800a01a400a808d007a4782046c371011254ba034c177013100f606e909d000a4184079812f222a023401b4015a3c205e488a801523bd00de0828110802b001483096ff09ee3ecc1c681a503d5004e8f192a3230100168f08185000a198c8ee4005800a474c23491de800b12bc88a91e1011a004c06e909d02620d64002919f01ca005401e91bd029a00dc1e4806923aa4ee423e82ff1e8a5a5c86b838d2a1500de8f1820503fe457c01b9180811b036406591d920060f64078403d8026039478b820b040607f48f1915f230206fc2b382c32251001688a80d7002a081c00291bc802b12bc00980f90192037484e91150262011cb3387f106b20232002c209040207ec8af9181052e00149fc4013a3c2037484e911502623ecc06891df08be11a48ee91d306b2004c9dc82a721ae1bb407b811f01aa00f400a91d4807b0024b89803d041207ec8f1856b230100f606e803d2139035608f91df08be004c9dc91dd08d2474c1ac91151f66034407c91e101ba4274098804701da04dc23e91d507a20d94235834301aa10d48f182fd237a0e341058c40826f047c15386ed0371047e7d982a721ae445406e909d0dda034409881368027477c23491d31f6603e48f08013071a0e448ec80ef0316047c0474013a3be117c8ee846923a60d6407c80dd213a4454098808f08f2004cb4b40f9a3c2076c8ef40f587be474a009c013254d02ee06880bb1f6503c606880cb1f6658d480140dd832e4782067ce611ef501fe8de820300fe457a064d3b91cc2477a05dc0d90196477c8ec964920050256021979880ff46f40fe820b230211248f14051ad62400a011c35306b2475418191d2800b478c46981bf0a96084c78b80f1034e4274002844b014a06f4a8796c50ab2477405d91d4800b3c5c469844b0485000e1c086a9064a484c994802300061a042398375000a5ec420b85a1012a556c07a9861016212340cf4005a426008c354832500061a0423983750bba1834af19255070216dca94967309b6049400f97af018e038c07280dd07d25b04016831f115209e4947812b0a9e05947248e548007000c028807f00ee484c30686a9064a578c06485b7019e008c26d800481935ec4a3182828007014403b80c90c1a1aa419295e32652484c92a83bd071a07043d6802701625ebc0018247003201dc01380b1101d014601180c90c1a1aa419295e32652484c92a81252f5e556c02881c1063e1eb4798820d0506009c05896bb2782031c47696732d820f9c00c808f054a03e409c845102d104e6192800481f354a40048573032e06440d58d2706250146192860d24261aa4af1812500464ca492a81d500a22cac07c83751192023c17793b881f30c9430692130d52578c09297af00464ca400f80af01f21b9c07a412586e6106400f40518c1a)))) (q (q (ReplayFast.packedGroup 6 0x2f600380db17f102ee043812527c902b69628a9a808b011405d8cd2808b33540228cd10d621a3c548948502ba3242038c0bb19a601c466a8a910d76258c4b3804519a21a3c25980ad2892141ca2e88111212036436986d706be082c00c82792ced01165488045199e006401d8bb0817701146679897017501c623c80711521011666a80bb01963304064885d152202f4a4e8cd1008a286466940458196011466040cb95220eec64840c9a43e34d205eccb50c2a15dc64840bb80322a42022c4f1008a2a4205cc1d71272023a05bc4ff11dd02b6431887124650036006840718f502ae183846e814718240564099817201ba048c2eb23bd022e041808a811b086c0ee408b80b210c4217801c80b301642964087a4260c9430693e507720dcca9c407f94ae01fc5288069278e295465b80870116294c0399301148d022e909857d24aa0c9430a86b105161a3c4398871104a204431c86d328760fc4257844b27ca0ecc2378043019a075408d4087949a4f1c52a869500fe294415697c080ff01fc0348087149a0c946a58a472b0a294c358988f149e484c2be868f2f2625d44388a491022111ca1d408780d214ec4518e1d14aa05d434a95cf26024e5c5248a4710ba4d6c90f9319149d01fe9e38a5480eb04b414c406989ea01d40348b0680eb01a403a807f010e295c5828acf0c02089434795990cd24daa043c087098e1b1c03f807500d2295c5678601044a0df40458b010c2e28e2045c8c52b0a2bcc9cb81090d420102043c07500d206e452b8269159d01fe0348aae80eb13bc0348075077a03bc1c68b05299601e44328add269e111c27f81a315f6000c35989ab15e64c4cb408231054901d60348a5700d22a6c039806915e601a40398695054a2abc111821480d301a403a807f010e290c3009301153e01cc552869529c1021e0348a8680ff01d403f8a41054a188c54b868f146a051203fc8a30d7a01d430082a5264221cc43788250e3e4e5c92886590d1e48b4577837d24262b2c2be80030fa202f203ac4f5155a01a627780ef09ea01a452a871710de4924a3e8a9880d301a413886bd15c901a60e98a4080832a140208a750c4229c4537980d147d0186034806100aa05ea030ca71150a010453a8a8326064c0453985f914f656140304069808229d45428a7f00d2010453f801b14e603bc53a8a8501120284bc9805310e629ec51f88253102484a034c98d150501065388a85008229dc22086bb288a217403f8a7300d22a0ca29939700ea028203fca85008229dc220935f260a21d490c8a6e808313fc020407594f601cea2b8002808301cc0208a7d088e068a020ca8514de1af4094811d263221cc438934f0f3201d419484a10fce15f453882bd04e2028415782b3008101d65428a6f14e20af447780a080e729c45428a6f057a204c050406d83660162034ca850112018617b80a080ab161c5424053af264b84bb94051899a02da016c6a50d4e1bd419c802d06d60152022c6a7003100b6353811b005a112c122403f8a0622a403892dd2bfe50aa01dc03b059a00d417d817d0d5a01b40c281810de21bac74f86c508be3f9404d403b859a09e401a86cd2bae00ec329803f0a06020c0ee83b500a6011cb8b81e5226e482c47391ca807f0b3401a803b0de2575c044803f008a0a6c22f846300e601440308ce91a8208ec6d7406182ea018468b8d2d0d2a45b49eb8501251633ea030d4e30d2a335411d8d9e80a302240304045807e00d416682eb00761ab437895d70dd61b147408eb304f2022436682a3008a014427b847480a3544c75f86af0842194c945834900a201a4730847480d34a2c1c6850103ca028c39f8301031206340e18d6b0f7a150c8c14045807e0bac01d95d7008901465578b071536295c57d8acf045260ec3008720808b04b401a8653008a0b3435686eb0d8a1abc378808900a218a405596af08b622a4718806183722c1c11c8af280a312bc22d85012726077a01fc035059a0bac01d86530d5a1bc437586c52bae09e4096803f0cde5abc2318855008a18a422d8501241646cc8f9913720e24e4c5e3403f8c4600d4166803b0d5a575c04786eb0d8a1abc0448051007e01d40488d1500c24a2c3ce8441170233e201fc03f07762a62030c057193234543a48d0680a305d4bdf86fe807f32646468c9102ea1a54470403b8b3215f4044803f007601445438a9911ae2902028c57d0b321684044806130761ebc9ae934f10d236740b68af880772abc54d803b15f500fe2cc803f2bae01a42cc85610c4601d48a2805080eb188c03f406980d201d203fd2cf10e238fa03ad5d700e101a62cc85a100d20eec0448c9880d305d44de86ff00ae217435c921f299d00fe2d08089007e326c6748cd504ee4e5a01fc5a10afa01a440c8d9d00a2372c01f8de280d3492438f983b1a824e5c696406194be2aba028c57d0b32337a01ac035011201361728004806b099c132803705e2099c13282ed006a0e6404786f129221a84b73864903c624e402686ad0232061c0ab81cb0a0221540ca9860809b022408c82bf010d012e1c1957a808f146c117403d832e483201bc4d909b6007a01ac04d00b20ec43784025b0ca2c12011d3a52bdd0056277832527ca1834af180648027556c0c08fca800b001475e80bb2229001606e909d000a4184079812f006e) (ReplayFast.packedGroup 6 0x60c54e817b1bf605a45524183830205e40b7418182f6104435786bb0d7206e402b84c71bfd05ee0928aa90be60604555817b06950606146812482f704940bd80570d7205e496d80d882f705ec55286150822515c3628597153a52b420181b90d7637dc0f64179824a05e4554828d155605ec0398aa482f7049434a84132f8105e6092850302f22a9434a93972b9e21740dc921f2632015c1a08053124905e6c47800282df049454f86210e2221bc38f92fd24a2290a056c3b515561ac40568a9f2fc221cc1be82a514860494300822303a25df4552988f00ad02b61da8aab0d6204942149335251615f41788a4300b21804056416d846e00b20a3c16d028e17cc58b8b93137a2d420b6c16d04ae30445db8615301a001a0b6c00502cb0ba4004410f80a64832034c0ef022a2c042f992130afa043c37c8865104a41d40b29457160a2b3c909857d064a0e3408a863b15ba0d04034840882cb2c04909857d022a03bc83a8003159d043e909857d022a196c3478b0528ae000c56792bf18e241d206ccc89011333ec90c808919e2607406c408982ca33dc087808919ea18a40b4c0352d5d022606c8089184e1a5cc028cfa8113059467b81b1168a05a42be8cfb0112015a0b4c16519ee043c0b48cf50c0a18a401a864c82d305b40b4836682db059467b82cd0d3a0eba0b4ccfb01b218bc0fc886f0e3e48720b2c16519ea03645eb8cfa82cb03645a2860119f61a3c35e81650b2a015c30d944c82cb03645a2860119f61a3c0b280570c3650e40a24165821e03643478cfb295a573c1b3410f99d633ec12480d880f3045403c8b048103043c792404f810201ec02783732801057e06e827101e100960128292809b0094026415b804a1ca20abc02513f1049e012812682ab00943464153804a0f4a0a8c025196d052e01294f88293009464c4147804a2e4209cc0251a7904de0128dbc8263009468a412f804a2952094c025153104960128aac8247009457c411f804a2af208dc02515fd04560128b06822700945dc4111804a33a2084c02519c904160128dea820300945fb40f9804a304a07bc0251b5d03d60128d4081e700946d340f1804a3382076c0251b2103ae0128de881cb00945ca40dd804a34e206dc02505c903660128cf881ab009458c40cf804a2d4a066c02515e1032601284f6815b12bc116402d804a2d0c5a0802d166e02b41248b34815b00942238b4109fe068c59d931910de4b6438f8b33272e000c526402d804a2d0c5a089e128a6573c0168b35167e1a5459e8a4d013a01cc599402d804a2d04a2995cf167e1a54526958513362cca012c02d004902ae280800a80ff01fc52240a98152477a050c1e700ad011e1ff82c6807f0524191402d805a13c40d0852d05d65a12016c6a509e6011c9ed81a1005a02ac238402d8342011c9268701005a146401f40558dfa1bfc32d865d0b8207bc16f403fa83601549e386a5007e3f2a016c1a109e2148c293814b0059018e0aa86e71c89014e0648025804a006402a402580a6018c01283bb00a9018e050802500a60af4171870d312e331430a80250142391c15e82f500a9014e171870d004a625c0298cef1a3a2c24647837b088e033c23b8cff00c6009430a80a1104a0e4c4af873281134eac003405385c61c3402a8025312e0284056805301122d3cc4b82e30e1a33d4301837b004a111c05086b109fe068c66b8531245a001a044ccf50d6210cc0448d03095e4edc4c84053804a0b8c3868055015a0284145826b1912035467580530199035622380cf804a0284067805701a313fc0d140cf851621cc9a797fd000d02b6c4b82e30e1a00940568441019e33d44cb935e819f009405082e30e1a625c05684b32fea09aca7280cda4fe33c2056c025014234443c78366811311dc0f686150c42340a02ad3c7004a0154044816e80ab028401286b10112228c91782a4804b033c012860b257603bc0678a57015a0a9412b86190142034402a8aaf019a6164bf38836804b033c55780a101a20154056808914ae2bcc012826f05721e4a056c0d1019e03341c680a101121a9406a86072b4a2abc02a8a570d2609bc301822506f6036406d81b931122bec29882a50c3e02b206dc60326ee16e43fd85310ef606a206ccaaf04de1a4c1c68af30a5e16e40dc880d0afa0cec4d540d5819e2c02068c0cf312e2c04171927f249a033c07780cd01422bcc55785f508060dec0f982a4819b03349e38d6330d24f1c00c8abe819b033467d9589044d03369e38abf035e4f1c55f8019249a4f1c55f815d1ada02846ae80d51a920344066836681a35824a0188dc819b111c65386b7019a12bc06840d5b09a31c4bb940d1914235a4c048bda819b11e449095af10725a0442b8d49269e13fc0e681a31ad102a64e983a9071d02869e38089019e294c55582251576180c58280d1081e0dec05482e30142033457e8a130f3a1ebc9ae930501aa21dc9bb8aef263206e45188af681ab163415240a9ab9649fc57e8aef0c2a5f6c05440a18112033c58280d1081e2aec05084ff13ba06e2067c0cf0031034692680190112569457e93db249a2aec582861506f60972067c2e3000903361bd861501523d3442640a18112028457e801b05e50286044989701424f1c5658aab160a2aec0808a5281972df42078b39057a2d22064c06909ed)) (q (ReplayFast.packedGroup 6 0x1669c5802480ab111c263869f004a34ec02c80b711420ca466b8ce30d8209c4580815d00aa219442e82cd269e49cc4cf82df0afa171c2ae4059804a362c580805386fa057402c971e809700e400c8b010032018426380310032111c01286970093009498086f910ba487c98c8cd711422b22021c1ad004900c6012803102e900e601c8b011b5228b40124039804a00e456b8e131a2100e62158024806f310c0018c6e8063000ca40401d81160bea00ac1b302de006a001c04d24aa021c00a84ef00a600e4909857d004a000c039801c8007005427780530072484c2be80250006007600e8d1d00be2dda00ec02515fa1a3ca65886310ba20449928861056e3442001c0392426515ca9a80030072005427780791ea1000e0248003008649540ea921304320c94354803108e6012c12182dd006e02bc00e403186420054024925503aa00c422880af0275010e92a81d5064a18343548333012a03fc13a844b034e042a001d21306e600542778003207e00e41d480ab00a5000e00a83a924260dcc1f884ef00a6012401c832524aa18343548073000618ac02184732a5e018c04e816b05b9027615081070151010e001862b00e600541d4921307e213bc02980490c1a1aa4340831d00860a7c09080a88087000439a4015a4aa07549098219064a183400a8ff908de1a04225803106ea010c9f283b901ce024c01b801f1d92135c9508e5e802b49540ea921304321aa408b81190086005405d4049864a484c024808724a90126357857d004a061c25786db0c9e2bf201cc04d088e0c9492a803900921b1c14896728093012492a921304320c9435485b71192021e14d8004809300e492a84470d920b740024039a7ce0c9430685e7013a021c0298039072e00140008f5080734f9c2f3809d010e014c33b84472426495430686a9251e00e40028a271d920004251403988f249549098219064a1b3426396730642046414b829b003e3bcc7828f0b1d96031c01c814106b201241df409d88f20c941c680030682156479483351e39009608d8025026e03c406e83b701d501460d9821e804b027427d809d00a2009457e409d81d603cc06e815f0502046a045c2e90009020e0c9892a80ff17cc2fb80e480f301cc28040718142001a034c1530d1e015c04f981b1b71019631882e080b34ad402a401b803606e201ac01b037200d4aeb8b04806b0454027868f03e10086112925110ba49cc9608a9a803b008408b80a6803701a400d801d02b5006e02c803500d2006c08f83e5018602fa00dc06902360544027803500b20194112801b26c613f47a6406988560162032ca511bda01fa00ec01d0069016654d8a57022a0194580804d00e22c14347925110ba49cc02c4065822a55a452b885d24e62a6c02cd47d009d00d6034803500d2019402c804f010601e4347876115f901a6032805901de01a408d81510252045408d97f510e64ac441282a504ae1f44bc38823037615f409181e1149602fa034c059009e0194034807924a22a6c138813e80f3494442e921f1a5e5fd454a406980ca013c034808b0d2a01e2045c069009e019402c81150236033430a81512fea21cc43792f9104a4ac43bd8659044a21349a182a504ae09343e895090a7a08f2034c0690107045402c811b009e0194c18812880d3013c032805900d260fc3b08a9480d3019402c921d00d221741298abe80cb0164077812f14a2220c4408a570c2a17ccbfa86bb00fe21cc2018825020607b410b8639096a12c4104985080b3016403282a480b30164027808300e20132041ca97307e2c1203ccaf3307e0112032c059009e04bc016806514a50166366815b28a600d603c80ee803b020c01a8059085e10c400e82fb01b601c601d82a480b300d4329804101061b6c02c4065b0764d744348877272e4c845799585297e2afa020c065022a04a435e804f054a00ec4a5804080cb01940dc806babae0132032c06500d62bcc2fc804f054a00ecb95804080d72a6c01a804f0d3a1684bf282a50dd62bec1598b7880cb013c03294c110de492438f939700e216841528e2120660102032d2191c2a21bc02092490e3e3884a3e85a1149a37ec03f404f955e05ec04e80ad02d203bc027806b0dbe016404582d305aa2aa4032801b153901ae09281b9015a013c3628057013a2a7c0b480ef12ea15f49ef404f82d203bc056809d009e2a7400d8aa901be1354045404f82d203bc056817b02b21354679804f00d50496092816901de02b404e8a9f043605e20bdc0ad024a05a4077809d153e020c0bccaa9131a2aba06fc0ad02d233cc077409d82d203bc05684d502d203bc04e81b300b102760b480ef155e049420f84151552027454e40ad82d203bc0928aab0d1e02b454e85ff155e1ac406f8179083e2aa430a944c82f305a407781b301be13f45578125155606742618dba82df130c10f40df955e02b454e812526062a7a056caaf02d203bc0568a9f155613bc99480df154a0c3c0b78785155105be0568a9f02d206d407740ad824a05a4077898d015a2aa20b4caaf02d22aac358816f02d22aac0928179153a489442e921f02d25314555416982f604940c18a9d03022a7c314816910ba4b641bd932526324d0402b935b037106060928183153a17fc0c0817b0c421c44439886f0fa61c7cc3a8dfb061e19bc5524169824a) (q (ReplayFast.packedGroup 6 0x4e00b808b0bc21764003801900260b2c1648f71014e01f2009c019000e3dc4049841c8023001c5f3400d81c6518a003c013000e01b422f8012800f001c1778019000e008c166801b0042006400380170592004c0a6809d0191001e770801f2ab60044003810d001a532c433876502e2004c22f847b0066008c00380190d9a006c006801d0536007c00b84b70972022c73e8009008226140c9892b10d9003600c80070d9a006c00f80130046117c0128167219643540b38017053600cc045808321be42f486384b7046a0032012c0231fa1004600c8007003e005c011801308be116401280c9009200b4b1a802900f6010c0088193005e133a014c01f0026008c003801708be0094234802d2c6a032422c80c5014600a401b8193099d00b60648017015201444a29463066d009636681550036009407b80f50966057486f402582961b3400d8017299e21c443788750fca4be439183bb0262030c0558156800f007c01180190026117c08c8039005a00fc0038019002e575c01e80b8800f0094003402d802e00ec016801a807f005c0aa8101004200f637880e100cd00e600c80170072042401d81128073004c234801908be00e400b8bb7177601cc0318bb32692011201cc017007600e400d401f804600647f795d7003600f400f802d0073339c1dd8c96805b00b401c8d3f264221bc38f921d16a100e611b94830c022e4a016c105076e04e200fc01300463fbc0cd811d007a006400b95d70036050c01f8047003e08a415e80c900c200e200fc01308d20064aeb801b007a00fc35b80f5299e21c4437879925f21adc00c8447002e008c00980c900c2055c95f86690562078403880810096007c364857b008600b419f8f51001d011e0118fef0032575c00d803d007e1adc0238585299d011e0098019002e575c011803d003600fc347986f019201846848a3d16a900fe01f811107f2326a01fc6b1299e21bc38f94cb0776052201ec0192bae055400383c5004b3044a418bb68047006435682790026005c22c818501321b3404582cd004a00ec14d828f2bae017c0118199014a023c362811908be07243788971007a019c73080c702ca006413c80170aa6011c13087870e72120449796651ef900f653280091c72011a009c0910026053c0eb824f0027013c00b803d2bde00fc009819b0a0201d401e80132bde066c027803f0a02023cbac801700a2015403e9717016a243c7b188da807f005c037803e807b005c02b806f002600f40cd4057802e017c0b0404f81223f2a01fc013033500e603280ec802f005c00c40358cfa1a0c263803e805b02bc060805c8037103c0a9868f0036348c0168cca803700d4207868f003603642ff808f088e4c0c67f80d1263a015a00dc40f02a61a3c01a8d23191e60142078153006a348c027808f191e022c00d824919fd006e04a8039293602f42be93ab0035013e04784ff19fe2634770806e806b103c1e28152805b09c473a84d1019500867178938803701a4661827100ad00561f8808b1c72389c00180b1010a05941f980472c4e1e341a88ffe8007000c00a802c80070054001801b009e074c1ea401b94ae006c582868f0042013a00dc003002b006c0358035002a13fc0874035809a00d402c85f3260201fa02cc06b02b50156029808707a200c200fc05900aa007a023c207008d01fe1468aca80e30af4038404181a6035c7c9402d82b6000e00d86c70005005e045807f0012051c0208615051621bc38f80ad057a00b412b801702a902b600382571432033a03fc08b0012575c020861500fe095c0039831002e044a03fc02d0d7a4c8c437924900fe2a9cc1d80d480ff2d1c3b080ce80830d1c03f80412ad2217493980ad02da2c6a056c257044a4b045dd404181ca095c07c40038082000a046c08d0005028e051800281330264001407580ea000a02dc05b000500ee01d8002815705fc00140a9824e000a053c133000501be0378002814303a4001409f87d6000a04ec0b30005025616280028113324c001406780ce000a043cdc300050206416800280fb5f5400140798506000a039d6e30005018e337800280c34e74001405f825a000a02cc59d000501562cd800280a7166400140518c52000a025c627000501263048002808710b40014039882e000a01bc427000500c63298002804b022c7dd400d827a2e32001c0030072130c02840038072012c57e8003003200345808019004a1a3c2238037008600c437c404390c62174408921f2fc200943478145263216ec66b80d1195a08fc2578048806f00dc42e921f028a4c644c780d119ad00de0129397244a00da001c00300a9003657e86b12912338a001c0390096018426484c50d5a111c23c805919ae1b24021800301923d24052827500a60204839951b001a5ed40b990a880a70e6c0024043804a01f4021805300be362a02cc02515fa1a3c02c806280c3012c01c8055004a2bf4347806100c734ec671815d04e213445c74061888e009434786b100b248d466b92ef1142340c64a80431b36000c04440558e6e012e01c804b00aa0184031844700aa1b642be84c7016e228419494e719ad018e012806315da000c039930113363512039c003041e0092031c0250bf24c04564404380860092030c4c7088e016466b88a100bd010ea53804280bf00941248e131a05) (ReplayFast.packedGroup 4 0x60014173800d000e01340078011002e022c0008021006200240c4818d059e0c12003c007001a004c000974d08be003c0054013800a0004ba6800d002600640c4801480330004b4897b4802b0034002804d0002552c04580152f6a3d240e3828f2ba607d200ac18d0001004e00380012e9a552c026800d0026340400a8edf2f690056007801701160004166805b031a07d404d4007809a003400780130002001c04b816301f6005407088e301920e84a7e4007800a0b9c000800d001e004c0028017031248340648049000e059200ac00d001e24e4008c00d0026013400d95d7011d003e0c88000801b05dc00040078002005caa580a10609000600882eb000e3dc400882eb0002001c7924001802e000404680c90022000400b808b1cc200c4029827f00320b3400382eb059e575c02f809f00761ab413c955b0d9a00341d680792a6a007433e868901fa00d4186800f126202bc00a8f2c803b005c000808d0032575c0458e6100620224166800700220bacaad82a331b6009c01580b100ee04ac280819a80030004175801080030004009c16f03b90006008800700020842008c007026a00440c296bb004e005ca6c80492ab605f404582ef01420c6a006c013030a004c00680070e69)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35083 : (runProg 6 (evenMask 217) (s35083,get4 s35083 0) p35083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s35083 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R (R Z6991 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R Z4670 u127 127),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z2042,(R Z5303 u87 87),Z2042,Z2042⟩,⟨(R u53 Z2762 53),Z6006,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z3977 u78 78) u86 86),Z7191,(R u68 Z173 68)⟩,⟨(R Z1310 u30 30),(R Z4796 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2210 u47 47),(R Z5414 u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2940 121),Z6274,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4190 u87 87),Z7429,(R u65 Z424 65)⟩,⟨(R u1 Z1668 1),(R (R Z4900 u78 78) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5537 u93 93),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R Z6530 u64 64) u128 128),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R Z4373 u93 93),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u95 (R u79 Z739 79) 95)⟩,⟨(R u117 Z1900 117),(R Z5181 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2668,Z5741,Z2668,Z2668⟩,⟨Z3538,Z6773,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3795,(R (R Z7052 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1018,Z4704,Z1018,Z1018⟩,⟨Z2065,(R Z5324 u91 91),Z2065,Z2065⟩,⟨(R u53 Z2820 53),Z6054,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z228,(R Z4021 u78 78),(R (R Z7277 u64 64) u128 128),Z228⟩,⟨Z1337,(R (R Z4817 u78 78) u93 93),Z1337,Z1337⟩,⟨Z2235,(R Z5447 u91 91),Z2235,Z2235⟩,⟨(R u121 Z2976 121),Z6326,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4250 u87 87) u127 127),(R (R Z7467 u64 64) u128 128),(R Z515 u15 15)⟩,⟨Z1750,(R Z5076 u86 86),Z1750,Z1750⟩,⟨Z2498,(R Z5570 u93 93),Z2498,Z2498⟩,⟨Z3335,Z6634,Z3335,Z3335⟩⟩,⟨⟨Z773,(R Z4405 u93 93),Z7660,Z773⟩,⟨Z1961,(R Z5205 u87 87),Z1961,Z1961⟩,⟨Z2703,Z5807,Z2703,Z2703⟩,⟨Z3582,(R (R Z6817 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,(R (R Z7081 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1101 u30 30),(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5358,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2892,(R Z6130 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u79 Z309 79),(R (R Z4045 u78 78) u127 127),Z7321,(R u79 Z309 79)⟩,⟨(R Z1415 u32 32),(R Z4850 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2268 u42 42),(R Z5488 u91 91),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3014 57),Z6394,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4294,Z7490,(R u4 Z566 4)⟩,⟨Z1808,(R (R Z5100 u86 86) u91 91),Z1808,Z1808⟩,⟨Z2580,(R (R Z5586 u93 93) u127 127),Z2580,Z2580⟩,⟨Z3388,(R (R Z6686 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),Z4494,(R Z7715 u47 47),(R u65 Z843 65)⟩,⟨Z1990,(R (R Z5226 u87 87) u93 93),Z1990,Z1990⟩,⟨(R u53 Z2725 53),Z5850,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3641,(R Z6871 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R (R (R Z7136 u30 30) u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R Z1207 u32 32),(R (R Z4777 u78 78) u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2176 106),(R Z5389 u127 127),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2921 57),(R Z6194 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4146 u86 86),(R (R Z7391 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z4884 u78 78),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2293,(R Z5504 u91 91),Z2293,Z2293⟩,⟨Z3092,Z6466,Z3092,Z3092⟩⟩,⟨⟨(R Z620 u15 15),(R Z4344 u91 91),Z7540,(R Z620 u15 15)⟩,⟨(R u4 Z1838 4),(R Z5134 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,Z5695,Z2639,Z2639⟩,⟨Z3454,Z6732,Z3454,Z3454⟩⟩,⟨⟨Z917,(R Z4550 u127 127),(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),Z917⟩,⟨Z2021,(R Z5265 u87 87),Z2021,Z2021⟩,⟨(R u117 Z2745 117),(R Z5867 u127 127),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3691,Z6921,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R (R Z7015 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),Z4678,(R (R Z7848 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z2047,(R Z5307 u87 87),Z2047,Z2047⟩,⟨(R u117 Z2782 117),(R Z6020 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z3984 u78 78) u87 87),(R (R Z7214 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1316,(R (R Z4801 u78 78) u91 91),Z1316,Z1316⟩,⟨Z2216,(R (R Z5419 u91 91) u93 93),Z2216,Z2216⟩,⟨(R u121 Z2944 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4198 u87 87) u93 93),(R Z7441 u47 47),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R (R Z5057 u86 86) u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5541 u93 93) u127 127),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3206 u128 128),(R Z6548 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4378 u93 93),(R (R Z7626 u64 64) u128 128),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u117 Z1913 117),(R Z5185 u86 86),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2677,Z5748,Z2677,Z2677⟩,⟨Z3547,Z6781,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,Z7057,(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z4717 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2070,(R Z5329 u93 93),Z2070,Z2070⟩,⟨(R u117 Z2835 117),Z6078,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z250,(R Z4026 u78 78),(R (R (R Z7289 u46 46) u64 64) u128 128),Z250⟩,⟨Z1344,(R (R Z4822 u78 78) u93 93),Z1344,Z1344⟩,⟨Z2239,(R Z5455 u91 91),Z2239,Z2239⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6340 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4257 u93 93),Z7472,(R u79 Z532 79)⟩,⟨Z1765,(R Z5083 u86 86),Z1765,Z1765⟩,⟨(R Z2504 u128 128),(R Z5574 u93 93),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3352,(R (R Z6652 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z784 u32 32),(R Z4410 u93 93),Z7671,(R Z784 u32 32)⟩,⟨Z1965,(R (R Z5210 u87 87) u91 91),Z1965,Z1965⟩,⟨Z2707,(R Z5813 u127 127),Z2707,Z2707⟩,⟨Z3589,Z6831,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3840,(R Z7104 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1141,(R (R Z4759 u78 78) u86 86),Z1141,Z1141⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5364,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2904,Z6150,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4121 u86 86) u87 87),(R (R Z7342 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1431 96),(R Z4855 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2272 106),(R Z5492 u91 91),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3039 121),(R Z6410 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4303,Z7506,(R u68 Z581 68)⟩,⟨Z1816,(R (R Z5108 u86 86) u93 93),Z1816,Z1816⟩,⟨Z2598,(R Z5662 u127 127),Z2598,Z2598⟩,⟨Z3415,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z859,(R Z4509 u127 127),(R (R Z7726 u64 64) u128 128),Z859⟩,⟨(R Z2003 u47 47),(R (R Z5231 u87 87) u93 93),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2731 53),Z5855,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3647,(R (R Z6878 u46 46) u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R (R Z7157 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z4781 u78 78) u87 87),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u106 Z2180 106),Z5401,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2928 57),Z6214,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4166 u86 86),(R (R Z7397 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z4888 u78 78) u127 127),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z5508 u91 91) u127 127),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3099 u128 128),(R Z6484 u47 47),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z657,(R Z4350 u91 91),(R (R Z7556 u64 64) u128 128),Z657⟩,⟨(R u68 Z1854 68),(R Z5141 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,(R Z5701 u127 127),Z2648,Z2648⟩,⟨Z3470,Z6736,Z3470,Z3470⟩⟩,⟨⟨Z938,Z4600,(R (R Z7812 u46 46) u47 47),Z938⟩,⟨Z2026,(R Z5281 u87 87),Z2026,Z2026⟩,⟨(R u117 Z2750 117),(R Z5871 u127 127),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3722,Z6940,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R (R Z7030 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z4686,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z2055,(R (R Z5311 u87 87) u127 127),Z2055,Z2055⟩,⟨Z2806,(R (R Z6028 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3993 u78 78) u93 93),Z7225,(R u65 Z206 65)⟩,⟨Z1322,(R (R Z4807 u78 78) u91 91),Z1322,Z1322⟩,⟨Z2222,(R (R Z5425 u91 91) u93 93),Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z6300,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4220 u87 87),(R (R Z7449 u30 30) u46 46),(R Z462 u42 42)⟩,⟨Z1718,(R (R Z5064 u86 86) u87 87),Z1718,Z1718⟩,⟨Z2482,(R Z5555 u93 93),Z2482,Z2482⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6556 u30 30) u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R Z4388 u93 93),Z7637,(R u95 (R u79 Z747 79) 95)⟩,⟨Z1937,(R Z5190 u86 86),Z1937,Z1937⟩,⟨Z2690,(R Z5752 u127 127),Z2690,Z2690⟩,⟨Z3566,(R Z6790 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R (R Z7067 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1077,Z4722,Z1077,Z1077⟩,⟨Z2076,(R Z5335 u93 93),Z2076,Z2076⟩,⟨Z2866,Z6094,Z2866,Z2866⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4032 u78 78),Z7295,(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1367 u31 31),(R Z4838 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2247,(R (R Z5463 u91 91) u127 127),Z2247,Z2247⟩,⟨(R u57 Z3000 57),Z6350,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4268,(R Z7476 u47 47),(R u4 Z551 4)⟩,⟨Z1787,(R (R (R Z5088 u86 86) u91 91) u93 93),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5578 u93 93),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,Z6666,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z793 79),(R Z4415 u93 93),(R (R Z7681 u64 64) u128 128),(R u79 Z793 79)⟩,⟨Z1971,(R (R Z5216 u87 87) u91 91),Z1971,Z1971⟩,⟨Z2714,Z5838,Z2714,Z2714⟩,⟨Z3595,(R (R Z6845 u30 30) u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R Z7115 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R (R Z4764 u78 78) u86 86),Z1182,Z1182⟩,⟨(R u106 Z2163 106),Z5370,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2909 u128 128),Z6162,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4128 u86 86),(R Z7357 u30 30),(R u4 Z345 4)⟩,⟨Z1436,(R Z4869 u78 78),Z1436,Z1436⟩,⟨Z2278,(R Z5496 u91 91),Z2278,Z2278⟩,⟨Z3072,Z6426,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z589 68),(R Z4310 u127 127),(R (R Z7511 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u4 Z1825 4),(R (R Z5112 u86 86) u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,Z5678,Z2608,Z2608⟩,⟨Z3424,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z885,Z4528,(R (R (R Z7731 u47 47) u64 64) u128 128),Z885⟩,⟨Z2008,(R Z5247 u87 87),Z2008,Z2008⟩,⟨(R u117 Z2737 117),(R Z5859 u127 127),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3674,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R (R Z7167 u46 46) u47 47),(R u68 Z165 68)⟩,⟨(R u57 Z1248 57),(R (R Z4785 u78 78) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2185 106),Z5405,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2932 121),(R (R Z6230 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,(R Z4178 u86 86),Z7403,Z387⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z4892 u78 78),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u106 Z2386 106),(R Z5526 u93 93),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3103 u128 128),(R Z6494 u30 30),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4358 u91 91),(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R Z678 u30 30) u46 46)⟩,⟨(R u68 Z1862 68),(R Z5162 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2659,(R Z5706 u127 127),Z2659,Z2659⟩,⟨Z3501,Z6742,Z3501,Z3501⟩⟩,⟨⟨(R Z967 u91 91),Z4612,(R (R Z7822 u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z2030,(R Z5292 u87 87),Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z5962,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3729,(R (R Z6958 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R (R Z7036 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z4697,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2060,(R Z5318 u91 91),Z2060,Z2060⟩,⟨(R u53 Z2810 53),Z6042,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4003 u78 78),(R (R Z7247 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1329,(R (R Z4811 u78 78) u91 91),Z1329,Z1329⟩,⟨Z2226,(R (R Z5429 u91 91) u93 93),Z2226,Z2226⟩,⟨(R u57 Z2955 57),Z6308,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4240 u87 87),Z7462,(R u106 Z482 106)⟩,⟨(R Z1736 u42 42),(R (R Z5071 u86 86) u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2489,(R Z5566 u93 93),Z2489,Z2489⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z6602,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z4401 u93 93),(R (R Z7642 u64 64) u128 128),(R u95 (R u79 Z751 79) 95)⟩,⟨Z1952,(R (R Z5194 u87 87) u93 93),Z1952,Z1952⟩,⟨Z2697,(R Z5801 u127 127),Z2697,Z2697⟩,⟨Z3575,(R Z6803 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R Z7072 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1097 u30 30),(R Z4730 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2080,(R (R Z5339 u93 93) u127 127),Z2080,Z2080⟩,⟨(R Z2880 u64 64),Z6106,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z281,(R Z4040 u78 78),(R (R Z7306 u64 64) u128 128),Z281⟩,⟨Z1398,(R Z4845 u78 78),Z1398,Z1398⟩,⟨Z2261,(R Z5477 u91 91),Z2261,Z2261⟩,⟨(R u57 Z3010 57),(R Z6364 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4280,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1796,(R (R Z5095 u86 86) u91 91),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5582 u93 93),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R Z6674 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z811,Z4472,(R (R Z7687 u64 64) u128 128),Z811⟩,⟨Z1975,(R (R Z5220 u87 87) u91 91),Z1975,Z1975⟩,⟨Z2718,(R Z5846 u127 127),Z2718,Z2718⟩,⟨Z3632,(R Z6860 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3866,(R (R Z7127 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1189,(R (R Z4768 u78 78) u87 87),Z1189,Z1189⟩,⟨(R u106 Z2169 106),Z5385,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2916 57),Z6176,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4134 u86 86) u93 93),(R Z7373 u46 46),(R u4 Z352 4)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z4873 u78 78),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u106 Z2282 106),(R Z5500 u91 91),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3077 u64 64),(R (R Z6446 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z599,(R Z4324 u91 91),Z7520,Z599⟩,⟨(R u4 Z1833 4),(R Z5129 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z5690,Z2613,Z2613⟩,⟨Z3430,Z6720,Z3430,Z3430⟩⟩,⟨⟨(R Z913 u86 86),Z4538,(R (R (R Z7758 u30 30) u64 64) u128 128),(R Z913 u86 86)⟩,⟨Z2012,(R Z5255 u87 87),Z2012,Z2012⟩,⟨(R u117 Z2741 117),Z5863,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3682,Z6902,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3894 u78 78),(R (R Z7172 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1288,(R Z4792 u78 78),Z1288,Z1288⟩,⟨Z2189,Z5410,Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R Z6254 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4185 u86 86) u127 127),Z7418,(R u65 Z415 65)⟩,⟨(R u96 Z1649 96),(R Z4896 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2432,(R Z5530 u93 93),Z2432,Z2432⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6510,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4365 u91 91) u127 127),(R Z7578 u30 30),(R u79 Z735 79)⟩,⟨(R u53 Z1874 53),(R Z5175 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2663,Z5723,Z2663,Z2663⟩,⟨Z3530,Z6766,Z3530,Z3530⟩⟩,⟨⟨(R u4 Z973 4),Z4649,(R (R Z7832 u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z2036,(R (R Z5297 u87 87) u127 127),Z2036,Z2036⟩,⟨(R u53 Z2758 53),Z5978,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3737,Z6976,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R (R (R Z7000 u30 30) u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R Z4672 u127 127),(R (R Z7842 u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z2044,(R Z5304 u87 87),Z2044,Z2044⟩,⟨(R u53 Z2763 53),Z6010,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3979 u78 78) u86 86),Z7197,(R u68 Z174 68)⟩,⟨(R Z1311 u30 30),(R Z4797 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2212 u47 47),Z5415,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2941 121),(R Z6278 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4194 u87 87) u91 91),(R Z7431 u47 47),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),(R Z4901 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z5538 u93 93),Z2454,Z2454⟩,⟨Z3203,(R (R Z6532 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z740 79),(R Z4374 u93 93),(R Z7615 u47 47),(R u79 Z740 79)⟩,⟨(R u117 Z1903 117),(R (R Z5182 u86 86) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2671,(R Z5742 u127 127),Z2671,Z2671⟩,⟨Z3539,(R Z6775 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3797,Z7053,(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R Z4706 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2066,(R Z5325 u91 91),Z2066,Z2066⟩,⟨(R u53 Z2821 53),Z6058,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z243,(R Z4023 u78 78),(R (R Z7282 u64 64) u128 128),Z243⟩,⟨Z1338,(R (R Z4819 u78 78) u93 93),Z1338,Z1338⟩,⟨Z2236,(R Z5450 u91 91),Z2236,Z2236⟩,⟨(R u121 Z2977 121),Z6330,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z517,(R (R Z4252 u87 87) u127 127),Z7468,Z517⟩,⟨(R u106 Z1752 106),(R Z5077 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2501 u128 128),(R (R Z5571 u93 93) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3337,(R Z6642 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4406 u93 93),Z7662,(R (R Z779 u15 15) u32 32)⟩,⟨Z1962,(R Z5206 u87 87),Z1962,Z1962⟩,⟨Z2704,Z5809,Z2704,Z2704⟩,⟨Z3583,Z6823,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z88,Z3835,(R Z7085 u30 30),Z88⟩,⟨(R Z1102 u30 30),(R (R (R Z4754 u78 78) u86 86) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5359,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z2895,Z6140,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4046 u78 78) u127 127),(R (R Z7331 u64 64) u128 128),(R u79 Z316 79)⟩,⟨Z1418,(R Z4852 u78 78),Z1418,Z1418⟩,⟨(R u106 Z2269 106),(R Z5489 u91 91),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3015 57),(R (R Z6398 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4297,(R Z7498 u47 47),(R u68 Z574 68)⟩,⟨Z1813,(R (R (R Z5101 u86 86) u91 91) u127 127),Z1813,Z1813⟩,⟨Z2581,Z5654,Z2581,Z2581⟩,⟨Z3390,(R (R Z6688 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),Z4498,(R (R Z7717 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R Z1998 u47 47),(R (R Z5228 u87 87) u93 93),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2726 53),(R Z5851 u127 127),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3642,(R (R Z6873 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R Z7148 u46 46),(R u4 Z158 4)⟩,⟨(R Z1208 u32 32),(R (R Z4778 u78 78) u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2177 106),Z5397,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2922 57),(R Z6196 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4154 u86 86),(R (R Z7392 u46 46) u47 47),(R u68 Z371 68)⟩,⟨(R u96 Z1539 96),(R Z4885 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u45 Z2313 45),(R (R Z5505 u91 91) u127 127),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3093,Z6470,Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4345 u91 91),Z7541,(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u68 Z1848 68),(R Z5135 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2644,(R Z5697 u127 127),Z2644,Z2644⟩,⟨Z3455,Z6733,Z3455,Z3455⟩⟩,⟨⟨Z922,(R Z4551 u127 127),(R (R (R Z7768 u30 30) u64 64) u128 128),Z922⟩,⟨Z2022,(R Z5266 u87 87),Z2022,Z2022⟩,⟨(R u117 Z2747 117),(R Z5868 u127 127),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3696,(R (R Z6931 u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7020,(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z4681,(R (R Z7849 u46 46) u47 47),(R u4 Z990 4)⟩,⟨Z2050,(R Z5308 u87 87),Z2050,Z2050⟩,⟨(R u117 Z2784 117),Z6022,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3986 u78 78),Z7216,(R u1 Z186 1)⟩,⟨Z1317,(R (R Z4802 u78 78) u91 91),Z1317,Z1317⟩,⟨Z2219,(R (R Z5420 u91 91) u93 93),Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z436,(R (R Z4200 u87 87) u93 93),(R (R Z7443 u64 64) u128 128),Z436⟩,⟨(R u65 Z1700 65),(R (R (R Z5058 u86 86) u87 87) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5552 u93 93),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3207 u128 128),(R Z6552 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4379 u93 93),(R (R Z7627 u46 46) u47 47),(R u79 Z744 79)⟩,⟨(R Z1919 u109 109),(R (R Z5186 u86 86) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2681,(R Z5749 u127 127),Z2681,Z2681⟩,⟨Z3548,Z6782,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R Z7058 u30 30),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),(R Z4718 u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2071,(R Z5331 u93 93),Z2071,Z2071⟩,⟨(R u117 Z2844 117),Z6082,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z251,(R Z4027 u78 78),(R (R (R Z7291 u47 47) u64 64) u128 128),Z251⟩,⟨Z1349,(R (R Z4823 u78 78) u93 93),Z1349,Z1349⟩,⟨Z2240,(R Z5457 u91 91),Z2240,Z2240⟩,⟨(R u121 Z2981 121),Z6342,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4258 u93 93),(R (R Z7473 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1770,(R Z5084 u86 86),Z1770,Z1770⟩,⟨(R Z2505 u128 128),(R Z5575 u93 93),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3353,Z6654,Z3353,Z3353⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4412 u93 93),(R (R Z7672 u64 64) u128 128),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1966,(R (R Z5211 u87 87) u91 91),Z1966,Z1966⟩,⟨Z2709,Z5814,Z2709,Z2709⟩,⟨Z3591,(R Z6836 u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,(R (R Z7106 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1151 u31 31),(R (R Z4761 u78 78) u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5366,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2906 u128 128),(R Z6154 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4122 u86 86) u87 87),(R Z7350 u47 47),(R u4 Z339 4)⟩,⟨(R u96 Z1432 96),(R Z4856 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2273,(R (R Z5493 u91 91) u127 127),Z2273,Z2273⟩,⟨(R (R Z3050 u91 91) u127 127),(R Z6412 u30 30),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u68 Z583 68),Z4306,(R Z7508 u46 46),(R u68 Z583 68)⟩,⟨Z1817,(R (R Z5109 u86 86) u93 93),Z1817,Z1817⟩,⟨Z2601,Z5674,Z2601,Z2601⟩,⟨Z3417,(R Z6702 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z864,(R Z4510 u127 127),(R (R Z7727 u46 46) u47 47),Z864⟩,⟨Z2004,(R (R Z5232 u87 87) u93 93),Z2004,Z2004⟩,⟨(R u53 Z2732 53),(R Z5856 u127 127),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3651,(R Z6879 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R Z7160 u47 47),(R u68 Z162 68)⟩,⟨Z1235,(R (R Z4782 u78 78) u87 87),Z1235,Z1235⟩,⟨(R u106 Z2182 106),(R Z5402 u127 127),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6218 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4169 u86 86),Z7399,(R u68 Z378 68)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z4889 u78 78),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z5521 u93 93),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R Z3100 u128 128),(R (R Z6489 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z663,(R Z4352 u91 91),(R (R Z7560 u64 64) u128 128),Z663⟩,⟨(R u68 Z1857 68),(R Z5144 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,Z5702,Z2649,Z2649⟩,⟨Z3471,Z6737,Z3471,Z3471⟩⟩,⟨⟨Z940,Z4604,(R (R (R Z7814 u46 46) u64 64) u128 128),Z940⟩,⟨Z2027,(R Z5282 u87 87),Z2027,Z2027⟩,⟨(R u117 Z2751 117),(R Z5872 u127 127),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3725,Z6941,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R (R Z7031 u46 46) u47 47),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R Z4690 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2056,(R (R Z5312 u87 87) u127 127),Z2056,Z2056⟩,⟨(R u53 Z2807 53),Z6030,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3994 u78 78) u93 93),(R (R Z7226 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1325,(R (R Z4808 u78 78) u91 91),Z1325,Z1325⟩,⟨Z2223,(R (R Z5426 u91 91) u93 93),Z2223,Z2223⟩,⟨(R u57 Z2950 57),Z6302,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4228 u87 87),(R (R Z7450 u30 30) u47 47),(R Z464 u42 42)⟩,⟨Z1724,(R (R Z5066 u86 86) u87 87),Z1724,Z1724⟩,⟨Z2484,(R Z5556 u93 93),Z2484,Z2484⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6562 u30 30),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R Z4396 u93 93),(R Z7639 u46 46),(R u95 (R u79 Z748 79) 95)⟩,⟨(R Z1945 u46 46),(R (R Z5191 u86 86) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2692,Z5797,Z2692,Z2692⟩,⟨Z3568,(R (R Z6792 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,Z7069,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1079,Z4724,Z1079,Z1079⟩,⟨Z2077,(R Z5336 u93 93),Z2077,Z2077⟩,⟨Z2871,(R (R Z6098 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R Z277 u86 86),(R Z4036 u78 78),Z7296,(R Z277 u86 86)⟩,⟨Z1394,(R Z4840 u78 78),Z1394,Z1394⟩,⟨Z2248,(R Z5474 u91 91),Z2248,Z2248⟩,⟨(R u57 Z3001 57),Z6354,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4269,(R (R Z7478 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1788,(R (R Z5090 u86 86) u91 91),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5579 u93 93),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R (R Z6669 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4416 u93 93),(R (R Z7682 u46 46) u47 47),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1972,(R (R Z5217 u87 87) u91 91),Z1972,Z1972⟩,⟨Z2715,Z5839,Z2715,Z2715⟩,⟨Z3596,(R (R (R Z6847 u30 30) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R (R Z7117 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1183,(R (R Z4765 u78 78) u86 86),Z1183,Z1183⟩,⟨(R u106 Z2164 106),Z5371,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2910 u128 128),(R (R Z6166 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4129 u86 86) u91 91),(R (R Z7358 u30 30) u46 46),(R u4 Z346 4)⟩,⟨(R u96 Z1438 96),(R Z4870 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2279 106),(R Z5497 u91 91),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3073 u64 64),(R Z6434 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4311 u127 127),(R Z7512 u30 30),(R u68 Z590 68)⟩,⟨(R u4 Z1827 4),(R (R Z5113 u86 86) u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,(R Z5679 u127 127),Z2609,Z2609⟩,⟨Z3425,(R (R Z6710 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z888,Z4529,(R (R (R Z7747 u30 30) u64 64) u128 128),Z888⟩,⟨Z2009,(R Z5249 u87 87),Z2009,Z2009⟩,⟨(R u117 Z2738 117),Z5860,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3675,(R (R Z6883 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u121 Z1270 121),(R Z4787 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2186 106),(R Z5407 u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2933 121),(R (R Z6232 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4181 u86 86),(R Z7408 u47 47),(R u1 Z389 1)⟩,⟨(R u96 Z1643 96),(R (R Z4893 u78 78) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2388,(R Z5527 u93 93),Z2388,Z2388⟩,⟨(R Z3104 u128 128),(R Z6496 u30 30),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4361 u91 91),Z7567,(R u79 Z732 79)⟩,⟨(R u68 Z1863 68),(R Z5163 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2660,(R Z5707 u127 127),Z2660,Z2660⟩,⟨Z3503,(R Z6744 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z4614,(R (R Z7827 u46 46) u47 47),(R (R Z968 u87 87) u91 91)⟩,⟨Z2032,(R Z5293 u87 87),Z2032,Z2032⟩,⟨(R u53 Z2755 53),Z5966,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3732,(R Z6961 u30 30),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z7038,(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z4699,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2061,(R Z5320 u91 91),Z2061,Z2061⟩,⟨(R u53 Z2817 53),Z6044,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4004 u78 78),(R (R Z7253 u30 30) u46 46),(R u65 Z218 65)⟩,⟨Z1331,(R (R (R Z4812 u78 78) u91 91) u127 127),Z1331,Z1331⟩,⟨Z2230,(R (R (R Z5430 u91 91) u93 93) u127 127),Z2230,Z2230⟩,⟨(R u121 Z2973 121),(R Z6310 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4242 u87 87),Z7463,(R Z487 u78 78)⟩,⟨(R Z1738 u42 42),(R (R (R Z5072 u86 86) u87 87) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2491,(R Z5567 u93 93),Z2491,Z2491⟩,⟨Z3317,(R (R Z6626 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),(R Z4402 u93 93),(R (R Z7648 u30 30) u46 46),(R u79 Z753 79)⟩,⟨Z1954,(R Z5201 u87 87),Z1954,Z1954⟩,⟨Z2698,Z5802,Z2698,Z2698⟩,⟨Z3577,(R (R Z6805 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,Z7076,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4732 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2081,Z5352,Z2081,Z2081⟩,⟨(R Z2881 u64 64),Z6110,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4041 u78 78),(R Z7310 u30 30),(R Z302 u15 15)⟩,⟨Z1403,(R Z4846 u78 78),Z1403,Z1403⟩,⟨(R Z2264 u42 42),(R Z5478 u91 91),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3011 57),Z6374,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4290,(R Z7486 u47 47),(R u4 Z561 4)⟩,⟨Z1799,(R (R Z5097 u86 86) u91 91),Z1799,Z1799⟩,⟨Z2560,(R (R Z5583 u93 93) u127 127),Z2560,Z2560⟩,⟨Z3384,(R Z6678 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),Z4489,(R (R Z7693 u30 30) u46 46),(R u1 Z814 1)⟩,⟨Z1976,(R (R (R Z5221 u87 87) u91 91) u127 127),Z1976,Z1976⟩,⟨(R u53 Z2721 53),Z5847,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3633,Z6861,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R Z7131 u30 30),(R u4 Z152 4)⟩,⟨Z1192,(R (R (R Z4769 u78 78) u87 87) u91 91),Z1192,Z1192⟩,⟨(R u106 Z2173 106),Z5386,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2917 57),Z6178,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4136 u86 86) u93 93),(R (R Z7382 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z4874 u78 78),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u106 Z2284 106),(R Z5501 u91 91),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3086,(R (R Z6448 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u45 Z606 45),(R Z4327 u91 91),(R (R Z7527 u30 30) u46 46),(R u45 Z606 45)⟩,⟨(R u4 Z1834 4),(R Z5131 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z5691,Z2623,Z2623⟩,⟨Z3443,Z6725,Z3443,Z3443⟩⟩,⟨⟨Z914,Z4540,(R (R Z7759 u30 30) u46 46),Z914⟩,⟨Z2013,(R (R Z5257 u87 87) u127 127),Z2013,Z2013⟩,⟨(R u117 Z2742 117),Z5864,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3683,Z6904,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3914 u91 91),(R (R Z7187 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1296,(R Z4793 u78 78),Z1296,Z1296⟩,⟨Z2197,(R Z5411 u127 127),Z2197,Z2197⟩,⟨(R u121 Z2937 121),(R Z6256 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4186 u86 86) u127 127),(R (R Z7422 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4897 u78 78) u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u79 Z2434 79),(R (R Z5531 u93 93) u127 127),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),Z6514,(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4366 u91 91) u127 127),(R Z7585 u47 47),(R u79 Z736 79)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5176 u86 86),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2665,(R Z5724 u127 127),Z2665,Z2665⟩,⟨Z3531,Z6767,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z976 4),Z4652,(R (R Z7836 u64 64) u128 128),(R u4 Z976 4)⟩,⟨Z2038,(R Z5299 u87 87),Z2038,Z2038⟩,⟨(R u53 Z2759 53),Z5986,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3738,Z6977,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,Z7009,(R u1 Z8 1)⟩,⟨(R u4 Z986 4),Z4673,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z2045,(R Z5305 u87 87),Z2045,Z2045⟩,⟨(R u117 Z2780 117),(R Z6014 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z175,(R (R Z3980 u78 78) u86 86),(R Z7199 u47 47),Z175⟩,⟨(R Z1313 u30 30),(R (R Z4798 u78 78) u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2213,(R Z5416 u127 127),Z2213,Z2213⟩,⟨(R u121 Z2942 121),(R Z6284 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4196 u87 87) u91 91),(R (R Z7433 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),(R (R Z4902 u78 78) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z5539 u93 93),Z2472,Z2472⟩,⟨Z3204,(R Z6540 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R Z4376 u93 93),(R (R Z7617 u64 64) u128 128),(R u95 (R u79 Z741 79) 95)⟩,⟨(R u117 Z1907 117),(R Z5183 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2673,(R Z5746 u127 127),Z2673,Z2673⟩,⟨Z3540,(R (R Z6778 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,Z7055,(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R Z4708 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2067,(R (R Z5326 u91 91) u127 127),Z2067,Z2067⟩,⟨(R u53 Z2822 53),(R Z6062 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z248,(R Z4024 u78 78),(R (R Z7286 u64 64) u128 128),Z248⟩,⟨Z1339,(R (R Z4820 u78 78) u93 93),Z1339,Z1339⟩,⟨Z2237,(R Z5452 u91 91),Z2237,Z2237⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6334 u46 46),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4254 u91 91),Z7469,(R Z518 u15 15)⟩,⟨(R u106 Z1755 106),(R Z5079 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2502,(R Z5572 u93 93),Z2502,Z2502⟩,⟨Z3341,Z6646,Z3341,Z3341⟩⟩,⟨⟨(R Z780 u15 15),(R Z4407 u93 93),Z7665,(R Z780 u15 15)⟩,⟨Z1963,(R (R Z5207 u87 87) u127 127),Z1963,Z1963⟩,⟨Z2705,(R Z5810 u127 127),Z2705,Z2705⟩,⟨Z3585,(R Z6826 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1132,(R (R Z4756 u78 78) u86 86),Z1132,Z1132⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5360,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨Z2897,Z6142,Z2897,Z2897⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4047 u78 78) u127 127),Z7337,(R Z330 u87 87)⟩,⟨(R Z1419 u32 32),(R Z4853 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2270 106),(R Z5490 u91 91),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3027 121),(R (R Z6400 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4298,(R (R Z7500 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1814,(R (R Z5103 u86 86) u93 93),Z1814,Z1814⟩,⟨Z2582,Z5659,Z2582,Z2582⟩,⟨Z3412,(R Z6694 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),Z4502,(R Z7720 u47 47),(R u65 Z849 65)⟩,⟨Z2000,(R (R Z5229 u87 87) u93 93),Z2000,Z2000⟩,⟨(R u53 Z2728 53),(R Z5852 u127 127),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3644,(R Z6875 u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3877,(R Z7149 u47 47),(R u68 Z159 68)⟩,⟨(R u96 Z1226 96),(R (R Z4779 u78 78) u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2178 106),Z5398,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2926 57),Z6206,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4156 u86 86),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u93 93),(R Z4886 u78 78),(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R (R Z1551 u78 78) u86 86) u93 93)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z5506 u91 91),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3094,(R Z6478 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z653,(R Z4346 u91 91),(R (R Z7545 u64 64) u128 128),Z653⟩,⟨(R u68 Z1851 68),(R (R Z5137 u86 86) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2645,Z5698,Z2645,Z2645⟩,⟨Z3456,Z6734,Z3456,Z3456⟩⟩,⟨⟨Z928,(R Z4552 u127 127),(R (R Z7802 u64 64) u128 128),Z928⟩,⟨Z2024,(R (R Z5267 u87 87) u127 127),Z2024,Z2024⟩,⟨(R u117 Z2748 117),Z5869,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3719,Z6934,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R (R Z7021 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z4682,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z2052,(R (R Z5309 u87 87) u127 127),Z2052,Z2052⟩,⟨(R u117 Z2785 117),(R (R Z6025 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z3988 u78 78),Z7220,(R u1 Z192 1)⟩,⟨Z1319,(R (R Z4804 u78 78) u91 91),Z1319,Z1319⟩,⟨Z2220,(R (R Z5422 u91 91) u93 93),Z2220,Z2220⟩,⟨Z2946,Z6294,Z2946,Z2946⟩⟩,⟨⟨Z440,(R Z4206 u87 87),(R Z7447 u30 30),Z440⟩,⟨Z1706,(R (R (R Z5059 u86 86) u87 87) u93 93),Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5553 u93 93),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z6553 u30 30) u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z4380 u93 93),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u95 (R u79 Z745 79) 95)⟩,⟨Z1924,(R Z5187 u86 86),Z1924,Z1924⟩,⟨Z2683,Z5750,Z2683,Z2683⟩,⟨Z3550,(R Z6783 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z7062,(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),(R Z4719 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2072,(R Z5333 u93 93),Z2072,Z2072⟩,⟨(R (R Z2857 u87 87) u127 127),(R Z6086 u46 46),(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩⟩,⟨⟨Z254,(R Z4028 u78 78),(R (R Z7292 u64 64) u128 128),Z254⟩,⟨(R Z1363 u31 31),(R (R Z4824 u78 78) u93 93),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2241,(R Z5460 u91 91),Z2241,Z2241⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z546,Z4265,Z7474,Z546⟩,⟨Z1771,(R Z5085 u86 86),Z1771,Z1771⟩,⟨(R Z2506 u128 128),(R (R Z5576 u93 93) u127 127),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3355,(R Z6658 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z791 79),(R Z4413 u93 93),(R Z7674 u46 46),(R u79 Z791 79)⟩,⟨Z1968,(R (R Z5213 u87 87) u91 91),Z1968,Z1968⟩,⟨Z2710,(R Z5815 u127 127),Z2710,Z2710⟩,⟨Z3593,(R (R Z6838 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,Z7107,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1153 u31 31),(R (R Z4762 u78 78) u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 Z2123 121),Z5368,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),(R Z6158 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4125 u86 86),(R (R Z7352 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u96 Z1433 96),(R Z4857 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2274,(R Z5494 u91 91),Z2274,Z2274⟩,⟨Z3052,Z6418,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z586 68),Z4308,(R Z7509 u47 47),(R u68 Z586 68)⟩,⟨Z1818,(R (R Z5110 u86 86) u93 93),Z1818,Z1818⟩,⟨Z2602,Z5676,Z2602,Z2602⟩,⟨Z3420,(R (R (R Z6705 u47 47) u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨Z877,(R Z4511 u127 127),(R (R (R Z7729 u46 46) u64 64) u128 128),Z877⟩,⟨Z2005,(R (R Z5233 u87 87) u93 93),Z2005,Z2005⟩,⟨(R u53 Z2735 53),Z5857,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3671,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R (R Z7162 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2183 106),Z5403,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2930 121),(R Z6222 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4170 u86 86),Z7400,(R u68 Z379 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z4890 u78 78),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z5523 u93 93),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨(R Z3101 u128 128),(R (R Z6490 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4354 u91 91),(R (R Z7561 u46 46) u47 47),(R (R Z675 u30 30) u46 46)⟩,⟨(R u68 Z1859 68),(R (R Z5147 u86 86) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2656,(R Z5704 u127 127),Z2656,Z2656⟩,⟨Z3472,(R Z6738 u30 30),Z3472,Z3472⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4606,(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R Z964 u87 87) u91 91)⟩,⟨Z2028,(R Z5283 u87 87),Z2028,Z2028⟩,⟨(R u117 Z2752 117),Z5954,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3726,(R (R Z6945 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z4692 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2058,(R (R Z5313 u91 91) u93 93),Z2058,Z2058⟩,⟨(R u53 Z2808 53),Z6034,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3996 u78 78) u93 93),(R (R Z7237 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1326,(R (R Z4809 u78 78) u91 91),Z1326,Z1326⟩,⟨Z2224,(R (R Z5427 u91 91) u93 93),Z2224,Z2224⟩,⟨(R u57 Z2951 57),Z6304,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4230 u87 87),(R (R (R Z7452 u30 30) u64 64) u128 128),(R Z466 u42 42)⟩,⟨(R Z1734 u42 42),(R (R Z5068 u86 86) u87 87),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2485,(R Z5557 u93 93),Z2485,Z2485⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R Z6566 u30 30) u64 64) u128 128),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4398 u93 93),(R Z7640 u47 47),(R u79 Z749 79)⟩,⟨(R Z1948 u46 46),(R (R Z5192 u86 86) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2693,Z5798,Z2693,Z2693⟩,⟨Z3569,(R Z6796 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,Z7070,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R Z4726 u127 127),Z1088,Z1088⟩,⟨Z2078,(R Z5337 u93 93),Z2078,Z2078⟩,⟨Z2875,(R (R Z6100 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4038 u78 78),(R Z7297 u30 30),(R (R Z279 u78 78) u86 86)⟩,⟨Z1396,(R Z4842 u78 78),Z1396,Z1396⟩,⟨Z2249,(R Z5475 u91 91),Z2249,Z2249⟩,⟨(R u57 Z3002 57),Z6358,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4270,(R (R Z7482 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1789,(R (R Z5091 u86 86) u91 91),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5580 u93 93) u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R (R Z6670 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4418 u93 93) u127 127),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u96 Z803 96)⟩,⟨Z1973,(R (R Z5218 u87 87) u91 91),Z1973,Z1973⟩,⟨Z2716,(R Z5842 u127 127),Z2716,Z2716⟩,⟨Z3613,Z6858,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,Z7123,(R u4 Z145 4)⟩,⟨Z1185,(R (R Z4766 u78 78) u86 86),Z1185,Z1185⟩,⟨(R u106 Z2166 106),(R Z5372 u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2911 u128 128),(R (R Z6168 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4130 u86 86) u91 91),(R (R Z7359 u30 30) u47 47),(R u4 Z347 4)⟩,⟨(R u96 Z1439 96),(R Z4871 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2280 106),(R (R Z5498 u91 91) u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3074 u64 64),(R Z6438 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4314 u91 91) u93 93),(R Z7518 u46 46),(R u68 Z592 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z5114 u86 86) u93 93) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,Z5687,Z2610,Z2610⟩,⟨Z3427,Z6716,Z3427,Z3427⟩⟩,⟨⟨Z899,Z4530,(R (R (R Z7753 u30 30) u64 64) u128 128),Z899⟩,⟨Z2010,(R Z5251 u87 87),Z2010,Z2010⟩,⟨(R u117 Z2739 117),(R Z5861 u127 127),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3677,(R Z6898 u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3885,(R Z7170 u47 47),(R u68 Z167 68)⟩,⟨(R u121 Z1271 121),(R Z4788 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2187 106),Z5408,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2934 121),Z6234,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4182 u86 86),(R (R Z7410 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u96 Z1644 96),(R Z4894 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u106 Z2391 106),(R Z5528 u93 93),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6502,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4362 u91 91),Z7576,(R u79 Z733 79)⟩,⟨(R u68 Z1864 68),(R (R Z5164 u86 86) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2661,Z5721,Z2661,Z2661⟩,⟨Z3505,(R (R Z6747 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z4616,(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R Z969 u87 87) u91 91)⟩,⟨Z2033,(R Z5294 u87 87),Z2033,Z2033⟩,⟨(R u53 Z2756 53),Z5970,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3733,Z6964,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,Z7042,(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z4701,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2062,(R Z5322 u91 91),Z2062,Z2062⟩,⟨(R u53 Z2818 53),Z6046,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4008 u78 78),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1335,(R (R Z4814 u78 78) u93 93),Z1335,Z1335⟩,⟨Z2232,(R Z5443 u91 91),Z2232,Z2232⟩,⟨(R u121 Z2974 121),Z6318,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z493,(R Z4246 u87 87),(R Z7465 u47 47),Z493⟩,⟨(R u106 Z1743 106),(R (R Z5073 u86 86) u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2493,(R Z5568 u93 93),Z2493,Z2493⟩,⟨Z3323,(R (R Z6628 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z4403 u93 93),(R (R Z7649 u30 30) u47 47),Z758⟩,⟨Z1955,(R Z5202 u87 87),Z1955,Z1955⟩,⟨Z2699,Z5805,Z2699,Z2699⟩,⟨Z3578,Z6806,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,Z7077,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1099,(R (R (R Z4751 u78 78) u86 86) u87 87),Z1099,Z1099⟩,⟨Z2082,Z5354,Z2082,Z2082⟩,⟨(R Z2883 u64 64),Z6114,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4043 u78 78),(R Z7317 u47 47),(R Z303 u15 15)⟩,⟨Z1404,(R Z4847 u78 78),Z1404,Z1404⟩,⟨(R Z2266 u42 42),(R Z5479 u91 91),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3012 57),Z6382,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4291,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1802,(R (R Z5098 u86 86) u91 91),Z1802,Z1802⟩,⟨Z2575,(R Z5584 u93 93),Z2575,Z2575⟩,⟨Z3385,Z6682,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),Z4490,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u1 Z817 1)⟩,⟨Z1977,(R (R Z5223 u87 87) u93 93),Z1977,Z1977⟩,⟨(R u53 Z2722 53),Z5848,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3635,(R (R Z6862 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R Z7132 u30 30),(R u4 Z154 4)⟩,⟨Z1195,(R (R (R Z4770 u78 78) u87 87) u93 93),Z1195,Z1195⟩,⟨(R u106 Z2174 106),Z5387,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2918 57),Z6182,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4142 u86 86),(R (R Z7387 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z4875 u78 78) u127 127),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2285,(R (R Z5502 u91 91) u127 127),Z2285,Z2285⟩,⟨Z3087,Z6450,Z3087,Z3087⟩⟩,⟨⟨(R u45 Z609 45),(R Z4328 u91 91),(R (R Z7528 u30 30) u47 47),(R u45 Z609 45)⟩,⟨(R u4 Z1836 4),(R Z5132 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,(R Z5692 u127 127),Z2634,Z2634⟩,⟨Z3446,(R Z6727 u46 46),Z3446,Z3446⟩⟩,⟨⟨(R Z915 u86 86),Z4546,(R (R (R Z7762 u30 30) u64 64) u128 128),(R Z915 u86 86)⟩,⟨Z2014,(R Z5259 u87 87),Z2014,Z2014⟩,⟨(R u117 Z2743 117),(R Z5865 u127 127),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3684,Z6910,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3963,Z7189,(R u68 Z171 68)⟩,⟨Z1302,(R Z4794 u78 78),Z1302,Z1302⟩,⟨Z2198,Z5412,Z2198,Z2198⟩,⟨(R u121 Z2938 121),Z6266,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4187 u86 86) u127 127),Z7423,(R u65 Z421 65)⟩,⟨Z1659,(R Z4898 u78 78),Z1659,Z1659⟩,⟨(R u79 Z2436 79),(R Z5533 u93 93),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R Z6522 u47 47),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R (R Z4367 u91 91) u127 127),Z7586,(R u95 (R u79 Z737 79) 95)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z5177 u86 86) u127 127),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2666,(R Z5737 u127 127),Z2666,Z2666⟩,⟨Z3533,Z6768,Z3533,Z3533⟩⟩,⟨⟨(R u4 Z978 4),Z4656,(R (R Z7837 u46 46) u47 47),(R u4 Z978 4)⟩,⟨Z2039,(R Z5300 u87 87),Z2039,Z2039⟩,⟨(R u53 Z2760 53),(R Z5990 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3739,(R (R Z6981 u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3761,Z7014,(R u1 Z9 1)⟩,⟨(R u4 Z987 4),Z4674,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z2046,(R (R Z5306 u87 87) u127 127),Z2046,Z2046⟩,⟨(R u117 Z2781 117),(R Z6018 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3982 u78 78) u87 87),(R (R Z7201 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1315,(R (R (R Z4799 u78 78) u91 91) u93 93),Z1315,Z1315⟩,⟨(R Z2215 u47 47),(R Z5417 u127 127),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2943 121),Z6286,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4197 u87 87) u93 93),Z7439,(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),(R (R Z4903 u78 78) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5540 u93 93),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3205 u128 128),(R Z6542 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4377 u93 93),(R (R Z7622 u64 64) u128 128),(R u79 Z742 79)⟩,⟨(R u117 Z1909 117),(R Z5184 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2675,Z5747,Z2675,Z2675⟩,⟨Z3545,Z6780,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,Z7056,(R u65 Z29 65)⟩,⟨(R u53 Z1036 53),Z4714,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2068,(R Z5328 u93 93),Z2068,Z2068⟩,⟨(R u117 Z2833 117),Z6074,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z249,(R Z4025 u78 78),(R (R Z7287 u46 46) u47 47),Z249⟩,⟨Z1340,(R (R Z4821 u78 78) u93 93),Z1340,Z1340⟩,⟨Z2238,(R (R Z5453 u91 91) u127 127),Z2238,Z2238⟩,⟨(R u121 Z2979 121),(R Z6338 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4256 u91 91),(R Z7471 u47 47),(R u79 Z526 79)⟩,⟨Z1761,(R Z5081 u86 86),Z1761,Z1761⟩,⟨(R Z2503 u128 128),(R Z5573 u93 93),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3351,(R (R Z6650 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4408 u93 93),(R (R Z7666 u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨Z1964,(R (R (R Z5208 u87 87) u91 91) u93 93),Z1964,Z1964⟩,⟨Z2706,Z5812,Z2706,Z2706⟩,⟨Z3586,(R (R Z6828 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3839,Z7096,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R (R Z4757 u78 78) u86 86),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5362 u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2901,Z6146,Z2901,Z2901⟩⟩,⟨⟨Z334,(R (R Z4048 u78 78) u127 127),(R Z7340 u47 47),Z334⟩,⟨(R Z1420 u32 32),(R Z4854 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2271 106),(R Z5491 u91 91),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3028 121),Z6406,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4299,Z7501,(R u68 Z580 68)⟩,⟨Z1815,(R (R Z5106 u86 86) u93 93),Z1815,Z1815⟩,⟨Z2585,Z5660,Z2585,Z2585⟩,⟨Z3413,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),Z4506,(R (R Z7722 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R Z2001 u47 47),(R (R Z5230 u87 87) u93 93),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2729 53),Z5854,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3645,(R (R Z6877 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R (R Z7151 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u96 Z1228 96),(R (R Z4780 u78 78) u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2179 106),Z5399,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2927 57),Z6210,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4164 u86 86),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z4887 u78 78),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z5507 u91 91) u127 127),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3098,(R Z6482 u47 47),Z3098,Z3098⟩⟩,⟨⟨Z654,(R Z4347 u91 91),(R (R Z7551 u64 64) u128 128),Z654⟩,⟨(R u68 Z1853 68),(R Z5139 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,Z5699,Z2646,Z2646⟩,⟨Z3469,Z6735,Z3469,Z3469⟩⟩,⟨⟨Z935,Z4596,(R (R Z7807 u64 64) u128 128),Z935⟩,⟨Z2025,(R Z5278 u87 87),Z2025,Z2025⟩,⟨(R u117 Z2749 117),(R Z5870 u127 127),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3721,Z6935,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R (R Z7026 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4683,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z2053,(R Z5310 u87 87),Z2053,Z2053⟩,⟨(R u117 Z2787 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3992 u78 78) u91 91),Z7222,(R u65 Z202 65)⟩,⟨Z1320,(R (R Z4806 u78 78) u91 91),Z1320,Z1320⟩,⟨Z2221,(R (R Z5424 u91 91) u93 93),Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z6298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z461,(R Z4218 u87 87),(R Z7448 u30 30),Z461⟩,⟨Z1712,(R (R Z5061 u86 86) u87 87),Z1712,Z1712⟩,⟨Z2481,(R Z5554 u93 93),Z2481,Z2481⟩,⟨Z3209,(R (R Z6554 u30 30) u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z746 79),(R Z4385 u93 93),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u79 Z746 79)⟩,⟨Z1931,(R (R Z5189 u86 86) u127 127),Z1931,Z1931⟩,⟨Z2684,(R Z5751 u127 127),Z2684,Z2684⟩,⟨Z3563,Z6787,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R Z7064 u46 46),(R u65 Z33 65)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R Z4720 u127 127),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2073,(R Z5334 u93 93),Z2073,Z2073⟩,⟨Z2859,(R Z6090 u47 47),Z2859,Z2859⟩⟩,⟨⟨Z258,(R Z4029 u78 78),Z7294,Z258⟩,⟨(R Z1364 u31 31),(R (R (R Z4825 u78 78) u93 93) u127 127),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2242,(R Z5462 u91 91),Z2242,Z2242⟩,⟨Z2999,(R (R Z6348 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z548 4),Z4266,(R Z7475 u46 46),(R u4 Z548 4)⟩,⟨Z1782,(R (R Z5087 u86 86) u127 127),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5577 u93 93),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,(R Z6662 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4414 u93 93),(R (R Z7677 u64 64) u128 128),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1970,(R (R Z5215 u87 87) u91 91),Z1970,Z1970⟩,⟨Z2713,(R Z5816 u127 127),Z2713,Z2713⟩,⟨Z3594,(R (R Z6844 u30 30) u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,Z7112,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1155 u31 31),(R (R Z4763 u78 78) u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 Z2125 121),Z5369,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R Z6160 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z341 4),(R Z4126 u86 86),(R Z7356 u30 30),(R u4 Z341 4)⟩,⟨Z1435,(R (R Z4858 u78 78) u127 127),Z1435,Z1435⟩,⟨Z2275,(R Z5495 u91 91),Z2275,Z2275⟩,⟨Z3066,Z6422,Z3066,Z3066⟩⟩,⟨⟨(R u68 Z587 68),(R Z4309 u127 127),Z7510,(R u68 Z587 68)⟩,⟨(R u4 Z1822 4),(R (R Z5111 u86 86) u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z5677,Z2607,Z2607⟩,⟨Z3422,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z882,Z4520,(R Z7730 u47 47),Z882⟩,⟨Z2007,(R (R (R Z5234 u87 87) u93 93) u127 127),Z2007,Z2007⟩,⟨(R (R u53 Z2736 53) u61 61),Z5858,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3672,(R Z6881 u47 47),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R (R Z7166 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u57 Z1242 57),(R (R Z4784 u78 78) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2184 106),Z5404,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2931 121),Z6226,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z384,(R Z4174 u86 86),(R Z7401 u30 30),Z384⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z4891 u78 78),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u106 Z2385 106),(R Z5525 u93 93),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3102,(R (R Z6492 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4356 u91 91),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R Z677 u30 30) u46 46)⟩,⟨(R u68 Z1860 68),(R Z5161 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2657,Z5705,Z2657,Z2657⟩,⟨Z3489,Z6740,Z3489,Z3489⟩⟩,⟨⟨(R Z966 u87 87),Z4608,(R (R Z7817 u64 64) u128 128),(R Z966 u87 87)⟩,⟨Z2029,(R (R Z5284 u87 87) u127 127),Z2029,Z2029⟩,⟨Z2753,Z5958,Z2753,Z2753⟩,⟨Z3727,(R Z6956 u47 47),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z4694,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2059,(R Z5315 u91 91),Z2059,Z2059⟩,⟨(R u53 Z2809 53),Z6038,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4001 u78 78),Z7243,(R u65 Z212 65)⟩,⟨Z1328,(R (R Z4810 u78 78) u91 91),Z1328,Z1328⟩,⟨Z2225,(R (R Z5428 u91 91) u93 93),Z2225,Z2225⟩,⟨(R u57 Z2953 57),Z6306,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4238 u87 87),Z7461,(R u106 Z476 106)⟩,⟨Z1735,(R (R Z5070 u86 86) u87 87),Z1735,Z1735⟩,⟨Z2487,(R (R Z5558 u93 93) u127 127),Z2487,Z2487⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R Z6568 u30 30) u64 64) u128 128),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z4400 u93 93),Z7641,(R u95 (R u79 Z750 79) 95)⟩,⟨(R Z1949 u46 46),(R (R Z5193 u87 87) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2694,Z5800,Z2694,Z2694⟩,⟨Z3574,Z6798,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,Z7071,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1092,(R Z4729 u127 127),Z1092,Z1092⟩,⟨Z2079,(R Z5338 u93 93),Z2079,Z2079⟩,⟨Z2878,Z6102,Z2878,Z2878⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4039 u78 78),Z7301,(R (R Z280 u78 78) u86 86)⟩,⟨Z1397,(R Z4843 u78 78),Z1397,Z1397⟩,⟨Z2259,(R Z5476 u91 91),Z2259,Z2259⟩,⟨(R u57 Z3003 57),(R Z6362 u30 30),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4271,(R (R Z7483 u46 46) u47 47),(R u4 Z557 4)⟩,⟨Z1790,(R (R Z5093 u86 86) u91 91),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5581 u93 93),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R (R Z6672 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4420 u93 93) u127 127),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u96 Z804 96)⟩,⟨Z1974,(R (R Z5219 u87 87) u91 91),Z1974,Z1974⟩,⟨Z2717,Z5845,Z2717,Z2717⟩,⟨Z3620,(R Z6859 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3862,(R Z7125 u47 47),(R u4 Z146 4)⟩,⟨Z1186,(R (R (R Z4767 u78 78) u86 86) u127 127),Z1186,Z1186⟩,⟨(R u106 Z2167 106),Z5383,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2914 57),Z6174,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4133 u86 86) u93 93),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R Z1444 u91 91),(R Z4872 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2281 106),(R Z5499 u91 91),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3075 u64 64),Z6442,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z595,(R (R Z4316 u91 91) u93 93),(R Z7519 u47 47),Z595⟩,⟨(R u4 Z1831 4),(R Z5127 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,Z5689,Z2611,Z2611⟩,⟨Z3428,Z6719,Z3428,Z3428⟩⟩,⟨⟨(R Z911 u86 86),Z4536,(R (R Z7756 u30 30) u47 47),(R Z911 u86 86)⟩,⟨Z2011,(R Z5252 u87 87),Z2011,Z2011⟩,⟨(R u117 Z2740 117),(R Z5862 u127 127),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3680,(R (R Z6900 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3886,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z4790 u78 78),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u106 Z2188 106),Z5409,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2935 121),Z6250,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4184 u86 86),Z7412,(R u1 Z398 1)⟩,⟨(R u96 Z1646 96),(R Z4895 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5529 u93 93),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3158,Z6506,Z3158,Z3158⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4364 u91 91),(R (R Z7577 u64 64) u128 128),(R u95 (R u79 Z734 79) 95)⟩,⟨Z1871,(R Z5174 u86 86),Z1871,Z1871⟩,⟨Z2662,Z5722,Z2662,Z2662⟩,⟨Z3527,(R (R Z6763 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z970,(R Z4618 u127 127),(R (R (R Z7831 u47 47) u64 64) u128 128),Z970⟩,⟨Z2035,(R Z5296 u87 87),Z2035,Z2035⟩,⟨(R u53 Z2757 53),Z5974,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3735,(R (R Z6970 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R Z7050 u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z4702,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2064,(R Z5323 u91 91),Z2064,Z2064⟩,⟨(R u53 Z2819 53),Z6050,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z225,(R Z4016 u78 78),(R (R Z7271 u64 64) u128 128),Z225⟩,⟨Z1336,(R (R Z4815 u78 78) u93 93),Z1336,Z1336⟩,⟨Z2233,(R Z5445 u91 91),Z2233,Z2233⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6322,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4248 u87 87),Z7466,(R Z514 u15 15)⟩,⟨Z1744,(R (R Z5074 u86 86) u93 93),Z1744,Z1744⟩,⟨Z2495,(R Z5569 u93 93),Z2495,Z2495⟩,⟨Z3331,Z6630,Z3331,Z3331⟩⟩,⟨⟨Z771,(R Z4404 u93 93),(R (R (R Z7651 u30 30) u64 64) u128 128),Z771⟩,⟨Z1959,(R Z5204 u87 87),Z1959,Z1959⟩,⟨Z2700,(R Z5806 u127 127),Z2700,Z2700⟩,⟨Z3579,(R Z6815 u47 47),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3831,(R Z7079 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1100 u30 30),(R (R Z4752 u78 78) u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2083,Z5356,Z2083,Z2083⟩,⟨Z2891,Z6126,Z2891,Z2891⟩⟩,⟨⟨Z304,(R Z4044 u78 78),(R (R Z7319 u64 64) u128 128),Z304⟩,⟨Z1410,(R (R Z4848 u78 78) u127 127),Z1410,Z1410⟩,⟨Z2267,(R (R Z5480 u91 91) u127 127),Z2267,Z2267⟩,⟨(R u57 Z3013 57),(R Z6390 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4293,(R (R Z7488 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1805,(R (R Z5099 u86 86) u91 91),Z1805,Z1805⟩,⟨Z2576,(R (R Z5585 u93 93) u127 127),Z2576,Z2576⟩,⟨Z3386,(R (R Z6685 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),Z4493,(R Z7709 u47 47),(R u65 Z840 65)⟩,⟨Z1984,(R (R Z5224 u87 87) u93 93),Z1984,Z1984⟩,⟨(R u53 Z2724 53),(R Z5849 u127 127),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3637,(R (R Z6868 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,(R (R Z7134 u30 30) u47 47),(R u4 Z155 4)⟩,⟨(R Z1203 u32 32),(R (R Z4773 u78 78) u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2175 106),Z5388,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2920 57),Z6190,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4144 u86 86),(R Z7389 u47 47),(R u68 Z366 68)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4883 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2287,(R Z5503 u91 91),Z2287,Z2287⟩,⟨Z3088,(R Z6454 u30 30),Z3088,Z3088⟩⟩,⟨⟨(R u45 Z619 45),(R Z4334 u91 91),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u45 Z619 45)⟩,⟨(R u4 Z1837 4),(R Z5133 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,Z5693,Z2635,Z2635⟩,⟨Z3451,(R (R Z6730 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R Z916 u86 86),Z4548,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R Z916 u86 86)⟩,⟨Z2020,(R Z5261 u87 87),Z2020,Z2020⟩,⟨(R u117 Z2744 117),Z5866,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3686,(R (R Z6916 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3966,Z7190,(R u68 Z172 68)⟩,⟨(R Z1309 u30 30),(R Z4795 u78 78),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2204,Z5413,Z2204,Z2204⟩,⟨(R u121 Z2939 121),Z6270,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4188 u86 86) u127 127),Z7428,(R u65 Z422 65)⟩,⟨(R u1 Z1663 1),(R Z4899 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2445 79),(R Z5535 u93 93),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),Z6526,(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4368 u91 91) u127 127),(R (R Z7587 u64 64) u128 128),(R u79 Z738 79)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5179 u86 86),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2667,Z5738,Z2667,Z2667⟩,⟨Z3534,(R Z6769 u30 30),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z980 4),Z4666,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z2040,(R (R Z5302 u87 87) u127 127),Z2040,Z2040⟩,⟨(R u53 Z2761 53),Z6002,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3741,Z6985,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35083 ok35083)
