import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s37800 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359011) (lf 7674584203072756809742) (lf 155653)) (node (lf 12013838499) (lf 15435874311) (lf 7674692301558441803812) (lf 12013838499)) (node (lf 125908377247941) (lf 117659958689846) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 1022431474689376278) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646761) (lf 3490127) (lf 7674638249566820237332) (lf 1646761)) (node (lf 3020251147) (lf 1026940570868416602) (lf 1153029268558086192) (lf 3020251147)) (node (lf 112713566560397) (lf 15435874382) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859787) (lf 972867686110003236) (lf 1859787) (lf 1859787))) (node (node (lf 10134659219) (lf 3424627) (lf 101165136543766) (lf 10134659219)) (node (lf 97318457376912) (lf 15435874348) (lf 114362363281476) (lf 97318457376912)) (node (lf 12544308434414017740820) (lf 123152819290190) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 15235268670) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 8926396468) (lf 7231871362397781671968) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 9298140893534214635566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825607806998102042) (lf 1022435872064864268) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358953199) (lf 1153003977374351372) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1204359) (lf 3522861) (lf 7010609502809062080526) (lf 1204359)) (node (lf 125355601207428) (lf 963882479503720524) (lf 127554355527716) (lf 125355601207428)) (node (lf 8486466154191170060422) (lf 981884781841825846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 828747000475746330) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13624369291) (lf 3277145) (lf 7305793440084505690132) (lf 13624369291)) (node (lf 33538393350157) (lf 1135030260326170720) (lf 7674701319752812838968) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 14362214486) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 1022435873809694758) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182981059645284720644) (lf 3383707) (lf 108861718052886) (lf 10182981059645284720644)) (node (lf 33538661834773) (lf 119854284357676) (lf 8560262142076933308496) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 1008923971792142422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 13288366150) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684796045) (lf 1008906381149601846) (lf 7231952427191074488352) (lf 12684796045)) (node (lf 33539064504365) (lf 102262098051124) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451415) (lf 1022407284896333838) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 8560036924712169029644) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3227961) (lf 1153043559927758862) (lf 1351813)) (node (lf 127005875364007) (lf 8926396494) (lf 1153025969352065062) (lf 127005875364007)) (node (lf 14564270279) (lf 139650460008506) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243913) (lf 1022413883174158368) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9961593105863934074886) (lf 3391845) (lf 6125039690877872898070) (lf 9961593105863934074886)) (node (lf 91277957943850287122169870) (lf 139646903238768) (lf 7674728343549600366652) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 138553766936676) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 1022435874480783408) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 9060335660) (lf 7231862351899992031258) (lf 1253401)) (node (lf 34638307581975) (lf 8043600166933097791534) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 9298194966416557129828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753999036600) (lf 15235481688) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 10403111055) (lf 102263507779642) (lf 8560172043696106668064) (lf 10403111055)) (node (lf 140200551866543) (lf 123151745400884) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 1022401787740766228) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 104463000387596) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335897) (lf 3227973) (lf 7674566191972782178324) (lf 335897)) (node (lf 7046897705) (lf 981902375571374166) (lf 8560118009296671146032) (lf 7046897705)) (node (lf 13758980291) (lf 9372080998813587701818) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 140748226584608) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 3359083) (lf 8560027923010472411158) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 837769590141796396) (lf 7674737351848366751806) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 963882477960216652) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 15235219512) (lf 974931) (lf 974931))) (node (node (lf 14563877013) (lf 425989) (lf 8560226083593100328986) (lf 14563877013)) (node (lf 9076653869361651925158) (lf 918829986730311726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210304249880) (lf 693631315072991244) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711436586065690684) (lf 6493893502061884063756) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1318945) (lf 14362001415) (lf 7231871364596804927524) (lf 1318945)) (node (lf 14161633475) (lf 1144034160575987764) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 140752723279892) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162391) (lf 6124994650483552600078) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3227941) (lf 7305658328797149446158) (lf 548871)) (node (lf 8338730055520019054755) (lf 917511) (lf 104464611000356) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 126456051843126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076771388835266596) (lf 15234940950) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812045835) (lf 3375445) (lf 6936804515414115024916) (lf 1812045835)) (node (lf 11745452195) (lf 119855828041818) (lf 114361021104176) (lf 11745452195)) (node (lf 1062963875027697860) (lf 117661971955796) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1663147) (lf 1022439172210409508) (lf 1663147) (lf 1663147))) (node (node (lf 10403111059) (lf 3252619) (lf 7674692293861860409366) (lf 10403111059)) (node (lf 1466419) (lf 112155421147180) (lf 127556503011396) (lf 1466419)) (node (lf 119311307415701) (lf 126451354222670) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 1022425980218163268) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 12214255621) (lf 8560036935707285307424) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 9298167915131978907694) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967331868826) (lf 1044912086344032268) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358887615) (lf 6789122472035066576908) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335435) (lf 3211569) (lf 7674728318260832927758) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 112159112429644) (lf 7674638259462424887334) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 9371954895824997842998) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 1022431474957811738) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 42334217707533) (lf 3440987) (lf 8560181044298291658772) (lf 42334217707533)) (node (lf 90673421238057828838834188) (lf 1144037459715145824) (lf 8560172056890246201400) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 125358956118106) (lf 1712209) (lf 1712209)) (node (lf 138554371768524) (lf 1044959919260631078) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1237015) (lf 3506559) (lf 8560226081394077073430) (lf 1237015)) (node (lf 31339638464533) (lf 125351842578476) (lf 17181573200) (lf 31339638464533)) (node (lf 119311441748167) (lf 1035945569556414550) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 140750776721478) (lf 16577650871) (lf 16577650871))) (node (node (lf 103364428988556) (lf 1135007170716205110) (lf 8560118000500578123808) (lf 103364428988556)) (node (lf 16980091067) (lf 14362001460) (lf 16980091067) (lf 16980091067)) (node (lf 123710025195735) (lf 828740403405979662) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293443) (lf 7674638245168773726220) (lf 3293443) (lf 3293443)))) (node (node (node (lf 188423) (lf 3391803) (lf 7674521155976508391444) (lf 188423)) (node (lf 8486322024707362447494) (lf 139646433083399) (lf 114360350015526) (lf 8486322024707362447494)) (node (lf 15638012101) (lf 1008908577555464250) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960348811304) (lf 1022424878290599968) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 783705509597364358) (lf 3539301) (lf 7231844335302459260950) (lf 783705509597364358)) (node (lf 105015240155303) (lf 819750793317302316) (lf 7969885255928744820796) (lf 105015240155303)) (node (lf 123709085556881) (lf 139653412798566) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 1044959919931719728) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972893719) (lf 119855827861548) (lf 7674638252865355120666) (lf 5972893719)) (node (lf 101717107957911) (lf 8264979110216524578862) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 137998239555598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 140752723837016) (lf 1024123) (lf 1024123))) (node (node (lf 14966546575) (lf 13690830855) (lf 1153030366995988512) (lf 14966546575)) (node (lf 17114325175) (lf 139646433083444) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 1022413882368851988) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162383) (lf 8560172032700990390284) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3211591) (lf 6493992585651732906004) (lf 1253511)) (node (lf 15637749927) (lf 1026938371845161046) (lf 7674692308155511570480) (lf 15637749927)) (node (lf 14698504331) (lf 119860458373196) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 1022408385884373028) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 3506539) (lf 91269531746326) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 1144014369366392876) (lf 114361960628286) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 9371972922318135263308) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 1044959920468590648) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 112159112134708) (lf 17181130778) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1008901980485697582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 1022407284762116108) (lf 14564384969) (lf 14564384969)) (node (lf 140754468946156) (lf 6493920523659648335884) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 158336117121040) (lf 14630469639) (lf 7010555471708161441828) (lf 158336117121040)) (node (lf 46734412161093) (lf 1144037459110920244) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564843680) (lf 1022405086409916438) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293463) (lf 1153003977508569102) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 6936768483318561112078) (lf 286739)) (node (lf 88253503491431971867082756) (lf 16912539772) (lf 7674737337554715590692) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 918834384776822838) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062977070778040516) (lf 140752723296278) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 9597722763) (lf 3490133) (lf 8560117993903508357140) (lf 9597722763)) (node (lf 12550758539) (lf 1026943867054456839) (lf 118759067680816) (lf 12550758539)) (node (lf 1062962225558880396) (lf 126458065109076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389533805) (lf 828753597545512998) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161240211) (lf 3375485) (lf 8560136009401529499670) (lf 14161240211)) (node (lf 3959873587) (lf 1144026463994478636) (lf 1153035867104346182) (lf 3959873587)) (node (lf 117112082825364) (lf 139646433361998) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986798679) (lf 15235317828) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797005) (lf 918834388467810358) (lf 7231916398394055458848) (lf 10805797005)) (node (lf 103916399648923) (lf 12214255668) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1022398488803180558) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 87970325725196) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3326257) (lf 108861181181966) (lf 1597603)) (node (lf 96218610196643) (lf 117656670355534) (lf 6936804525309719674918) (lf 96218610196643)) (node (lf 5436416069) (lf 116560715481146) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 1044919782925426714) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887797121270329483268) (lf 3162463) (lf 1153035863748902932) (lf 9887797121270329483268)) (node (lf 34637904994343) (lf 1144039658604183652) (lf 114361557975096) (lf 34637904994343)) (node (lf 62127843434569) (lf 139652607492186) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 1022418282294476848) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777044238889312262) (lf 95666571690028) (lf 17181098006) (lf 10256777044238889312262)) (node (lf 93091568025198314593337364) (lf 139646433361964) (lf 17181638744) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 9371954915616207143002) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577798361) (lf 13959454800) (lf 16577798361) (lf 16577798361))) (node (node (lf 12819112091) (lf 12482723847) (lf 8560136014899087638560) (lf 12819112091)) (node (lf 69823216705591) (lf 15435874356) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321431) (lf 1022431474152505358) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 7231952416195958210572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3522875) (lf 7674539170375017906196) (lf 1237127)) (node (lf 3288670247) (lf 981901275925528660) (lf 1153040263003439142) (lf 3288670247)) (node (lf 1663051) (lf 9298113878533520130106) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 972865487086747680) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473615) (lf 3457383) (lf 8560009908611962896406) (lf 3288473615)) (node (lf 131404458762415) (lf 1144009971319816236) (lf 8560226102284798001212) (lf 131404458762415)) (node (lf 123159329734800) (lf 963882476215320652) (lf 123159329734800) (lf 123159329734800)) (node (lf 13577312605488510992432) (lf 882806688678707256) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825475609) (lf 11677319173) (lf 7231952423892539605018) (lf 3825475609)) (node (lf 101717107859607) (lf 117659421818926) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 138000521257008) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 15570108515) (lf 2072827) (lf 2072827))) (node (node (lf 14966841495) (lf 638983) (lf 1153035864554209312) (lf 14966841495)) (node (lf 4765294659) (lf 981902372551442484) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 1022425976996937748) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293455) (lf 122055186694156) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253509) (lf 3375437) (lf 90169885884436) (lf 1253509)) (node (lf 12416589993) (lf 117656804786262) (lf 1153024870511509552) (lf 12416589993)) (node (lf 44535388872717) (lf 13691125836) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 1022420480512458788) (lf 1941731) (lf 1941731))) (node (node (lf 14027071633) (lf 3408241) (lf 7231916392896497319958) (lf 14027071633)) (node (lf 62125695688721) (lf 1144016568389681196) (lf 1153040264614051902) (lf 62125695688721)) (node (lf 14698569923) (lf 117655261069390) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 1022435875286089788) (lf 2056419) (lf 2056419))) (node (node (lf 1270064574753816586) (lf 117656804573236) (lf 6789140497428692369440) (lf 1270064574753816586)) (node (lf 11511025036863824265240) (lf 1144009971320078382) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564368537) (lf 1022413881831981068) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 8559955859918876213260) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 15033171975) (lf 8560081973902582349860) (lf 1319057)) (node (lf 97926681079912863791333380) (lf 1135033558256894004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 1022408384944848918) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 6789122473134578204686) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1153018271159943182) (lf 1204357)) (node (lf 92370051022980) (lf 17046757502) (lf 8191291207615796346916) (lf 92370051022980)) (node (lf 127007083520195) (lf 100063074959414) (lf 127007083520195) (lf 127007083520195)) (node (lf 1062975421309026468) (lf 1022407285701640218) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403045515) (lf 3490135) (lf 103364025614356) (lf 10403045515)) (node (lf 33538124898341) (lf 123152819290117) (lf 7010609525898806263864) (lf 33538124898341)) (node (lf 61029271347279) (lf 119861129461846) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315693645) (lf 1022425978204897318) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801155093) (lf 3473789) (lf 7674728322658879438870) (lf 46732801155093)) (node (lf 12550824099) (lf 138546787237932) (lf 1153043563685855302) (lf 12550824099)) (node (lf 65427317923927) (lf 9298122900026426048596) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023655) (lf 140752723673156) (lf 2023655) (lf 2023655))) (node (node (lf 12684845197) (lf 981884783251111990) (lf 8191147090228696973344) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 1035927976698888244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690001999) (lf 1022401787338113038) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304359002337) (lf 7231862344203410636812) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 303109) (lf 3522869) (lf 1153035863346249742) (lf 303109)) (node (lf 127005875314855) (lf 123154228576334) (lf 7010609516003201613862) (lf 127005875314855)) (node (lf 7047094345) (lf 125356808634426) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 1022407286104293408) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3473761) (lf 17181081620) (lf 1171471)) (node (lf 34637770743823) (lf 1144040758115811430) (lf 122058139484216) (lf 34637770743823)) (node (lf 62127843418185) (lf 138553498501216) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927727) (lf 936845486160740400) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642899) (lf 360453) (lf 6493974574551758274586) (lf 14429642899)) (node (lf 34638441930791) (lf 95665028235310) (lf 17181769832) (lf 34638441930791)) (node (lf 118211661586583) (lf 1035951067114553440) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248886969) (lf 1044959922079203408) (lf 17248886969) (lf 17248886969))) (node (node (lf 14966595735) (lf 954865384510095418) (lf 8560145022098342395936) (lf 14966595735)) (node (lf 105015911309487) (lf 112155421147188) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114587355) (lf 15234875406) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 7010609501709550452748) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335879) (lf 3350935) (lf 6789122476433113088020) (lf 335879)) (node (lf 3825541157) (lf 1135023663256404052) (lf 6936804530807277813808) (lf 3825541157)) (node (lf 5167996939) (lf 1008908578629353530) (lf 5167996939) (lf 5167996939)) (node (lf 909421) (lf 999887084851019808) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 3228009) (lf 6936714444521079078934) (lf 5435957261)) (node (lf 105015105872015) (lf 117653515960364) (lf 122058407919676) (lf 105015105872015)) (node (lf 5839167571) (lf 112157702864972) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 1022431476971077688) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 963865986829303854) (lf 7674737332057157451802) (lf 12416393367)) (node (lf 105015642841239) (lf 126455514972206) (lf 105015642841239) (lf 105015642841239)) (node (lf 103971162662587912732344344) (lf 17181925475) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072701) (lf 140752723886174) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619568790) (lf 14227767303) (lf 17181179936) (lf 999903581619568790)) (node (lf 13624713411) (lf 1144031961552699444) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 9932922900) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227925) (lf 6493920524759159963662) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384593) (lf 3359055) (lf 6789194534027151147028) (lf 1384593)) (node (lf 1400875) (lf 1144031962157006934) (lf 7305793455477668479024) (lf 1400875)) (node (lf 12249124497688531386380) (lf 14362001486) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958115) (lf 891802892817186852) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 3506545) (lf 1153018271696814102) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 14362001452) (lf 7674737355146901635140) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 1135026961187029070) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 891817186468347966) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 123154362794036) (lf 90170691190816) (lf 1269899)) (node (lf 12416639129) (lf 963865985285799982) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844703002698) (lf 891789698677653516) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529086) (lf 7231799293808627335180) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2885984291) (lf 15301640199) (lf 7674674287159932289060) (lf 2885984291)) (node (lf 125907840311491) (lf 8264979114614571089974) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 1022420479572934678) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 8560009904213916385294) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3522851) (lf 90169483231246) (lf 286725)) (node (lf 11476983971) (lf 15436144742) (lf 103365099356196) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 119858981978166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280644) (lf 972859989528608790) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7379454317793767374980) (lf 3244369) (lf 96766955749396) (lf 7379454317793767374980)) (node (lf 3959808043) (lf 1035947769988956250) (lf 7674737344151785357360) (lf 3959808043)) (node (lf 130306155323589) (lf 917582) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859755) (lf 1022435873675477028) (lf 1859755) (lf 1859755))) (node (node (lf 10403094675) (lf 3473779) (lf 8560117995003019984918) (lf 10403094675)) (node (lf 11879694480) (lf 917548) (lf 8560226106682844512324) (lf 11879694480)) (node (lf 119311307530437) (lf 1135030259721961550) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852564565) (lf 16845881406) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698373275) (lf 7516618759) (lf 7674593220167616217120) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 9371927869829187059758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 9396051980) (lf 122610245066955) (lf 122610245066955)) (node (lf 141304358953183) (lf 6051252709085342334988) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1335431) (lf 3440943) (lf 7674692289463813898254) (lf 1335431)) (node (lf 1368103) (lf 981896877879017548) (lf 17181212708) (lf 1368103)) (node (lf 1035945575462789254) (lf 8412724203990356328502) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 65427854647335) (lf 1022418280818081818) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7453250302387237781643) (lf 3342681) (lf 7674728321559367811092) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 1135030260460388448) (lf 104465953177656) (lf 33538124849165)) (node (lf 100949364581849158054887438) (lf 138552827412566) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484325) (lf 11140882470) (lf 16980484325) (lf 16980484325))) (node (node (lf 14295408787) (lf 3408255) (lf 1153030366324899862) (lf 14295408787)) (node (lf 29140480991253) (lf 123152819290156) (lf 1153040265822011472) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 9298167937122211463254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 15235334214) (lf 17114783927) (lf 17114783927))) (node (node (lf 87971266199692) (lf 1026920779524898870) (lf 7674674284960909033504) (lf 87971266199692)) (node (lf 68723570860085) (lf 13690830900) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451407) (lf 747675610113163278) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195139) (lf 7010555458514021908492) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3277113) (lf 5903633724897170210836) (lf 1613957)) (node (lf 6715398561535624495238) (lf 9060614222) (lf 7674728331454972461094) (lf 6715398561535624495238)) (node (lf 15638012103) (lf 918836583800078394) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 828750299010629664) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731956875) (lf 3424613) (lf 6493974572352735019030) (lf 9731956875)) (node (lf 97318524510375) (lf 139646433361927) (lf 107764756545596) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 139653278580836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 11811971120) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 116557158711340) (lf 7674584209669826576410) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 8264961095818015064110) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 1144040757645934694) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753998905528) (lf 1022439175700070488) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 12819062935) (lf 1144016568389681159) (lf 7674737335355692335136) (lf 12819062935)) (node (lf 17114325179) (lf 126450682937396) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018337) (lf 1022405086275698708) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260685) (lf 8560145011103226118156) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598041) (lf 3293509) (lf 87970862596116) (lf 598041)) (node (lf 11342766245) (lf 1008923973201428566) (lf 1153022671488221232) (lf 11342766245)) (node (lf 14698520779) (lf 13690847308) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 140752723378208) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 3391851) (lf 6494001593950499291158) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 12214255660) (lf 108864402407486) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 8412724216084984234060) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 999900278990553144) (lf 974899) (lf 974899))) (node (node (lf 12416458905) (lf 1089588) (lf 1153035864151556122) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 8265060175009817395246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 720652912837263372) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020088513050675347516) (lf 7674485122781442850828) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 158331889188880) (lf 14362402902) (lf 7674593222366639472676) (lf 158331889188880)) (node (lf 8338874188302428700867) (lf 1035951066443415604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564909264) (lf 693636812631130134) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211543) (lf 6493929531958414721038) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 7674593210272011567118) (lf 155659)) (node (lf 1351717) (lf 1106032) (lf 7674728330355460833316) (lf 1351717)) (node (lf 8412670172896167501956) (lf 12214730806) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132933) (lf 1022439171270885398) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 2885787659) (lf 3391829) (lf 7231952420594004721684) (lf 2885787659)) (node (lf 12550791339) (lf 1135026961791287386) (lf 8191291214212866113584) (lf 12550791339)) (node (lf 936861435992506508) (lf 119860995244116) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224444023323630321834) (lf 1044925280483565604) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013723795) (lf 3449251) (lf 7969840199041750106134) (lf 12013723795)) (node (lf 3691421747) (lf 1008918473160097836) (lf 17181474884) (lf 3691421747)) (node (lf 118761551708356) (lf 1135033558256894030) (lf 118761551708356) (lf 118761551708356)) (node (lf 8523800679) (lf 1022431477776384068) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111115) (lf 12214902838) (lf 1153012774809681952) (lf 14698111115)) (node (lf 105016045559987) (lf 9371954891426951331886) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126021967331803290) (lf 1044959917515800588) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304358756543) (lf 7231844329804901122060) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597579) (lf 3244337) (lf 107761669537806) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1135019265344110668) (lf 96768163708966) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 8486529194683838267446) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 972862188551864346) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887652990688889487364) (lf 3473755) (lf 114359142055956) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1035953267681312868) (lf 7674737348549831868472) (lf 1433647)) (node (lf 53331750412365) (lf 126458467762266) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 140752723427366) (lf 1957999) (lf 1957999))) (node (node (lf 10256632912558071889926) (lf 3539327) (lf 1153035863883120662) (lf 10256632912558071889926)) (node (lf 33538661720085) (lf 126451354222636) (lf 1153043564356943952) (lf 33538661720085)) (node (lf 119311441748119) (lf 1135024762163953750) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001705) (lf 140752723689542) (lf 17249001705) (lf 17249001705))) (node (node (lf 103364831641740) (lf 1144014369366392839) (lf 1153022670414479392) (lf 103364831641740)) (node (lf 16912982202) (lf 14630469684) (lf 16912982202) (lf 16912982202)) (node (lf 140202833862875) (lf 1022418280012775438) (lf 140202833862875) (lf 140202833862875)) (node (lf 3416479) (lf 96766418878476) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3440955) (lf 82473304375316) (lf 319495)) (node (lf 8486322024707295297670) (lf 139647037456462) (lf 8191291208715307974694) (lf 8486322024707295297670)) (node (lf 14564335817) (lf 1026922976333381690) (lf 14564335817) (lf 14564335817)) (node (lf 13282160193960214593576) (lf 891800693793931296) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1187857) (lf 3359079) (lf 7674566193072293806102) (lf 1187857)) (node (lf 97318524477583) (lf 837765192095219756) (lf 8191246184813662093372) (lf 97318524477583)) (node (lf 123159329734856) (lf 16912449648) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722499121) (lf 140752723509296) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2214797333) (lf 8926396460) (lf 96767358402586) (lf 2214797333)) (node (lf 105015777091751) (lf 112161863598126) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 137999447515168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 14898978910) (lf 1040507) (lf 1040507))) (node (node (lf 14966841499) (lf 13691314252) (lf 114359947362336) (lf 14966841499)) (node (lf 17114325167) (lf 1026937269984591924) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457315872) (lf 1022418280415428628) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211535) (lf 114358605185036) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384583) (lf 3260743) (lf 6789140490831622602772) (lf 1384583)) (node (lf 11879653541) (lf 1035945570965700694) (lf 103365904662576) (lf 11879653541)) (node (lf 981896882577490058) (lf 123158993305676) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 614443) (lf 792723701014855716) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 3539307) (lf 1153012774138593302) (lf 11879456909)) (node (lf 1450033) (lf 12482723884) (lf 8191291221909447508030) (lf 1450033)) (node (lf 14698602707) (lf 1144026463994773580) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 140754334187576) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 9060335668) (lf 1153049058291286042) (lf 50031738707987)) (node (lf 1515577) (lf 1035923578652573742) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 747674510601535500) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606910140) (lf 7231790286609372577804) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1297089471455625232) (lf 14630838362) (lf 7231916400593078714404) (lf 1297089471455625232)) (node (lf 55530505183301) (lf 125351842578484) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397715736690848) (lf 738672808904917014) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326231) (lf 84671925010446) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3227943) (lf 7674638246268285353998) (lf 548883)) (node (lf 88255274378863047984037892) (lf 17046683653) (lf 8560181053094384680996) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 8265060179407863906358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062977070778040484) (lf 140754333909014) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10403029131) (lf 3408215) (lf 1153022669609173012) (lf 10403029131)) (node (lf 837765199679471754) (lf 1026943869403299936) (lf 122057602613296) (lf 837765199679471754)) (node (lf 1062963875027648652) (lf 14227996756) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194637) (lf 1022418281623388198) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7674701301061115166742) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 123151745400876) (lf 122059079008326) (lf 12550856883)) (node (lf 118761551593620) (lf 8412679184486756958292) (lf 118761551593620) (lf 118761551593620)) (node (lf 7986798647) (lf 999906876060319812) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684894363) (lf 100064618463286) (lf 7305703374689027883040) (lf 12684894363)) (node (lf 105015911211163) (lf 100060793061428) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 675618016075104270) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099733975230) (lf 8560009903114404757516) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 1153030365788028942) (lf 7158066364012550996100)) (node (lf 100616656707747) (lf 117656804573262) (lf 7674674288259443916838) (lf 100616656707747)) (node (lf 5973286981) (lf 117660227125306) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 1044959918455324698) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13758472331) (lf 3318163) (lf 8191327227616722354196) (lf 13758472331)) (node (lf 26941189316623) (lf 1144039658738401380) (lf 8191291218610912624696) (lf 26941189316623)) (node (lf 62128917192783) (lf 125359358771296) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 855780692867924016) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282175639) (lf 100064484048940) (lf 1153043560464629782) (lf 12282175639)) (node (lf 93091568025196665124454420) (lf 819750793317351470) (lf 1153043564893814872) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 8486529214475047567450) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798329) (lf 15235416144) (lf 16577798329) (lf 16577798329))) (node (node (lf 14966595739) (lf 12483354682) (lf 1153024869437767712) (lf 14966595739)) (node (lf 69823216705583) (lf 917556) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114603743) (lf 972855591482097678) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 7674674273965792755724) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3162431) (lf 6051252713483388846100) (lf 1368199)) (node (lf 3825541159) (lf 1026937272199315540) (lf 122056931524646) (lf 3825541159)) (node (lf 5302231115) (lf 963872582355566650) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 1022435873407041568) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957263) (lf 3506535) (lf 1153009475603660822) (lf 5435957263)) (node (lf 131403519221903) (lf 426028) (lf 1153035866433257532) (lf 131403519221903)) (node (lf 123159329702032) (lf 1008918473160114252) (lf 123159329702032) (lf 123159329702032)) (node (lf 13577312605488510795824) (lf 891813887933464632) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972959257) (lf 11678031918) (lf 7674701303260138422298) (lf 5972959257)) (node (lf 135802102669479) (lf 119858445107246) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 138001460781118) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089211) (lf 15571116136) (lf 2089211) (lf 2089211))) (node (node (lf 14966841487) (lf 1105998) (lf 118757993938976) (lf 14966841487)) (node (lf 5570650179) (lf 1008923970718318644) (lf 5570650179) (lf 5570650179)) (node (lf 123710025179345) (lf 936830092997951508) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326223) (lf 127552744914956) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384581) (lf 3440973) (lf 8560027921910960783380) (lf 1384581)) (node (lf 15637815465) (lf 1135024762768031830) (lf 7674701315354766327856) (lf 15637815465)) (node (lf 12249124497688531386436) (lf 138552156323916) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056429) (lf 855774095798157348) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 3441009) (lf 7674638250666331865110) (lf 14027202705)) (node (lf 62125695672361) (lf 13690830892) (lf 122058542137406) (lf 62125695672361)) (node (lf 14698569875) (lf 1135024762163740750) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 12617277500) (lf 2056371) (lf 2056371))) (node (node (lf 1270064576834265106) (lf 119855827861556) (lf 6936714450018637217824) (lf 1270064576834265106)) (node (lf 1405154423445192728) (lf 9298113871936450363438) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101272217) (lf 828739303894351884) (lf 15101272217) (lf 15101272217)) (node (lf 69826975227999) (lf 1153002877862707212) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1843361) (lf 15033491552) (lf 1153018272636338212) (lf 1843361)) (node (lf 97926681115941660810297348) (lf 139646433361972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811075) (lf 792716004433461270) (lf 811075) (lf 811075)) (node (lf 3293467) (lf 6936696425724523053070) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 7674674275065304383502) (lf 1335429)) (node (lf 1026913085091496068) (lf 112159112151116) (lf 8560226089090658467876) (lf 1026913085091496068)) (node (lf 127008023044291) (lf 963870383332311094) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 747682207182929946) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3178841) (lf 8560136008302017871892) (lf 11476787339)) (node (lf 24741897609229) (lf 123154228707424) (lf 7231970454783723536440) (lf 24741897609229)) (node (lf 52232238784527) (lf 123159664394326) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693613) (lf 936839988602601510) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836929063844724740) (lf 3506557) (lf 107762206408726) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 139646433083436) (lf 1153049061244076102) (lf 12550824083)) (node (lf 52232775720983) (lf 1144030862041284692) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023639) (lf 1022431477910601798) (lf 2023639) (lf 2023639))) (node (node (lf 10805747853) (lf 981884783385329718) (lf 8560081971703559094304) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 100063074762804) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 720654012348891150) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067233) (lf 7674584201973245181964) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 565253) (lf 3408183) (lf 122055320911886) (lf 565253)) (node (lf 100617059360931) (lf 125353251864654) (lf 7674692302657953431590) (lf 100617059360931)) (node (lf 7047159881) (lf 126456320278586) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 747685505717813280) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9961448974183116652550) (lf 3490145) (lf 6493947550754970746902) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 1144040757645852679) (lf 127555697705016) (lf 34637770711055)) (node (lf 62128917192781) (lf 139653010145376) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735119) (lf 1022431476434206768) (lf 8523735119) (lf 8523735119))) (node (node (lf 118209782145171) (lf 1089580) (lf 7674566195271317061658) (lf 118209782145171)) (node (lf 34638441930775) (lf 100067235512366) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068487) (lf 9298194964217533874272) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248755897) (lf 140751447810128) (lf 17248755897) (lf 17248755897))) (node (node (lf 12819112079) (lf 981886982408585274) (lf 7305793446681575456800) (lf 12819112079)) (node (lf 12819325111) (lf 981896874993221684) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 1044959917650018318) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 7674692288364302270476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204817) (lf 3547567) (lf 6936696429023057936404) (lf 204817)) (node (lf 7046766629) (lf 1135023663390621780) (lf 7231952435987167510576) (lf 7046766629)) (node (lf 6107553867) (lf 9298167921729048674362) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 1022439171941974048) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 3260777) (lf 7305649325995941199894) (lf 3288604689)) (node (lf 131403384938639) (lf 119852807651372) (lf 127555966140476) (lf 131403384938639)) (node (lf 6107603027) (lf 1144026463994495052) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 972878681226281016) (lf 958515) (lf 958515))) (node (node (lf 14563877015) (lf 1144009971319816199) (lf 108861986488346) (lf 14563877015)) (node (lf 100617327796375) (lf 11677859886) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565912) (lf 639588119544446988) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1711436586065756268) (lf 140753058463843) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 999903581619568782) (lf 14228185172) (lf 1153043561135718432) (lf 999903581619568782)) (node (lf 14161584323) (lf 1008926169741606964) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441489) (lf 15234924564) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277077) (lf 81373390077966) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646737) (lf 3408207) (lf 6936768486617095995412) (lf 1646737)) (node (lf 3154485291) (lf 1008926172224684122) (lf 7674728336952530599984) (lf 3154485291)) (node (lf 12249124496039062568972) (lf 14630469710) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056431) (lf 1022425978070679588) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 3539313) (lf 6936804516513626652694) (lf 1812111379)) (node (lf 11216124826914660876304) (lf 14630469676) (lf 8560181070686570725444) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 1144034160575987790) (lf 48933972254741) (lf 48933972254741)) (node (lf 1126035161941164210) (lf 936853182742134846) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1532059) (lf 125353251864628) (lf 8560027928508030550048) (lf 1532059)) (node (lf 101717040758936) (lf 9298122879135705120814) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696389844703002650) (lf 1022425976460066828) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902398014) (lf 7674521151578461880332) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87650737709102135901454371) (lf 15301927012) (lf 101166076067876) (lf 87650737709102135901454371)) (node (lf 125908377182403) (lf 112162400469046) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859779) (lf 882787996981035030) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 1153009475066789902) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 8560027918612425900046) (lf 90119)) (node (lf 12013854883) (lf 917509) (lf 8560136017098110894116) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 123157516910646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 1022435872735952918) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3260753) (lf 8560081965106489327636) (lf 1138699)) (node (lf 3959775267) (lf 1035947770123173978) (lf 108863462883376) (lf 3959775267)) (node (lf 114912724033677) (lf 16912449614) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056395) (lf 11006664740) (lf 2056395) (lf 2056395))) (node (node (lf 12013707411) (lf 3506547) (lf 1153022669743390742) (lf 12013707411)) (node (lf 97318457376912) (lf 16912449580) (lf 8560262135479863541828) (lf 97318457376912)) (node (lf 119311307530389) (lf 1144037459110920270) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852564533) (lf 1044959920871243838) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627475) (lf 139646432870405) (lf 91270202834976) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 8486511175887282241582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066907) (lf 15234859020) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953151) (lf 6125039685380314759180) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597575) (lf 3457327) (lf 104463134605326) (lf 1597575)) (node (lf 30239724199971) (lf 1008918475643289676) (lf 6789194543922755797030) (lf 30239724199971)) (node (lf 1035945575395639430) (lf 1008906379606097974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563847118798918) (lf 855768598240018458) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3359067) (lf 107762072190996) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 1144037459580928096) (lf 7674728341350577111096) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465358) (lf 139652339056726) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 15235072038) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295441557) (lf 3441023) (lf 114359276273686) (lf 14295441557)) (node (lf 33538930286629) (lf 1135030259721961516) (lf 122059750096976) (lf 33538930286629)) (node (lf 103367511432038389123694614) (lf 9371954913417183887446) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 1022439174492110918) (lf 16577781975) (lf 16577781975))) (node (node (lf 103364831690900) (lf 1035927978779656246) (lf 7969822190140798730272) (lf 103364831690900)) (node (lf 68723570860077) (lf 639028) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 1022408384407977998) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227907) (lf 7231916387398939181068) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3309881) (lf 6493929535256949604372) (lf 1105927)) (node (lf 8486285992611741450374) (lf 138547525812302) (lf 107763280150566) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 8265060181606887161914) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227497) (lf 1022418281220735008) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745239183) (lf 3457381) (lf 6789122477532624715798) (lf 11745239183)) (node (lf 105015240155307) (lf 139647037456496) (lf 8560172059089269456956) (lf 105015240155307)) (node (lf 101553901350691461298454544) (lf 15435956326) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 15235153968) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797335) (lf 117656670355500) (lf 7010555466210603302938) (lf 2214797335)) (node (lf 105015777091763) (lf 9297978763947629002798) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571222) (lf 1144052852273938544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135255501242552) (lf 1044953867785887832) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14966546583) (lf 13690830853) (lf 108862389141536) (lf 14966546583)) (node (lf 12819292335) (lf 7516831796) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 1022407285298987028) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293453) (lf 7674728317161321299980) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605869320014184452) (lf 3342661) (lf 8560009907512451268628) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 1008923973335646294) (lf 7010609521500759752752) (lf 11879653543)) (node (lf 13758980235) (lf 116561923440716) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 140754333990944) (lf 909355) (lf 909355))) (node (node (lf 11879456911) (lf 3441003) (lf 7305658333195195957270) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 918834384642424876) (lf 1153030369009254462) (lf 8781505959783715651726)) (node (lf 14698586323) (lf 9371954907919625748556) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 1022439173552586808) (lf 811091) (lf 811091))) (node (node (lf 14563942553) (lf 425991) (lf 122056126218266) (lf 14563942553)) (node (lf 9076626847213796245654) (lf 963865983540903982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 1022405085738827788) (lf 14564384981) (lf 14564384981)) (node (lf 1711436585663037500) (lf 5903624713299868942348) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1297089471455625232) (lf 14630469637) (lf 6789194542823244169252) (lf 1297089471455625232)) (node (lf 1613893) (lf 123152819290164) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 1022401787874983958) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227927) (lf 7305586271203111387150) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3309861) (lf 91268994875406) (lf 286731)) (node (lf 55528357437477) (lf 16912449541) (lf 8560172045895129923620) (lf 55528357437477)) (node (lf 1630279) (lf 138550679928886) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 1044917583902171158) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5033271307) (lf 3424597) (lf 7674674278363839266836) (lf 5033271307)) (node (lf 11745452171) (lf 1135026961925505114) (lf 8560226095687728234544) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 123159530176596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1044959919126413348) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3187075) (lf 103364159832086) (lf 14161207443)) (node (lf 3959857203) (lf 112157702848556) (lf 114362497499206) (lf 3959857203)) (node (lf 118761551708308) (lf 1144040757645852750) (lf 118761551708308) (lf 118761551708308)) (node (lf 8523800663) (lf 972885278296047684) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698373275) (lf 12214255623) (lf 6789194540624220913696) (lf 14698373275)) (node (lf 105016045559979) (lf 1035923579323858990) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020317460381850) (lf 140746884407308) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140203773386943) (lf 7305631306099873546252) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335443) (lf 3260721) (lf 8560172033800502018062) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1144026464464650316) (lf 8560081975002093977638) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 112162668904506) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 10335576090) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 8191291198819703324692) (lf 9887797105876965343236)) (node (lf 26941189349415) (lf 125353251962980) (lf 108863999754296) (lf 26941189349415)) (node (lf 62127843434573) (lf 14630649946) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 140754334040102) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256777027746147745798) (lf 1105925) (lf 122055857782806) (lf 10256777027746147745798)) (node (lf 64324987297813) (lf 1144040757645852716) (lf 1153049061915164752) (lf 64324987297813)) (node (lf 122610110881991) (lf 1144031961552912470) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249001689) (lf 972891875365814352) (lf 17249001689) (lf 17249001689))) (node (node (lf 10805797015) (lf 12482723845) (lf 7674692299359418548256) (lf 10805797015)) (node (lf 1564735) (lf 15033172020) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 1022425976594284558) (lf 15101321435) (lf 15101321435)) (node (lf 3514795) (lf 8560081960708442816524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3473723) (lf 1153003977911222292) (lf 581639)) (node (lf 1384489) (lf 963886877416013908) (lf 8560226090190170095654) (lf 1384489)) (node (lf 15638077641) (lf 102262098214970) (lf 15638077641) (lf 15638077641)) (node (lf 15638257893) (lf 1022425977802244128) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140973581) (lf 3408231) (lf 7969714098252183502870) (lf 1140973581)) (node (lf 131403519221927) (lf 11677319212) (lf 114361826410556) (lf 131403519221927)) (node (lf 1008921229187940496) (lf 17046683760) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129454063665) (lf 140754334122032) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410069) (lf 7516553223) (lf 8560081968405024210970) (lf 3825410069)) (node (lf 105015777091735) (lf 11677581358) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 137999715950628) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 15235530846) (lf 1007707) (lf 1007707))) (node (node (lf 12819030159) (lf 638981) (lf 8191291205416773091360) (lf 12819030159)) (node (lf 1144019321196298414) (lf 116555749425204) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1585320401457250336) (lf 1022420479438716948) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244303) (lf 8560226075896518934540) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646727) (lf 3293511) (lf 7231862348601457147924) (lf 1646727)) (node (lf 12416524453) (lf 1035945571099918422) (lf 8191201142220318539824) (lf 12416524453)) (node (lf 1679437) (lf 125358016593996) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 828752498033885220) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940557) (lf 3285391) (lf 6789194535126662774806) (lf 14026940557)) (node (lf 62125695688749) (lf 102259816349740) (lf 8560226103384309628990) (lf 62125695688749)) (node (lf 14430134467) (lf 116555749425230) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 1022425979681292348) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707979) (lf 116557158711348) (lf 6125057710773940551712) (lf 50031738707979)) (node (lf 31339772813353) (lf 95665028448302) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272277) (lf 1022408384273760268) (lf 15101272277) (lf 15101272277)) (node (lf 140754468946108) (lf 7674512144379207122956) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1297089471455625232) (lf 15033171973) (lf 7674638258362913259556) (lf 1297089471455625232)) (node (lf 55531042086981) (lf 1144039658134208564) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214162190496) (lf 1022407285433204758) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162395) (lf 6125039686479826386958) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 96766553096206) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 17046741118) (lf 1153030367264423972) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 8486421108292781178934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 720660609418657818) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476770955) (lf 3424599) (lf 7010609506107596963860) (lf 11476770955)) (node (lf 33538393350187) (lf 1035951066443415559) (lf 127555160834096) (lf 33538393350187)) (node (lf 52232238784583) (lf 138552693194836) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194605) (lf 855775195309785126) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 3416479) (lf 104463671476246) (lf 1220629)) (node (lf 12282388643) (lf 125351037091884) (lf 127556637229126) (lf 12282388643)) (node (lf 1761367) (lf 8486466160781729382484) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1044942872669610052) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094669) (lf 954863185486839862) (lf 7674638256163890004000) (lf 10403094669)) (node (lf 9224227824150620029098) (lf 963870381587218484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034767) (lf 1022399588314824718) (lf 53332690034767) (lf 53332690034767)) (node (lf 9408965512754617893054) (lf 6493992581253686394892) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 106501) (lf 3424565) (lf 114358739402766) (lf 106501)) (node (lf 100617059377319) (lf 119855693643854) (lf 8560118003799113007142) (lf 100617059377319)) (node (lf 7047028805) (lf 119859250413626) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 140747823931418) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13758505101) (lf 3375457) (lf 122055723565076) (lf 13758505101)) (node (lf 34637904994319) (lf 126452897808486) (lf 8560226100085774745656) (lf 34637904994319)) (node (lf 53331750412305) (lf 126458870415456) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735143) (lf 891809489886953520) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429659287) (lf 100064618266668) (lf 1153049058022850582) (lf 14429659287)) (node (lf 93091568025198314593222676) (lf 11677368366) (lf 127558247841886) (lf 93091568025198314593222676)) (node (lf 135804250415255) (lf 1144034160576168026) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577667257) (lf 999913473130086480) (lf 16577667257) (lf 16577667257))) (node (node (lf 10805764239) (lf 918836587491065914) (lf 7674701306558673305632) (lf 10805764239)) (node (lf 69823216672815) (lf 16912449588) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612375) (lf 1022435872199081998) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227913) (lf 101164465455116) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3244351) (lf 6125039689778361270292) (lf 1630343)) (node (lf 7046766631) (lf 1026937269984591879) (lf 17181229094) (lf 7046766631)) (node (lf 5167996995) (lf 9298122885732774887482) (lf 5167996995) (lf 5167996995)) (node (lf 15638241449) (lf 10738229280) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214731789) (lf 3178857) (lf 6493992586751244533782) (lf 2214731789)) (node (lf 96218744414351) (lf 112155286732844) (lf 118759872987196) (lf 96218744414351)) (node (lf 1008921229187940496) (lf 1026932871938031692) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974965) (lf 1022425979412856888) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 11677319175) (lf 8560145018799807512602) (lf 5973155865)) (node (lf 135802102669463) (lf 123156980039726) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 138003205611608) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056411) (lf 2097379) (lf 2056411) (lf 2056411))) (node (node (lf 855771900466610318) (lf 14227767301) (lf 122056528871456) (lf 855771900466610318)) (node (lf 97322144410151951708749891) (lf 117655261069364) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345490649) (lf 1022431474555158548) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178773) (lf 17181016076) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646725) (lf 3457357) (lf 6494001592850987663380) (lf 1646725)) (node (lf 15637881001) (lf 1135024762902249558) (lf 104465416306736) (lf 15637881001)) (node (lf 12248998395249496195084) (lf 139651667968076) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941707) (lf 1022421580024102948) (lf 1941707) (lf 1941707))) (node (node (lf 7674638256168252850316) (lf 3457393) (lf 96767089967126) (lf 7674638256168252850316)) (node (lf 62125695672337) (lf 639020) (lf 127556100358206) (lf 62125695672337)) (node (lf 8043744303020015894674) (lf 1144031961552699470) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 15235252284) (lf 1859795) (lf 1859795))) (node (node (lf 1270064576834265098) (lf 123154228576308) (lf 7231862355198526914592) (lf 1270064576834265098)) (node (lf 1405154423310975000) (lf 8043744282121173909550) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8265118743802991411352) (lf 855760901658624012) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 69826975227967) (lf 5903633720499123699724) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1335331) (lf 15301640197) (lf 6936804524210208047140) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 1144052852273938484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811043) (lf 828744801452490774) (lf 811043) (lf 811043)) (node (lf 3178785) (lf 7674566188674247294990) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 101164599672846) (lf 1597573)) (node (lf 1026913085091496068) (lf 954875280114745420) (lf 1153035864822644772) (lf 1026913085091496068)) (node (lf 963880284776317062) (lf 8265123229802647207990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 65427989127207) (lf 1022408385213284378) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13624270987) (lf 3211609) (lf 7674701299961603538964) (lf 13624270987)) (node (lf 33538393350181) (lf 123152819290119) (lf 7674692312553558081592) (lf 33538393350181)) (node (lf 43435743043599) (lf 125358687682646) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 1022431475763118118) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182981044251920580612) (lf 3539325) (lf 8560172038198548529174) (lf 10182981044251920580612)) (node (lf 837769598262853778) (lf 117655261069356) (lf 118761215164496) (lf 837769598262853778)) (node (lf 48934106488855) (lf 981902374027870294) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023607) (lf 972886377807675462) (lf 2023607) (lf 2023607))) (node (node (lf 12684894357) (lf 1008906378532012037) (lf 1153018272367902752) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 12482723892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701903) (lf 1022405085873045518) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249050849) (lf 8560027917512914272268) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1155205) (lf 3424567) (lf 127552879132686) (lf 1155205)) (node (lf 127005338427555) (lf 126452763508814) (lf 7674701309857208188966) (lf 127005338427555)) (node (lf 13490512069) (lf 12483166266) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 1022408385615937568) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961593089371192508422) (lf 3514795) (lf 7674539171474529533974) (lf 9961593089371192508422)) (node (lf 91277957943850287122169894) (lf 138547391594608) (lf 17181376568) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 126459138850916) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735087) (lf 936845487771353136) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429905047) (lf 360455) (lf 87971265249306) (lf 14429905047)) (node (lf 65425170178103) (lf 819750794927980590) (lf 65425170178103) (lf 65425170178103)) (node (lf 122609976533143) (lf 1135030259722092640) (lf 122609976533143) (lf 122609976533143)) (node (lf 15638143161) (lf 140752723771472) (lf 15638143161) (lf 15638143161))) (node (node (lf 14966595727) (lf 1008908580038639674) (lf 7674728328156437577760) (lf 14966595727)) (node (lf 140200551866551) (lf 112157702848564) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144037465621479638) (lf 140752723230734) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178765) (lf 8560136003903971360780) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335889) (lf 3490115) (lf 7231844334202947633172) (lf 335889)) (node (lf 3825606697) (lf 1144030862511161428) (lf 7674674293757002055728) (lf 3825606697)) (node (lf 6107521091) (lf 9371954898024021098554) (lf 6107521091) (lf 6107521091)) (node (lf 893003) (lf 1044923081460310048) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 3309929) (lf 7674584207470803320854) (lf 5436088337)) (node (lf 131404458745999) (lf 126450682724396) (lf 17181409340) (lf 131404458745999)) (node (lf 6107619411) (lf 8412670172889455689804) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 1022435875017654328) (lf 1007735) (lf 1007735))) (node (node (lf 10805780629) (lf 100064484048948) (lf 114359544709146) (lf 10805780629)) (node (lf 105015642742935) (lf 138550143057966) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691760790363645214744) (lf 1022395190134030348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14020088513050675347516) (lf 140753059471464) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999903581619536014) (lf 14362001413) (lf 1153049058693939232) (lf 999903581619536014)) (node (lf 13624729795) (lf 119854284357684) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 1022439171136667668) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293461) (lf 8559955861018387841038) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384601) (lf 3440975) (lf 7010555462912068419604) (lf 1384601)) (node (lf 3020251171) (lf 1008926172358901850) (lf 107763951239216) (lf 3020251171)) (node (lf 12249124497688531337228) (lf 15033172046) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958091) (lf 936838889090973732) (lf 1958091) (lf 1958091))) (node (node (lf 5570207763) (lf 3359091) (lf 7231952421693516349462) (lf 5570207763)) (node (lf 97318457376912) (lf 15033172012) (lf 1153030369411907652) (lf 97318457376912)) (node (lf 12544308436063486623812) (lf 1026943867054456910) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566565) (lf 1022431477373730878) (lf 8389566565) (lf 8389566565))) (node (node (lf 1794203) (lf 125351036878855) (lf 6494001599448057430048) (lf 1794203)) (node (lf 1531963) (lf 8265123225404600696878) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 1022431474018287628) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544365527102) (lf 82472767504396) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11208532131) (lf 15435874309) (lf 8560118002699601379364) (lf 11208532131)) (node (lf 117111747322053) (lf 12214452278) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859747) (lf 891795196235792406) (lf 1859747) (lf 1859747)) (node (lf 3293473) (lf 6789140487533087719438) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 6936723447322287325198) (lf 155655)) (node (lf 12013887651) (lf 1089648) (lf 7674701308757696561188) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 125356540198966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598382910851810972958756) (lf 10067140630) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1006739467) (lf 3342673) (lf 1153018271562596372) (lf 1006739467)) (node (lf 3959775243) (lf 119855693824090) (lf 8560181059691454447664) (lf 3959775243)) (node (lf 130305886822541) (lf 17046683726) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 15235055652) (lf 2056363) (lf 2056363))) (node (node (lf 14161191059) (lf 3539315) (lf 7305757412386998288406) (lf 14161191059)) (node (lf 11879645328) (lf 17046683692) (lf 122058944790596) (lf 11879645328)) (node (lf 117112149942421) (lf 1135032458745249870) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 891820485003231300) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698111123) (lf 139646432870407) (lf 8191102054232423186464) (lf 14698111123)) (node (lf 94905178115550791936065562) (lf 1008901981559586862) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967331868874) (lf 1022439170599796748) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304358887647) (lf 6493974566855176880140) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1204363) (lf 3178801) (lf 1153025967741452302) (lf 1204363)) (node (lf 56628540203047) (lf 1026932874152804428) (lf 6936768496512700645414) (lf 56628540203047)) (node (lf 1646665) (lf 9298167919530025418806) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 1022425977399590938) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217674763) (lf 3391835) (lf 8560172037099036901396) (lf 42334217674763)) (node (lf 90673421238059478307651596) (lf 1144037459110920199) (lf 107764488110136) (lf 90673421238059478307651596)) (node (lf 100949364644899552838074382) (lf 123159932829786) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 1044926379995193382) (lf 16980484301) (lf 16980484301))) (node (node (lf 954846693886673028) (lf 3473791) (lf 8191291199919214952470) (lf 954846693886673028)) (node (lf 33538930286613) (lf 1144037459110920236) (lf 127557308317776) (lf 33538930286613)) (node (lf 122610110882003) (lf 8486529212276024311894) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 1044959921408114758) (lf 16577781943) (lf 16577781943))) (node (node (lf 103364831690892) (lf 100064484524086) (lf 101165807632416) (lf 103364831690892)) (node (lf 68723570810925) (lf 14227767348) (lf 68723570810925) (lf 68723570810925)) (node (lf 12913288357932668993614) (lf 1022413881966198798) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3260675) (lf 7305703363693911605260) (lf 3260675) (lf 3260675)))) (node (node (node (lf 122887) (lf 3359035) (lf 6789077440436839301140) (lf 122887)) (node (lf 8486322021408760414342) (lf 139646903238734) (lf 1153030367398641702) (lf 8486322021408760414342)) (node (lf 14564270277) (lf 918836586081779770) (lf 14564270277) (lf 14564270277)) (node (lf 13282128667113555558440) (lf 882793494539173920) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11745222795) (lf 3506533) (lf 6936696430122569564182) (lf 11745222795)) (node (lf 97318524510351) (lf 1144052852273938439) (lf 7674737350748855124028) (lf 97318524510351)) (node (lf 123709085556937) (lf 138553901154406) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654017630382) (lf 16845766704) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3825410071) (lf 117656804573228) (lf 7231916395095520575514) (lf 3825410071)) (node (lf 101717107957927) (lf 102266258800686) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 137998105337868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753059381432) (lf 1044959922616074328) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 12819062927) (lf 13691297868) (lf 8560181050895361425440) (lf 12819062927)) (node (lf 140200551833775) (lf 138546787237940) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332287299617) (lf 1022408384810631188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326221) (lf 107761535320076) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187975) (lf 3162439) (lf 1153009475469443092) (lf 1187975)) (node (lf 12416524455) (lf 1026938371710943318) (lf 7231970450385677025328) (lf 12416524455)) (node (lf 14698504387) (lf 117661435084876) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 747687704741068836) (lf 811083) (lf 811083))) (node (node (lf 14026940559) (lf 3457387) (lf 7674593214670058078230) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 1008906378532012076) (lf 7969930293024530235454) (lf 8781505959783715618958)) (node (lf 14295916739) (lf 9298185946023162839116) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 1044936275599843384) (lf 811059) (lf 811059))) (node (node (lf 14564139161) (lf 1105972) (lf 127553684439066) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 981880382318821422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 738667311346778124) (lf 15101272279) (lf 15101272279)) (node (lf 141304224653501) (lf 6051198665889813790732) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 158336117121048) (lf 14630821978) (lf 6936768495413189017636) (lf 158336117121048)) (node (lf 55531042021443) (lf 1135030259721961524) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564909216) (lf 720658410395402262) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277079) (lf 82472901722126) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 1153012773601722382) (lf 548875)) (node (lf 55528894341157) (lf 16912523388) (lf 1153029267752779812) (lf 55528894341157)) (node (lf 47834058006599) (lf 139650191573046) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 1044959918186889238) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812062219) (lf 3473749) (lf 101165002326036) (lf 1812062219)) (node (lf 12550758563) (lf 1144034161046044762) (lf 1153035865627951152) (lf 12550758563)) (node (lf 1062963875027697804) (lf 125358553464916) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194661) (lf 1022413883576811558) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013756563) (lf 3219847) (lf 8191201127926667378710) (lf 12013756563)) (node (lf 3557187619) (lf 1135019264605519916) (lf 8560226107782356140102) (lf 3557187619)) (node (lf 972894631594852500) (lf 138546787516494) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800631) (lf 13154148420) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797013) (lf 12214919222) (lf 6936768493214165762080) (lf 10805797013)) (node (lf 105016045559963) (lf 9298194936729743179822) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956382669815962) (lf 140754333827084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106334) (lf 7674566187574735667212) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3309873) (lf 7674737325460087685134) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 116557158711374) (lf 1153018272770555942) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 12482887738) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 15234973722) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 8560226080294565445652) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 1135032459483644004) (lf 7969930289725995352120) (lf 26941189349391)) (node (lf 53331750412361) (lf 138553095848026) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523751535) (lf 828759095103651888) (lf 8523751535) (lf 8523751535))) (node (node (lf 84023517546404981246148614) (lf 9060614149) (lf 127553416003606) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 138546787516460) (lf 122060286967896) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 1008926170815397978) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249001657) (lf 1022435876628267088) (lf 17249001657) (lf 17249001657))) (node (node (lf 10805797007) (lf 12483338298) (lf 103364830920736) (lf 10805797007)) (node (lf 34638576148527) (lf 15301640244) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862871) (lf 936826794463068174) (lf 140202833862871) (lf 140202833862871)) (node (lf 3383707) (lf 1153018271025725452) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3506491) (lf 6493947549655459119124) (lf 1171591)) (node (lf 2751782949) (lf 963886877550231636) (lf 1153035864956862502) (lf 2751782949)) (node (lf 15638143177) (lf 1135009369000886330) (lf 15638143177) (lf 15638143177)) (node (lf 15638257865) (lf 1022431475360464928) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214731791) (lf 3424615) (lf 87970996813846) (lf 2214731791)) (node (lf 105015240155279) (lf 95665028186156) (lf 8191291220809935880252) (lf 105015240155279)) (node (lf 114912656949392) (lf 139654889193596) (lf 114912656949392) (lf 114912656949392)) (node (lf 13577312605488510992464) (lf 1022420481854636088) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893717) (lf 138547391594540) (lf 1153018271965249562) (lf 5972893717)) (node (lf 135802505339063) (lf 116559910174766) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 137999850168358) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 16846143582) (lf 1007675) (lf 1007675))) (node (node (lf 14966513807) (lf 1089614) (lf 8560226086891635212320) (lf 14966513807)) (node (lf 1597507) (lf 1144030862041055284) (lf 1597507) (lf 1597507)) (node (lf 12986944728738332016672) (lf 1022424877485293588) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260687) (lf 1153035863212032012) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187973) (lf 3342663) (lf 7674584206371291693076) (lf 1187973)) (node (lf 15637749925) (lf 117656670568534) (lf 8560136023695180660784) (lf 15637749925)) (node (lf 42336231399437) (lf 126457528238156) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 1022418281489170468) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 3375473) (lf 6936768487716607623190) (lf 11879587985)) (node (lf 62125695688745) (lf 102262098051116) (lf 1153035866567475262) (lf 62125695688745)) (node (lf 14430134419) (lf 981902372551442510) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 1022431477239513148) (lf 2023603) (lf 2023603))) (node (node (lf 1270046982567772170) (lf 117656670355508) (lf 6493992592248802672672) (lf 1270046982567772170)) (node (lf 11511025036863824265240) (lf 1135002771931119662) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564368585) (lf 792710506875322380) (lf 14564368585) (lf 14564368585)) (node (lf 139105000063164) (lf 81373255860236) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1319065) (lf 15033475168) (lf 96768029491236) (lf 1319065)) (node (lf 97926090784102505085681668) (lf 126451354222644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 747680008159674390) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 6493974567954688507918) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 8560081961807954444302) (lf 1138821)) (node (lf 125905424130211) (lf 17046683655) (lf 114360215797796) (lf 125905424130211)) (node (lf 98531217821732469624815622) (lf 9298077847537477845046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1044961022799544484) (lf 738675007928172570) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 13624254603) (lf 3473751) (lf 7674692292762348781588) (lf 13624254603)) (node (lf 26941055131661) (lf 1035951068658057312) (lf 17181311024) (lf 26941055131661)) (node (lf 44535523106831) (lf 139652204838996) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 891803992328814630) (lf 8389501029) (lf 8389501029))) (node (node (lf 46732801122323) (lf 3441021) (lf 1153025968278323222) (lf 46732801122323)) (node (lf 12282388627) (lf 7516831788) (lf 17181491270) (lf 12282388627)) (node (lf 52232775721031) (lf 963886876006727764) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089207) (lf 1044959921273897028) (lf 2089207) (lf 2089207))) (node (node (lf 12684845205) (lf 963870384741597238) (lf 96767761055776) (lf 12684845205)) (node (lf 9224227824150620029082) (lf 981884780365135924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 693632414584619022) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067261) (lf 7010501415318493364236) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 172037) (lf 3473717) (lf 8560226076996030562318) (lf 172037)) (node (lf 127005338443943) (lf 119855827861582) (lf 1153022670817132582) (lf 127005338443943)) (node (lf 5973352521) (lf 123157785346106) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 738678306463055904) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918813498284261508) (lf 3408225) (lf 127553281785876) (lf 918813498284261508)) (node (lf 25841409253391) (lf 1135033558995271782) (lf 1153035866164822072) (lf 25841409253391)) (node (lf 62127843434513) (lf 15033303136) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 1022425978875985968) (lf 7449927759) (lf 7449927759))) (node (node (lf 12282159251) (lf 102263641554988) (lf 6051252716781923729434) (lf 12282159251)) (node (lf 1499191) (lf 95662746533934) (lf 17181687902) (lf 1499191)) (node (lf 122609976631495) (lf 1026943867859796064) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248887001) (lf 1022439175163199568) (lf 17248887001) (lf 17248887001))) (node (node (lf 12819112087) (lf 102263641718842) (lf 104464342564896) (lf 12819112087)) (node (lf 1432213954964701230) (lf 17046683700) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14967070935) (lf 9530269710) (lf 14967070935) (lf 14967070935)) (node (lf 3260681) (lf 8560117989505461846028) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139271) (lf 3309887) (lf 6493974571253223391252) (lf 139271)) (node (lf 3288670245) (lf 1035944471454072916) (lf 1153043561538371622) (lf 3288670245)) (node (lf 6107537483) (lf 9298140900131284402234) (lf 6107537483) (lf 6107537483)) (node (lf 1049465172316979368) (lf 15235022880) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473613) (lf 3211625) (lf 6789140491931134230550) (lf 3288473613)) (node (lf 105015105904783) (lf 5234917420) (lf 8191327249606954909756) (lf 105015105904783)) (node (lf 1728595) (lf 1035940071326990412) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 936849884207251512) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 11678048302) (lf 7674728324857902694426) (lf 10268893333)) (node (lf 105015642841255) (lf 125356003328046) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691792317210438565960) (lf 2056291) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056379) (lf 2097403) (lf 2056379) (lf 2056379))) (node (node (lf 999887088542466190) (lf 14228168788) (lf 127554087092256) (lf 999887088542466190)) (node (lf 13356277955) (lf 1135024762163740724) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1022435872601735188) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195157) (lf 5903624714399380570126) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253521) (lf 3490125) (lf 6936723450620822208532) (lf 1253521)) (node (lf 8560118009301034123428) (lf 1144031962022789206) (lf 1153025970023153712) (lf 8560118009301034123428)) (node (lf 100344827885064449117683724) (lf 14227767374) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941675) (lf 1022424878559035428) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3482023) (lf 8560081966206000955414) (lf 1204243)) (node (lf 11215841098488869093392) (lf 14227767340) (lf 17181425726) (lf 11215841098488869093392)) (node (lf 1744981) (lf 119854284357710) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 1044959920737026108) (lf 1859763) (lf 1859763))) (node (node (lf 1269907) (lf 123151745187847) (lf 7674584212968361459744) (lf 1269907)) (node (lf 12416639145) (lf 8265105211006091182126) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 882782499422896140) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 6493929530858903093260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2617548835) (lf 15301910628) (lf 7231952429390097743908) (lf 2617548835)) (node (lf 117111747289283) (lf 102266795671606) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876195) (lf 1022418280549646358) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 87970459942926) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 8560117990604973473806) (lf 1138823)) (node (lf 125355399856260) (lf 963882479369502796) (lf 122056797306916) (lf 125355399856260)) (node (lf 1035937878814244998) (lf 8486484158687564480566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273252903) (lf 792718203456716826) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3227993) (lf 104463537258516) (lf 11476885643)) (node (lf 26941055082509) (lf 123154362925152) (lf 8560136028093227171896) (lf 26941055082509)) (node (lf 52232104501263) (lf 126458199326806) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 972868785621631014) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182981059645083369476) (lf 3359103) (lf 7674737329858134196246) (lf 10182981059645083369476)) (node (lf 31339638579221) (lf 1144031961552699436) (lf 8191327260602071187536) (lf 31339638579221)) (node (lf 52232641372183) (lf 9371927891819419615318) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 1022435875957178438) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684894349) (lf 1008906381015384118) (lf 6936804522011184791584) (lf 12684894349)) (node (lf 1548349) (lf 102259816349748) (lf 1548349) (lf 1548349)) (node (lf 52232909938767) (lf 738668410858405902) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304291885280) (lf 7674593209172499939340) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1220741) (lf 3178809) (lf 17181032462) (lf 1220741)) (node (lf 127005875298467) (lf 126452897726542) (lf 104464745218086) (lf 127005875298467)) (node (lf 14027399367) (lf 138550948364346) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 792721501991600160) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723237347941498886) (lf 3375461) (lf 6051252714582900473878) (lf 81605370723237347941498886)) (node (lf 91277957880799342247591950) (lf 138547525812336) (lf 7674701321951836094524) (lf 91277957880799342247591950)) (node (lf 62128917192777) (lf 15301738596) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 972874283179769904) (lf 7449731119) (lf 7449731119))) (node (node (lf 7896026202252887867526) (lf 1105964) (lf 8560009910810986151962) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 7896026214343152943150) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1144037459111051360) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999036632) (lf 14496325720) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 14966841505) (lf 1008908580172857402) (lf 107762877497376) (lf 14966841505)) (node (lf 12819325103) (lf 1144026463994478644) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 140754333843470) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 7674701295563557027852) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598033) (lf 3178821) (lf 7305631310497920057364) (lf 598033)) (node (lf 7046832169) (lf 981902375437156438) (lf 101166881374256) (lf 7046832169)) (node (lf 6107521035) (lf 1144016568390123578) (lf 6107521035) (lf 6107521035)) (node (lf 892971) (lf 1044959918857977888) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 3342697) (lf 90170020102166) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 7516618796) (lf 7674728344649111994430) (lf 7010555477762724118670)) (node (lf 6107586627) (lf 8486466156383682871372) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 12348842040) (lf 974947) (lf 974947))) (node (node (lf 12416393365) (lf 100064618266676) (lf 8191291202118238208026) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 139649654702126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438467608) (lf 675616916563476492) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711436586065756220) (lf 5903597691702104670220) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 999903581216882830) (lf 14362386518) (lf 6936723459416915230756) (lf 999903581216882830)) (node (lf 14161600707) (lf 1135026961187029044) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441441) (lf 1044959918052671508) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326229) (lf 5903633721598635327502) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646745) (lf 3457359) (lf 7231916391796985692180) (lf 1646745)) (node (lf 3959791659) (lf 1026940570734198874) (lf 8560172052492199690288) (lf 3959791659)) (node (lf 114912724082885) (lf 15301640270) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958059) (lf 1022431475628900388) (lf 1958059) (lf 1958059))) (node (node (lf 1812127763) (lf 3391859) (lf 7674674279463350894614) (lf 1812127763)) (node (lf 11879694504) (lf 15301640236) (lf 7969930296323065118788) (lf 11879694504)) (node (lf 12544308436063486623764) (lf 1035951066443415630) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566549) (lf 972881979761164350) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627475) (lf 126452897726516) (lf 6789149504627947126816) (lf 12550627475)) (node (lf 34638710399003) (lf 8486484154289517969454) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388194831515674) (lf 972854491970469900) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 115457101795695841518534718) (lf 8559964867118130970636) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11476967587) (lf 15436128358) (lf 7010609514903689986084) (lf 11476967587)) (node (lf 125907840344261) (lf 116560447045686) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1022425977131155478) (lf 1876069) (lf 1876069)) (node (lf 3326241) (lf 7231862345302922264590) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p37800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52b60b280ef010552ae225873e95031efc48787e294ff2a0453f8082a953234441b483b909220ea3dbc7b7023a23b43ed53c78ac22ace03293c71141220e3da890911052026484880895632ac45598082a94f039c04154a582ce020a1c2c27f074a0e12a51d34d0dfe19743ad476f8ea21dbaa50c4eb07be1072a43c7550b16162433e9486a93f0f7c1eb850aa93b064c8db543186360c64a0c48af8ea61b14a18485190a2216c457549b8ea61c7c3608790a9331d3c1d888baa92f17349bfd37f11491da63aa8768a92b1d443b4489592162252a49c4e50b0d524635884ad0cda238c2504881917a2202a47c6af0b421c34a14548d81e6020a9f1c85b10a1234647b88d0a7bf19b49f1884c923f1d3c1d893de8ef3247c423874b0ef21b8c1c0548ba7062442a44c6d105d60b82a43c6ed0f295216339866f07924cfaa41c4dd0b2615e2a40c915116d21e64908878a7d317c49f4547f8e161ad43bb547d8d021bd42c6547b88221892a3cc449010551de23184e50b1950763ab934707364d2418c831b283951d63fa87ed921a1fb2a39c7fb28e34f1c03253478eae1a241478291268d51be3fc884192122102471c8e3122a21ea422c8b3108951b626e8522a8d7158ca2854698266020aa33c6af0eed239e473866ca8cb1c843c7541b8eae1be418c831b2836163aa30c75728c21622a31c7570306162c2c4868928c31be41ce47ab8f56244aa2fc4ad0da5517618993f2a7ff1d3422b869d27fd516e145868aa8b3506434554578eae0a2c1e086c50f2a1bbc1ce545588021222a29c17b288951462718544a89f2484452477d8e961df2a26c8b70b99512e35d877ca6e31d5c9b848bb8e1e1dea3d6c7ad11755126357870f0eed4f863ab831327c1511e2a78522a88b1d5c18983bb072d50ce34f94330eed510e27384e900650c0e3ab83c30f290bfe181807905fd50463ab818d28215106394813d06d150fe47786d28a9308c417445438a921bb42a1543d8d7a1d2c38783b50ef150ee3a5875b28734fc4a1bc74b0e161ad43bc46298be218a2a1ac5630bc91d9634e86ff0ec950ce9f88760a8630f043c8542f878e1e42a16c26904c6184aa15c5f90bfa0912a14d3510eed238623c93d710e21b943d7c7af11c219b2a13c66d1222248447048ad8f5a22b2a00c7572801509634e94238b461d2ca10875b12221ebc452891f26d150862d1845b0d761d2c36a86d90eee13442bc541f922a229aa0ec4692837119c019541988ca118401954178eee134626888a6a82b4fb449254138bf617f4019541189d616dc2c7540f8e1a16943bb540d923221d647b8874a8171d9c34554098da2501e489891511e150169a588eea807115c3a593fea8030ea43b753ff92461eac453891f0f5e24443ad86d90af14ff635793fb8e961de29fcc5f70d46184a9fbc2050626092a9fac28b05c94fce394813d06c54fc69e8891ea7df1be42a5482390464fb648588cea7d70a0c15e534fa69e19b29f4c4110c51225e46888f7112d4f9e0758304a7cb19b445593e391ee239a9f0c3bb07294f7e1888380a7bb197c33586d3055e12929edc4d90a414f6627587290b6e04f42a547778e961dda9ebc57908f24f56452892110e14f4e45293d192422442412c8f710494f3e12186c3048d4f360808126a797014c12186c3272d4f261b9806510864f1e47687b6a78b0c5c37d810d06c54f0e1eb841e84370104131821aa7830d341bd53bf80a609941648242a77b1f5c9ddc90f0fed05d6275858882e705d40058172a77303540f153b7820e041437d4007800a001c0b753438e4e4d0a9dac43f099d4ece37786f90a814ec6293852f0df54ebe9d7918d04c2466a9d7c25d04be46a29d6c03f02be020a9d5c5f90c5e1a2a10dc1fd04354e8e02a93a2a75317dc2fd8404a73f4e7c8e08431239d46ee8dd842b085246f28ddd1c3086246ea9d3c6a50cad4e969d291c7085247029d2c42f086a46ea9d1c3dd08394e861018292a73f10e421a91bca73b4d04211843d087e122282dc05304ce020a29dc1950332416a29bc53b0a6e1bea9cdc43f09a547768ee86cd23a14e668cc878b2339201e4878806a72b014c9ca539784c6014c0fe8246a72b091c00d808290cf24344335393898e020a9c8c1f30b66179a9c7c7af0ec724443b1538d889a020a9c5c9011216212a9c4c0770ae94e1e43b866d0f5a23a20c5c4d90a9e14820c3c187031600ca9c2c4eb0eaa163c233841ea707248442343898e960c44387838926b61de29c0d3630b914dfe49088b489a31eac49144cb899601ec268537d827a077a9bdc4ab08a611e29a2d3450b1d4d5e2f787050d364d5a9bcc13d0a894dde0ec82cf03ad4dd62a785c8a6e717dc3085371873219dc3b7536f8fca24243e6536d8e521bea9b5c75508c616329b4c74b0d76116c3bb86e10af14d9e3a886a70edd4d96223873ea6c74d2c45a53618bee100430c535f8e021a7c1d3875ca6bb1d2c3bd877d0daa19643ae535b9246212648a8848a6b30c341c05357841e18229aac74b114a229c3d787ab1222248c3ad86590eed4d4e3a586bd04f61de49a8c66d12464d3e48a88e2a69b1d3426d8578a697248448f53498b1a1be41cd53478b1a4d1627884f300654d0e2fc86c3048218da9a0c3dd08494cfe3918794a67b1664229841109414cee03b807d060d) (ReplayFast.packedGroup 6 0xfca057c035015d02ae01a80aa815b00d405640b1806a02c2097c049025d04b6024812c82630124098412b809204aa05dc047017502fe02380be817b011c05e40c1808e0302115c04b045508b6025822c8453012c1144121806e04821fac03b07e908be025822e823f00dc08f411d806e047220ac04d0829105e026841688270134209477b8e961dea313c5f10c4d206e48a881a9117245444548c1922a2302401c92110051ee649087b891972484465401591da005240ac8ed1029202e476880a8f8723b43e148bd91da236a416c8ed10591f3e47687ce910b23b4442486b91da21aa3d2c9090f49218648488d890b7242443048139212204a3f2c9090fc91f6648487d883f7216c0fd483990b620e2410c85b10410f5645e83d4913322f444c4891917a224243bc8bd10ed237e47b88e6918723dc47a4835921620d2446c90b1119219648588c290b3216443248dd90b2237a451c8591145221e42c888690df216443748b39166237242bc8b310ad20be459882e902f22cc40b480d916620323d1c90f0f451e8648687a0916324344584853921a214a407c90d101d1ba648386e891cb2414374485d92061ba2401c8fd0dd119b6475866c900323a433647bb91ca19b21eac85d07a907ee40181fa8f7320040fd40658f7601923d9c7b900c91ec63d980648f4f1ec403240158f4e00523d4c7a900291e963d280148f471e8c00a553f92561dfa453c923122a229c2c0544b8e96512a1c0c74f07010e0e3a78382870f1d3c1c3475b8e921d6a3b0c7490ec11dfe3a5877e8afb1d342be45818e9a16022bcc74d0af115ee3a6857a8aff1d342bf46058bde1812303c5ef0c0d18262f78608aa4f0154a9354a180aa5282a32c75328c94fde02993f6a797098c9e553cf80a64f3aa16c5f728594f3601f93cca78701549e1540f8d76503a0bac75502e9090e0298242848b014c122424780a6091a125c0530495108602a8420884b0154212441f80aa107a20ec0550839108e02a8422a68301549a047938ea61e4a3c8c7530f211e3e3a9878e8f2b1d4c3ca533f8ea64cfa124c0530491162e3aa858a8b131d542c4439d8eae0e722c7c7550b1d161e3aa85868b1b1d542c654938eaa524a3b6c7510ed908262fe820887c717ec1f140c9809e032231bc5f90c6d04fe028813e816f00f405b4127807e049a309c5f70c25185e2fb86168c6b17e431a46338bf218ca318c5f90c610866020821884430104110421d8082087210fc041043d101602184048807010c201440980861022203c043080d102e021840a872b1d5c1ca43978eae0e5a1ccc75707310e6e3ab839aa6bf1d249af46158bee185230cc5f70c311dae3a8876aaa471d24a9154778eaa51daa86c0412a1951f63aa947ca857014ca1553a980864ea2471c8e30cd91e863d08014aa77037ca9d553d81b6037c8d1553b8856220aa9cc06502361f5c3d9553799962d741768b04aa6b10842fd83df0df554ce37d81132a5d54c63418291051e1bec277c4ed09de00caa97c6832a5d53160a7803b298954be34080a3282554b61b081d106c954ae9139259067e43baa94c1ab034a024c05b552787ba107aa92c6eb0e7d548e3a6874f18ad54862fb86130e8209b4a8a551f8d36083c152551d86260eeca204d418bde17c46a0551b88a612ac25253798ae21d0a920c5b126f1409e81382b3248154461bc9510a6cb4cd490f8601260d18469b28610aa331c6c2b28742aa2f1bbca8ac73f0e82059c1bd551389ca1beaa88c3770105543e66384111945543603580230439542e028805306d154262b7873e82671c741bc813306c5211e3a48846aa0f4d2c45f54818be21ae43899506922752044895507844e189a3bcc7490ef154160a693c8aa0700fc02194fc904714ac3a142bd90460af2a80c5ef117e20cc302832f0c720dac3a047638dfa1a5c3a48762a3eb1bf434b875d8e921d72457c717115d477e8fa90d9067e477aa7fc837103f23dc40f54fd8ada144aa7dc45b26991d7e3a4875ea6b30a0c9ac53d189ba16842bd47798eba4f443bc487f91ee21fa9c7c5a10eed211e9c78846a9f312444e354398e9250e43ae54c589f65312a7bc31d0df553d63a78283075e0e02a79c32f118b231447b8836a9e3230c485881ca9df209442649019216135c480538ba7161ba2a76c24f1d5152f6a5e8064a9d70b1c167839ca9d30194a5e80b0a9cf01bc03982fca9cb139428848a5914a248445a85c8a9c74f5423948cf919e242c43e54e186260d82a6fc5650a81537647b88c4a9b715b428754d98d6a18923dac9090f6a0192a6bc88703ca21643ff4883898a220c03254d59186242c48b54d382b2020aa68c2c90489533e296853303b91f8648687e0a99b234445548ff922a23fc37454cba9922bac1d18ad2a9930e941d38b9c8f6f1edc03254c783ca52cea5987e492b30acc28e8958a98b530c08e889d0faf243c3eb54c388661582a5ed4b10f6534963fc81ec9a3f03e40964cf59a3e164c2ca859719e9347ea5e8d050b3e349267dcd1f0b3233ea677c59b0b3a33baa60ccbb297f329ca5ec5a119354eee17c8373108220aa3dfd3bb0f7d52ee66783b316b920f6485883ca9731c14a5bc90b12032404374489f9212227aa5ac7f50f9324343e454b392121fe244bc7110a42225c31254b1921e1efaa57c33f2791)) (q (ReplayFast.packedGroup 6 0x21643ef4b6596ca164c2cc8b6696cb2dd42ca8b64ad6b0204b59c07909a550263489408ad6310bc3da56af81e6134cb56c08106094fbe394813d27de5102b55c7270d860904319436784b200e4024814728e10d7e1b386ef06bd5aa64228370ad4f1c6437d56a58a061bea528ca2f0b462942b51c051009e0772b33c0e12ccd043e08786faad4303e408e569f8fba21141ba569d84020872b4dc33704595a663528612ad2f14ccaca569586aa0d2437d480d84261f1640687c4ad2720243e080aaad2303ec08e568f8a7a1072b46c7e32d171f5c08e5689801602b2b43c80d0fb95a16407822cad070cfc0fb822cacff021cb3f5681a9621f2ab24c11b2c9204b2b3fc0bd0f9652c4056567d8fda1ef2b3dc6f70dd60d92b3cc6df0dce59de9fd9675a6b60e02b39c26b04395026a04875aace31c741b0566f8f9a1f940965479808651e2b36c60d081559aea658bb52cd32c141d08c3eaccf024405b566589d61512b31d4d50c051b8e3718380acc303fc095565f81a2033c8ca565d811e02f2b2dc0dd01a63fba836c037007600e4836422f84a208bab2cc4371e71595e78f8ea10c3e3d1a325c7b31166192ab2ac4ef0a8950be21e942eaca707dc10856518efa4d8c2e6564f8eae0c4c9b65631862658c2b26c4d909fd592e08d96498fae1f8ab23c6bd0efd0cc641a8330ac8b21e42395643861657b2b20c4ab19c158fe1948f88ac7b0c4c1b1487990f221c2b1dc25b28e1589618983bd2c465892b1cc39707321bbc33f8790ac6f0c4c1de8396ac131a64b0456358f861f6ab19c077060958c61dc962f85160e72b16c45708f558aea38962a97cb2f9469b820f164558ae450855cac5309041b456278dc2198c2bc4c47989a12ac62356258e460ef43c856238cfe0e72b10c3130df5587e2a695a8ac3b09e41cd561b841e1c1430256198dc61dfab0bc3a311f9585637f875e920b1c8c3628904ac270c541225611aa8231c2b07c20f065d57c634e95f096531a5c34f8b28ac1b15b439f560b8d8a0f043ca560987da1822b03c75b27e21deab02c7250df5580e3529372ac03199c2bc488b9116224aaffc7170f2557f60488032abf71a7c3ad55f98e3218da5c6c6bd171957de3809546abeb0c2c38095ecabe71a74ab355f18d3e2c32af7c7250c6557b62f88713296d50ce35f9432abd70a441cc55e98cb61d6aaf3c8031221579606e9473a8e6078aaf1c7b50f99511e26c9446abc3099c12455df8c72184aaeec6610eed576e271850cabb30fdc28555d780ee1352aeac7d70f61574e3528406aba31bfcaa393d32699573e32e875aa83b060ca0e55cd84fe0c341c355cb89b213f2ae4c6ff0a9e1d7c48985caab8f22b4494877aab8b248c3d5875aab871a5c37e875aa6e30ea49b855c1851e56fe1489442ab7b136cad555bb88c6161aad2c7192b4956e637f870d0a9e56bc2e555b78c9a5512adac3db080556ce38f86c10f1d4d569aa85790cba198c3ad93f10eed56c638394b6ab571bfcaaf93550af2248cad555af916e22d43d5934b2b5b1d6c32c8776ab57198c3bb55a98c721cfaad3c639081a18c2ad2c64d2b2f18c431a866f0d8650b4acb8242ab47139428555a1a7e21d72acfc6c30c6156761008218ab37224448d55998d521a2aacbc1fd0c250e0e1d18382ab2b0f5c20e5593aa8e12aca80d50112350e0e3ae948b0705564634c854f0e0613641f684fd08e6223e43a888eab1f1b0438f8441089e18c2ac6c4e30a15562e202850aab1309a4121558782be0deaac2c2050485560ea0f8578ab031bfcaa3557f87de2164032557d8882110c39f46118ca618421ffc6a507fe4dcaabdc8ff124555e645688e4aaef1a8c9b9548f87da523aabac2750cad55ce33f8398aae309c41bd556f85ca0b9c14482468a43148444a88a8aadb09543da556b85160e52ab4c20f27ad51ee34c947aa91f523c9a652f19246507c9a65117a22e14749785567a7a61d72ab2c69f0eb9558e27295618802142aaafd41f0f564d12aaec3ed0a9e136438184fcaab71f843d355598802555e27185630a1551563529454aaab19d4a4a55538d8a554638b878eaa9f15b43a3554d88ae23a29bfd37f0b95552e301954989fa224446355478d3a1d6aaa2c6a508024dca485c4ab1215550e3519494aa831a74a74953ba7a61d6aa89c87f115554063d685c8a9d71a9ca4a54e989ba536622b8578a9a309ac11054a384e6195aa48c45b0af1523e27e888d1151520e2758586a8f70fb4301487d90fa2254290543384f6237aa17c3d70841500e9a788cca7bb05449e4534d88ae4d329ebc7052a0123863a688e0a7a30134a9d53c1806a53a29cec74b291d4e162299490a6d31afc9ee53598e9a4f5a9a4c7492865225e2f88896a68b1d24a51533d8eaa4d12308c5f70c214906388947a9a3f1a44a01492180aa4e7248ac0552709243e3ab9348921b168c9b4438987620e22485c6b726792426394924090471bb441149078eaa544a482c753285d240e3ab94ea91fb1d3c9ac48f78092347a47ac5f129b123b602994d091d71d2c9e843858e9e0e12474c74d2905239e0ac93c08a930a242a448bb8e9622ea29dc1910a75236e136837a91b303ac18346038bde180a08dc037023518962f88624842700e4109421580720852108c03904210fc601d83f087df00ec1f743f38076) (q (ReplayFast.packedGroup 6 0xd3aa63c145298e04b2c16c27501055efe272858c8fd3051c130812b06e621143f4568d82865a34bdf582b86a260a6133837ab04f0334238849b2cfd609604380cd0179608e0f1946fa8de0dcac10c7d70fee078ac0fc44108390d3e07c97dc868b0d3c1a286fab03b1c8c3c9581b89ca1622b58c04d2d616066100831cb02f005c00f8082b02b01dc03c834506f5604e0249472b023112cc07c0f1099960361ec8404b01701341e8957ead23052cb484097812a025c34558098896056c2988574b00f18342025805893602f2c01c0dd01a63fc2c00c2bb01755ffe131976caffb1fe40f157fb892e02f23dbc0370f6d5fe601b814f086e1edabfbc44b0bb61352bfac3db08115fce16382d30d155fc628e812cafdf03ec194811aafdb5aa43d957eb809610bc30f87b3102e08b2bf4c03104395f9e211842500f65f9601580c8a71301ec9c457e384ea09b430957e189c6159428757df81360b1c06457dd83ca4ef408e5595887a56529c6c0f327195f6e04780ba9183230446657c1996618ec65a574789b65d1aa57c151295d5ede027806705d20c12772c3b118093b5602881091d9f05e4a094e6faf8239bc767832b1b953ac674781e11d623ba476c8ed51dca1b342e297b6afb3033c6d857d78d9a393abeacdc3029e394a5e1c61f17855f4e0a197bf81f204aa78bc8c311553c2e7858f1708623ce2a76d7bf29da3a326ebc1530296375abe8c7db02395f3e4218374af9b0354be5c08901555f262fb85fd2ce55f1e06f80d11b615f160de82e8af870cac5e557c1af8237341928dc4af830c9c1948e70af7f096c12a8e689e1710e421a8f0a9bbb37743d84d7d81aa03746be4ddd8fae04826e7c0370076373a6e4cdc91bb95ef602580471b495eee04880c89d1f3a3c76482511d513a3e12f82551d1d5e462209790af731f9c09657b7892a00dc2fc97b71c7a3a3c0a593d09b9317e46ef8dd51b92371c3668dd12f6f125430f8d08af6b03eca6257b391be21341c357b19e665ebe3668ec4af5b2e9c5d783ed17455eae3e480baaf53035404480ab2f4f1efc0f257a5ad961fd2bc2c5f70bfa5e12bd1d3831065388e7118e1906523702724c6011c915e860a2812caf3f01340248dfeaf3b1bac37a85f90bf6107c2a3579b9cae5e6679985c71e815e5e2fb85fd04de0872aa5c69907da552a78ccf1909f63d22bcace4909f6394a2bdc59309ba15eabc9c8b30f655e462fc85fb0a5a1082bc7d4b101555e3637586f707920d8abc5ce8d1bbe0ca47745789888a101a42cc06510b20fd2b69c44501da5b4a54ec5f70bf201b40358656952717dc2fc8a97152618ec54f4a958bee17e45488a950c762a72bc3c0ed099952ae37594aaaafb1bacabe578584da08727a1c7050c020cba705cf251e861474705578384ea0deabc0c5f70bf25dfe03f807d0cad5df6226977b81e6134a559cab30ab15de621683d109f6105c2ae886b11415dde102831caeeb056c299813eaee70f5c203453f84d21d1a29cc5390a7e1beabb8c1eb0fee1f5c08d576f84ce091a9e6c157279925964b2893d041e27e2bb6c1fd04315dae15d9226872b0c641478394aed318dcac48630aecf18641379372aecb12ec2598b60aec71cbc37d576180a2013c0ef575fa8365d6abaec4630b155d6e0c6933d0739506e37c941aa67b1a24147829126795d6626e8580aeaf0ef499f572187da5c82ad5c4db0b4656aabaac70f27f55d4e1368220aea300b410e55f38e1a13749aa54e9abe653a2ba7d5a10eed5d3626e974aa48317c492045858df216149a3839cae971d6cba4d3d329215d1e4529490ae8b16d43ca57438f2e53aaba0c43f08455cfe4658910ae7b246446186cea837163c234941aa71f1c349c7573b8f561d72692c7b51a495ce638e9620ae6f114c25057358c721b3ab99d411031a1a241ce57318966116c25056218eae5882b97d34b28fd5cb69f1892b27f55cae06b82f7015652c44145729a7f619941c057278e4a18c2b92c8df10b95c8ea6e88aaae43180c239971f90ee231ab8ec5ab0f1d5c6e1378220ae33112420557178dda139c39f844908095c563268744ae271044a0785a5124e21fc2505711a9225c3e456891b0ec15c36357869309761b3ab85c27f07015c2631c82eb0da15c1e0fe8242ab7f1be4b6e95bf07355c161f28490ae07230447848fb904223eab80c6a5091212449b980ed0caa194c04156ff8c76180ab7ec6ed0e895bee38083a30eb95be6a028776adef060ca3b56f589761722b79c4010a215bc60c196ef89d64daab76d4050d9d5bae37f875aab0b1944ac28636add30f2409f47318e621beab73c3290421043609f810b821a042c37d56e590de1f4ab71c6c305c15b86b6587a6abf319bc33e848c892757e432b448b892619d424554d781ba535c26156df862a0deab6ec319051e0e6ab6dc11b2db30dbcb6bc8450fb91f7e21483d1023a1f7c1f756d58c3e08aab69c48509995b4606e8d24ad9f001405656cd8682187c11656cb8fc204aab64c03501b21e9a305c60b09061012315c62b083d5b1e33b8689091d5b16221862d083d1fae43787eaad871b043ca56c187de21643e354ab889a52aab5fc0ed09a558ce03e9632802304ac0088228ad7b0c1413882730e8d5aee27296b982fa1622b5bc4430845524e231949296eb19bc33e848e8fbf) (ReplayFast.packedGroup 6 0x792c27c08901aa613ab25d64b025564f607d811aaee303ec0a59770b2774ef40f25939806e00ec28057578d4a1852b11c313077a588cbab48cb91961b42c86c5f132191ea640b87a8a9ef00bc01894f6b26f0a341448032b26b12b4c3a593387da1c0c2f784570d26537443a88df28f61b242395931847662d2c97c3c52c5164b64689240818b031407a546983b607640629468b2575c7cb1648e589fa2244472592982fa16b42c459278d6e1ebac92c5b1027a0762c91c03107f26312c90c31700655106bff83152881647e3938634b2331ac4c8c591d880e122ac8dc0dd01aa4a242428faab23312b43675703ae061b3ac8bc5ad322b05f4bae59138b5a5d72c49d89331e964460f985ad02fa07640ed93cd321f599c0d1590d8e2252dac85c6c10e3e18cac84c44708055b463da96d0878f1b141e3933e898f131c2034ce78d261a3c673590788a611eac82c0eb016d640e35088deb20309c417e545f8d62517ac7fc3c105160e62c7ec5890b161be4344839ab1f70e7433f86890f2a1bb42c758f98902121c345562f878258bac78c70307da63c4c7ac4db31e963de38d8544b1eb115c2bf58f3900622fac78d7230c1163be337867d091163b62238406b0d761ac1cd58eb8d661b42c74c64d2ad71c6431943b9877255aac73c64d2b4a63963098617087a0f5c3528402b1c7058409358e180aa106c01958df84ce0912c6ec67d0b1d636e10d82e105d2636613598c89197232c47758d784825b8ab14c7272c516356361823d04125c6c31958d389b615fac68c0f3060d5186a3086890b1534d66888d35319f167c69658cda85a0912c65c17b073163260728306b18f05ecc5f575f831a16b4baf58c58c325d9c10c58c382f658c2c60d291210613ec93e58bf86260eec1ce58bd85160efc1ce5583a71e13742d09583124562ee3d788eeb17353744618605053a1b42b84c6c305c25c243194443ad564d0c22194a127461632c5bc6970dfa1812c5ac5ad31674e4c0c385890b1613cca40c469006508fe11f8208a72713c42338586857b13249c94227844e0af4a4057b38e9e5ecac58c27b2a3d522636196ab048218e4a4458afa68660ecb5558ad874e09ec176935f2a3e62ae410891cab4356849fd58a9adf6522cb0b54818c765202b85c30d07425c2a470c45711c14d463a59350ab8b1a44ae258998d226262b45c14f2d15602e214980aad97051cb6557eb84aa5faabdbc06b2f6d5a9e2fc96a6afbb052cbee57178a065c5ab88c5952e215b6e0a696daab0b1bbcac255318eae54c2a9ac0552a694e163499384a6b3115c9ac572d8e1e5cb2ae5c6ff2b95531e07f94c6aef3053cbbc56cd84aa5b32b89c6bb2e2559e63309678a91f1c0ca47589b8622626aa1bc6c1286d5d56357975486ab05641aa456188761582c3fc14d30fd5fbe0a697eeaff7034cbfd580581a66012bf8c1492fe1629e0a5811cacff0334b3f56d584aa5b52b73c2592dcd1ee62fa87b883f717d40fd43d58be60f52c47c71f311d62960759698b10709bcc41460b889a182ac04c5d33011601e2249806b08709a4c2158118bba6042b29c24f2ca5628e0af81268c57110c31552418d6e4902b47c43f2d1d597e069965eacb7037cb2d55f18d2257c2594c691165123de0a188f691eb1c2c47a48ed84ca23b2bd5c27111b1209e06882f92f56209ac50c79d29d55c1e1319706afbf0394bef589f808e40fabb9c43d2ee55eee07097baad871c7cb61589d887e549a9e5c1fd27954f0e21e93c2ae5b0ec4b96891eb13709fc1d88380a86f1c7cbb453518be24d44a1b55c5ab8a5d52c4cd5a12ea9625e9f1891d0ebd07be0f881ef010562562d1857cb12721441c3589189a21dfa32cc6590cbe59dac47c5bb2d85529613894a4b11b101401580b6ad3309ac18353bf86964efa2adc4032d32101a2abc55700c6156a45ec8bd11410d561aa871b027d622e28386fab1131c9431a58878e3218c205fc00f017d62162b38542acdb1124b3658838c1a0872c40c1550f6915860aa8560801300ec42d87b500120fba3dfc7bf277161fe1948120b0fb0accbed482d905a1feac2bc0e701914e360769856814309cc9c6409f8142027c345587b8d3a115c239483b86220d0c41d8380b0f31b141e58790b0ef06040bfc17f282561d62298472b0e7501c36958718bf617e437a86eb0a821b7621f841e85cf1f243f080bd001604aa16fc2e70cfe0b7a336c6df0dba19b2c37c64d2d5561b6351876eb0d719dc3b7586992561df2ae9d5d3091d619e48c94dd0c1155ae189956ab0cb17ec2fb8406adff1a3cb7f586389d616d42c3575b8df21614bad58618d225bea1c4c2830711225e208863b112d617e2238488a90716dca41585d8b721e4ab46c0f92d195a860a196a0b0b751c4450855eb0b352c4c185857890a02dab65c3712d9620fa088c601175d043e088810eb0ab021cc2a53618d4a4d82c2ac0cd0159614e0fb8228b0a300ec2189470b09f5e9c056584d8882020abfdc08f2ff5612e0a29812b093499419d9258abc7578cb2e5847886a51cac22c72d02151fae1948374825f04bc3f58416ad171574b45889cb08718b41235841887e1072c1fc449080d60f62218420b077110c20e57a5af4a078ac1cd821023560de1eb843d080560d62238574b067036423880acb0630224056582f8296)))) (q (q (ReplayFast.packedGroup 6 0x680448b5a8b89ba167ca4858b7b16e5354ae15a8987ca04542885a8791862132a74c59f29d16a1607c87b6b507115c46f5a81a7f25ffc3195a7f960e083c5db598f8e9a663acb0c43532c1648e3529922abe7165caf95a098e1a6822b04c7032c1118a63858628b3171c84cc556658b5259920bfc68302fd51ee381947a99cf1a44673423f862a08fab0dc69b2c3569ee3cc9a7a921f0ea40c19a4d121d5b8602596e0a9e71a6cb0d820f29e569f60a587b6b4cf1a64d335a7ba92a16ac33786752e3a1bb42c353df85064f7ca7a5a798b66554ad3bd5ed0f7555560be85ad2aa969d622584ccb2f31c7ccbc5a73846e686ad38c65b2df569be31c9a5eb4c701fcd315a6dae0e6392d35c7992a85223e447847ab4d31a8ccb95a6787da69929c3c453270d69962559874b4c701dc2675a61916e1722d2fc6b109661b3ad2ec6ad0d9d238e22988e2b4b70f9431c9576b4b32d2c1768af2b4af2ecc59a82ed15a5695623984a90bd5694e12f972aa9eb0c44a7a564981f25922d28c2830701517e349945eb49f32dc2cb8cacb49b19d43b75a4b87ae1012be2c1bf2f89692637294d8b48f12cc3695a4589761a4c3695a438d5e1b3ad20c0d528e568fe3498b0eb47b1aecc81573789565cdad1dc82d03c50d0e0258049068568e60fe9882b2ab1a74caa5a378cfa1242d1ac74f0d7a0a0c46f5a338e9e09fc34a88deb3c30c443a7859709b6678266ac4b309763352d18c0db28e54bc6978877e8dd3682c2d186e8b45f0f942885a2d89c6158c2a185450e4a4f0c2875a2b8ac6179ad14c59729b1683e2718563341d689e2d6981ab44b1aec3578c82b44731f42cb8c7ab443550c65f5a1f8b4a3262d0ec27f3439682e35d85a30efd5556aaa858ab4131aec2d2877e8cb30c441d886590eba6824d055a1d8d5e5cb2d0dc7250d8618cad0cc10331c523962f783ed11c90e2635e8388b42f10342505a1582f2031c0ed5a13816605e40d35a11816611942475a0f8e4a1512d06c157027d682e32c95a0b41324443329383123d58162fc9604b40f4e0c47e57278d865c9acfbc4510f75008601099f683d317cc2fa81e91ca968164238380b407677449358998d5e6262d00c835065d67fec708636b3fb0e6433f9982b3f319bccfc59fb8d221d6acfccb750922111426959f780d2049acfac271275967ce028804f03a90cc61988916b3e305ac0b681e8ac0b13acb0259ef84fe5cb2cf6c4530d9e569c25041e9802a07a2b00c917122252dca27960083d31fec0f3c1e700b607a2cf5d54727e2503ab84c2892e1167a60ac813eb3cf113426659e58d5e5712cf1c28333856786a4c99a3124a1984a5b59df85160ea4c6559dd8e9e09fcc8159db88c6520ac81c45332055cce0c685b728365ccacecc5b7194d4d1648b9344a8831864a2098c4b3af13449c759d58d5e4e3ace9c69b1001668e3a68777124a668c49159d18d1e0bb4b0d99cfa9e2547ace6c30d06655e8e186827f041e0e1cbd18332acef0ecc35e82832ced672ea5b88a90af167263a585f10d6a5c92ce3c6bb18f967169c188beb3871afc22987aeb2a3116cca859c1a96604c2a40c4a909490fe61fc83e2a7274e4ca408586b24f17c4c9346298d6a18a2ae7d41f0f56573cc6959bf85060e1ac4bc3a3312d579e18695e72df566f634788deb3771ca4275813d0b6e1512c3ec0d130f966e610086fab2430c54c905987b30e5d12cdbc17d3361661e0be99b6b0c7618c33e9986b36f19f4cd659b5831a66c2cd9c7210df566c62db8174b29f0f24ca746e790921b9c9a759af8a961104a9359ad89d616d42c757458e425d129a8c6b526a14df61e2937cb35722b49a659a98d3a62a2cd3c18d317966962d194fab34752dca0f96008cd31d2c33459a18752514accfc5a12b79571e2d095c711d5667635e93fab26f51f4c9b858cae53060cbae56798d5e1a44ad046e989a25242334c6690dd252dc9f189252e5119a63349678b33707740ec80990191625ec4b88fcb333066424740af810e033405759978a8a150c276841eb32b06842475993af76075acc8c26505f9663e2f8845b324d66363a986c528b55ab603d96acb31716ec3c9598983064d1acc3c5b528c966161e487230f2163ee2dc83c3031a63eacc1c7210b760c0acc0c5b9322964de27884f3326e1a2acbfc3c9267d65f60ea878b03ad4dfe2ca937f32e1592e07c81432c95556eaad812cae0b0294b82597b87520ee2cbcc6c10c614e1e9c39874b2db1c84362996cb2ef230c45c59758b761e52cb6c5bb32d965ce02180410c3165c62ca94fab2df1b14cb6c3cb0f29523e26d948eb2bf019c01959318b5a162437686f903e6657c1e2976132620d82cb5c87508e565a62f886b708b6237a41cc839123905fe3758313077662fc0c4950b02fd54c63949530898f123c2638490b2cf1a0437d575f87765d7ac89c18d32250fa61f49966b22305f42d6975d3221659e25c84728dcf19a43738380accb159c38d9664b2cb04a41118368b2c7167ca7d5709847a5c22459c8b30c8d658630083f0b2bf00f401f81a2b2bb10e43da595b851665661df8398b2af1bbc3a2595588a6237aca9c8130459654635f88deb29f05f4a43594d80a6015431b594b8452652640a87e6b28f05a4c92594588ae11e2ca1c18331f9650601d803508f964fe05e94b5a96a) (ReplayFast.packedGroup 6 0x39c0ee53d3a7a65852ccecb5305da2beabbcd1d92652171499b553193ae0eec18987292a1605eca98839cac9f476499885c726515476271964e93af05ec4eb545d8b62666a4ebc06f007e00f400b801b008654741dd945d04ce0c4c09e87290a2a1d5cc5e8397073a50ac122839f0cee19fc34483a909225f84c6280c903be14dc03799010c3618c431c873d2ef254dc59489d7138e27dc37f9ad4aef300fc0219291250a420cbbc927cb313159439f536db2424db2c89c90b119e4902c7ed3252076125c98958fba072127c9885041a6564c6424b9040ab7713acadd5605b4c25206a0f87ab2837536436c95469f670d7c18e4f9f88a65c4a695c6c10e3e6532687c69f35dd33b605c948098bf30341d78b5c958b3e7c7df8fb30696099c1214393b1f6317c1c999b5158a33b469585a51a1d33b61d481830b2263f2562cd45158a2b04cc44ce180a201542a54cd9948629040194393b1f6333462f859128c663ec62f8393077e0eec1d68cd912224d2ccda8ce1183650f45bc4ce18e1a1694cce8b6c99b333642d299b519c13366c898cd92b02689c6764ce1b2263384ac09a271a2d0e4e1c9818d0b223314b028a9b153e506ab02c18d0b2216745218a412837506cb028d010b4a66d469056058b36167467887552c090e4e0c685910b12186c37c84eb09ca669c3639b3d367e0e4c37f8ced0b4a345ad9fca710b4a290ad9eca6f0b4a29021c9c591031a63f41cf84eb0dea1ad438587552eb60e4c1d695a10d1a1a74345846319b216946704c5fb1f6317c62685a5336e314ac7ddb3d31f569b63269a6cb67b0f0c61e58fb987a1644a3158dd831a63ec37786f931b96cee38e8906a267145c28e9132b673275c4ed8082b27f021cc9f5b37867e08b2c26c0553099239638188e4a63f16fc2cc84ab09964c7aba2d9ad0cfa5d129ddc25d27756cd62559328a99b116c47494cd27d16cce961909909f64b52437c9231092249441a8927103e537434d827f061a0e84382820f2c36247c152832f35f20ccc304843504be541220ac1511a4902fe03287b510de1f3405f8414b6631b7c46f5b2f8d7a1b6ad96d44f0dca5242cefc3bf33bd6cae1fd83e2b6530d840e18364894f116cd459513094d6c9e21f8420b2cf0c343809a04a7d31c449f4458f8eaa659c2c75b25924e503a334c4d90e1a19a2d91c70b0efd6826b85935b341156c626d95b0b37b17bccde54278bde1a5ca1391f4908f211c1c3447d8cda682a23ac47d0cba11d2d7ec69d328959d6d7e89108ef35374b0d46db8ef26c8c36d9674b6474fec36a8778b6430e94c4d575587625d52d8fc6910eb9674e2f7874f04fe674ad8ec5ef0d32114c40043dd8c6e18cc1ee983ab6371a44c545b1986320a3c1ce5b1787f614429f4c6b727d16c563b395df0da16c4e386974eb62313742d0870d26a9625622d9894b61f09a41af5b0d812600ca67dccf519f569b638f86c132f269b43195b0b83fa6332d63c5ef358d6c26651988f198d6376c6e8794a67b697c63b4385874a0e14a4591f491c717bc34c88e32a350e4e1c9933cb60f47643c591d4b5eb17bcd7a59e38e9e678ad82c6972cc6570ad81c69735c16bfed7f947ab3771a24244599181ca0b2ccc84915b3764f642208914b6030ecc1da8bf6ab970fb4ac0959b2b956bfea6a9580b5fb4d2ca1e5afb8b4631dad7cc2a901ae0a92d7bd97109a31344c485af58d3650cad79d3f10ef959362a7964cb5e30ecc3be429b8cd60a6ad77c27b269d1b8e3be877b0cca1b8acb2d9650a496bb62dc996eb5d70a0cca85ae9aace53ead63c3ed0d326b1ad73c4d935cd140626d83ed0a016b9e2a784fcac331d2c35d845311be2134493961907016b1e255938688f7115c26d869907da1d2c2f79ac5269a523c45588a929ba21d446f888d28f611ec23986b50a02096c21c80d9029e6b1ac95c3ed32565822405c80b10856b963a583112716247ad6bc68f07da6b5cac054e38d1e0fb422b934d0976538acf0c70f33c1667e386999eb5c71abc3be5ae189b65d2ad6fc63b24816b7625996eb12264dd2d6dc63b26056b6607984ceb5af5034c9a5ad5a8f653543ae5a5d8c766972d69c4db0b2a5d2ac96d92d115560e60a598388cb31c3c32c5ad18d225baa314c04d009618a2d67c44b2ef5624635d85a30eed23ae2d0989111d56ade22d9ab68f270f0c2d98792b59b16ccc0e5acb8d621acc5b85ac98ada1d0a14dc29b08f5564625584532b216b1ebc98648b58b4d34b919608b58711042105ac18e361d12d5fc6a726ce14440d08490addb1abcb769466aa771a7437086d52a765362d5ec0ef060d58d6b1a96a0b577125c8955ab98802122cbb382bcb05b1134c165ab78d76560ad5ac6af2b056ace255859926e96ac6255859908da16fc27b854f265e4c949c49a74b55f166cd56c70d28cd6aae0be936ab55305f4a3b5aa789661a442e489130eb560761e4981cb54b1394c945aa38c72586ad50c5972b796a7e185870711fd6a763be955f12456a6e2b184e312116a6627185650a896a5e36c875a8fcb1c5c3ca40118fca204c0085a95810e02ead49c4470086013c07294a4b44f0634d135a9182f662f2d47d47b07da64aa30ac6390c2969562a684fb34a955e63a6954d09ba55e2cc4d989121d6a3600a87f102dd6566145817b32b168069af83a7041e)) (q (ReplayFast.packedGroup 6 0x10c34086711e4a1f646b2848e8fb31124db487d89e4b395c0718b191e221124767c5e109a53aae37587449cc70b3cbdd4b198aba2c647314dbd84ea4eb26b2c5fd0bf6013c04880330dea1bdc0da81af02251f6634086f50bee19c42fd87d896333c440f98dbd009e19e402186eb189606f40da947d0f1e6f547ac47d9b0ca1014286819b091d15767888b190aba3c443ec9865088a17e49e19bcf1e4a17ec2fb806d081202e47889be300861bac37a86f70de2312c0dc9533022602cca0947d99e2202e43ec9be30dea14342fc93c3379e3c9402186810bee19c42fd8447080a123c0c88d649d133ce424b8f269acb1bd437b86810372044c338848f02ca17f42fd9a11033e00cc2fe806b0bee087437586f7037e542c1bd8e6f12cd1f6678887d90dea35942864e5b867e5a32705c1432c91209e04388269acb111407889718bba134a4a3c59d297d1f667889b6d0172010cdd98f1136d217e49e186f50dd6151c22280b90fb2382c4a385e137d66d9c0298eab14d9251e70586810dea161c3758547017217dc2fe9b6700d629945308a69043a25c42ca8947041e3a223ecc44501e2175c269455d8bf24f0c7268497093e393c72d85f70bf61114202846d36da3594c2a87c10fb2619427b855d1b86068cb5081c51bd1157644f9b6d088a619427b804336d2394c2168ecf1bd214740a4855c9d9f048c05c80513692504a625c1771d9d2c566838b15074a312a58ccf1116326fb2df1c19b37c56fb6df68f32b7df1bd42865bed8bee17ec222840508da59fcdf65a8582866a123e8c8170fa16fb6db68d84b7d71bac2fb85f90bc21774aba8742b7d317dc2fc94a2b10310b4c405be786a26e2258cce5716323c42daccf410a3a382258cc0b909526d64df14aed96320e8c5765b598d061bdc0c89b59033e066c1cd8ef51bb617dc2fe821f1d0e0cac5cfcb9f178e0e9456b5be58dea17dc2fd8409080a111c2865be38d0217dc33885fb091e1024202806d36866d9e0919b66b7c31f24bfd54398d2e1bf4a1c5bdf8bf24f0adeec6b52e9d6f6e9b788f6b7b3176479e5bd786761fa2db6c5f70bf61114db65bd5aca61bac37a85f92786152c67a8cef99de52fa792cf37092e3c92705ce0b37aa145c28d8dfeb7ab3c7c28f8e04b7a701440849b0cb7a31bd42fb85fb0a1a60fade7c49b093e3c6ade6d68101556f2e06a94c6b7931bac37a805100aa151aafec04f2bf95e960a280ff2f496f1e0809412b7630ad45a34815828e0cfcdd88373102a210add1c04f37456c9e2fc85fb364d6c362fe85fb007a6c32de2c265059650aade1c08901ae02aa3f5c7f91082053412c87eab783097cb585bbf810e02aaddbc6810ce26edaddec0cd35296eee2fc85fb0db96ee602582550f6154e607c9538b767063c0809bb2b76f1224b335bb582a24ee2dd9c0512a5d6ec6129833f04516ebe1749ba505c968ee06d9a3b05ed6d9e01f9b66b75b27dcb0d893ab71700fcdc55bab809e014c1745ba98da2501cd8f5ba79dd20ce47545ba58bf217f41328246b74700fc2fe85fb0132040c0195ba181125caad02c27f34096e7e1348246b73b033cdcdc0bb37331f243fa81e2b72f37c4707861f1bfd6e562d88540b72701fc040837ab7236d4c6665b8f833a14327aecf5d1e35397e72f8e4cacb3596421d84391e5d5966b2c8f46b71b10bc2168f469ebb3ce430f8e9c9cbf38f430f8e5e9d573aac7ae58678d2e1bf4c3395c2b7176d449e65b898bf217f4bb74f099e12180473d4eab9d56187c7955b8784e26342bcad7951b8539267248e5eb70b0ba417f5ad58e066b52b3dc6830dee59eadc1cc41075e303adc0c5f70bf255d2ce2d61b338a5c2a73bce7f1ad211c473b5ad58d2e6b5278ccf191bc16dfe6b28e41053e38e2cafc5fd0bf601bccaf5b7dac366dee432891726bd6de61d38b06b6ef07341b05b75816e06a2db9d4cb199d6dc67628e87053e361217dc25d01b60bea11ac23504ed6dbe0cb963107556db62428404b6d717e42fd853308416da62849b54acf761dc1cd48ed8dd61bdc2fc85fd06c623b4b3d4e499c9238e2db3c19b031e54badb2c3292db56d8e01c82591a49061e2fe85fb030d343635686b11a196d863389494b6bf054cc2d5b5d861a0e8c1975b5b861a200adacc671033e1dbabd7d7af1ea5594eb298f54b6af1bac37a86f70de206dc0d89532b5ff01ec03c8656b4ff12ec5935653999a17dc6619a7f2ca61e7465d8b070c726bfc47988652c362edad7fc5f719861a3cd2f8c86aca717dcd3f87370c7233346678b2919862c1c37e965307ca180c432891726be2edab29c5f919921ab42fb8cc30d021bd4338850b192e6bfc63a848909521b3c47887ab2b85202e1b8880b2ca5061e0c3947cb6ab111cc325b5396be0bb45835a7fb6aa6d4cda79a7f1d196d562fb8cc2b6a733342fc863b19916d460cb8123034254bada7c5fd0bee087ada6c1cd2a5d6d2e3a087450ace1e7ada4c1792a5d5ec6bd88f52afaf397cbeb8e40b68f0c34382827f041e547ca7f832eb68b3a1c3008f10b6871a0437a85f70ce217ec2228447091e143420458a78016629ada0c743089e195ad9fc3270652480ad9ec44b09a5674613d99d0b5df159c39f5a278296078a0c4c291031262facdac45708b6318aa53c44b294d669e3489422a8bb159c2d885e528ba) (q (ReplayFast.packedGroup 6 0x1efe0289bc6898f3c442fb85f9098e11243df9b6d36ce195a3dfc4c71e221124df48ec51b0a15742638f11089219c42fb85fb080a1a042479be915321bd4c1f850d024611b409280430bfa2a543df8051165e00cc04280ad0f8221045768edd15252bb62249b8095270cdc1b98ee08f7f3c4426384490bee17ec2029797152a36142ae9be9153211b42fc979d0fb250bc5498e83053e1efc0584a958bee17e4126865695272a4c14f8e8695275e7c9e0842d1e45131e2ae8f1100861bac37a86f7098e1114db698650a1a04940918a9500a22bb45978a930196036c06a80831aba35c4de2827136ed2a4e7888043098e6db437a844530ca14340928123152a2cbc19b85fb0bfa014401980850bee1014236855d0bf22a4c03081531dba3604bc28351278602b47418ea12cae1f040fb995295273c4402184c736da1bd422298650a1a04940918a95165e014458a8c4b0bf617f4788804300a200cc04285f7088a10142369b6d0aba17e4a9780e72786020c549824d0bee073c5f2821b297e2e7c0268f2297cb1bac37b83612f0a52fc6b28b9f8f621ed4a5887f9015a07946c085c31b0d2cbe0288ed5027e54bc0e79870962b0144788844530ca048cdb680431daa6d32576cf11098e1114c3286f50a1a048c2fd85fd00862a5402880330bee10142ae81e101726e2cd094a95898e17dc2fe8a95043e15742fc8f11088a5e74a178a930fb25e7cdb68d851e226db4a5f855d019e17dc2fd8445080a11b404398550f821ef43da87c9275a0aac05d4a959e22131c22298650dea143409181251e226db422285f92f3a50bc5498d851b72157406a80350bf23c44222979d285e5e7c2fb85fb080a11b4db680430bfa013c0738033010602141268a949533036c06a8d70952b1f643d894b1015a3612549db8d1e3e10ec79347d982a6051470244c78aba3c44bcc965936ce6d242638f25152a1f646da8da12fb23a623ecc55d03c22a4c2f68f1136ce6d2426380430bee19c42fe85fb1532054c6eb81450f3a3cbc7418e050202014401987d9342210f42048f1f36a2125c778967b162a2e7c1078aec95332a542ae8f1136ce6d242638f252cb25e64021947d153253b412d80531896386254ccf1136ce6d2454c80470aba5e646924a9980722a74a5f81951c312a562ae84c71e4a3c44db39b492cb25e646dd8f471d1a011c0a9803903ca1fd43fc87c90f6a53b49d6805305561f64060843d1d112a4e2ae84c71e4a3c44db39b492cb25e645978a931b763d1c7468ec9008e054c01c82571a492a4e5978f1136ce6d24263855d1e4a5964bcc85f70bf22a5454987d9087a33f467f8d391a6e2a6431f93d129ae2f9473d54d7892e1044daf8db4a7a33c6c797841136bd33fe7928cff1e5e39fc74cc1530072535a67fc6cd1b4e125c75b4cfd8bee17e467e8cff0c763402597cf110d021bd42fb86710bf63a64597806d30ca1014cca850c965f3a6478884c700861f6403f93d1165e6d4409353d18ce2131c78887d9008615747928eab36ce6d24b2c97990dea1bdc2fe85fb37ca375c54e9b43342206640198113026e0794dc487f92f7a53b43da4e999e221574bcc81e1008627cc74c8c4b03493a663388f11098e3aac2ae81e100861a042fb85fd0bf61f6403d99011d3210242479a11032a00cc0809b93078a075274cc6791e221f64021855d03c21a0c0919b9328263a64d8683c505d20d440ea4e998d023c4402186831896028a6b2c04d00963a62597c6810bee19c42fd81a102462cba263cf11009e1574bcc84c70fb201ecdb39b49060e17dc7998e872f5e2f925c6db591e45131e2ae81e10bca131c2d99652965f123c20444c7aa4a1e742fc84c7198e131c2fb85f9197a3c4402787d90aba3aaca9281e10bca131c2fb8b290f3a164437a86830dee17e437e8b2f0a1a0ff4dd19b932cce069c1cf83ab36de1d741ce8911075a4d2cd718b8d0ef92cbe788804f0fb201ecdb3855d37be07842f284c7060e16440218187369217e46b28b2f195535962fc8c90965f1bf42ae979936066c147998f411e463a1c76297af02a600e412d93d0898f15740f085e50b223aaca3f89230f562cbc6b28f1136ce013c3ec855d03c21bd42fb8b29098e14341fe9ba32cce069c1cf875d0e022eba263c0430d021bd434186f70bee19c42fe85fb0812131cd0880332dfe59ecc3b839d0342239c08956ff8bee2ca4a65875d0dfe323a6b2cf11009e010c8fa839f2cf6532a597c55d03c217942c8952528fe249ca6e879d1aca2ed438293572dfe2cba6b2c79d1ac96d9e040806b0fb16d262fb85fd04395f6602680451b5a10f43ec4edd82a6054476e54d784b634925cfc6710ede2e7c77a54bf807200d46b4547d808e157478885f91eb2079415587f50ff61f249e193ad28e200e473f97fb1cf54eb6126942b29d93d66a5a97da9e4b0374bec4b19892e535a54ec037007237123ecc0430dea17dc33885fb30ca10142869a110246504a2aecf111632395c3ec855d009e2a740ce80432cf63c94a658ef49e4b19c43b78f531aca332c2fc863b198d35962fb8cc0953b2a7402186f50a1a61946b29b42953b010c071844736d26f942ef86810ce23594269848e8abb15746dc47d99cae3c442fb85fb307e1f647928a9d36cd3c967888b190e6e6f423eccf11089217dc2fd84051cae) (ReplayFast.packedGroup 6 0x1bd437b81bb1dfa0da40de83411e6e151428d8c00898f15646c280d901ae3aec0668db1378a3a7402783f11c9e380426380cb0dd619e437a86f70bf22aac03a844f08823ce47ae88ed0376312c77e8369037a163c1a0873b1e6e152c3c78cf5183d23b66c280d901ae3aec0668db1378a3a74700834f07ca1a04338848d0bee17e476c88ed067e30ac60a86012f9239da555dbc51d3a013c0b28e01069e17dc2fc85fb083e2aaca5280831db223b41358273067e39fc79c8f5d0c0230aa555cf1b1c021bac33c86f50d061bdc00b80c92f8a65bc0d78f370a96594c2c7851f128f251c5184559898e032cd9e44c79b0a0fc426385590bba395a2acc0d907e2393c2ef8f3c898f361406c83f10dd61bd426385470a8a6eecdec8e4e898f36142638aab19be3d042ac8e0899bf0d3c1f28bc38d0219c424845598b7e035c06683f100b6017c1a785f70bf22f0c6ce8e411c9a2c64de283d10a3a397c20b8cdf1a4e219c1f6889b0ab12f0e2f08f549557361406c8f3295336c9c3dfc43f2f39131e2fc85fb08490fc61f880d5098e033c6ae9bc51ada35f458c8d8b377635ec30f834f0bee17e4be48d690c0232f21f8c3f11e4a0d3c1f29bb687e30fc42638b19370e3aaa1f8c0cf07e26eec6d6834f098e2c646dd85fd0bee59cc6d08601007a032c2fc844b153236543df8da50c3e2aaca5288ed1b560cfc6154a9988960d3c06783f1377636b41e884c7163236ec2fe85f72ce63684300803d019601440ad808304ca369430f890310c6658423684ce9207017c02e88b28f7f014cdd294a511d90fc63df83f090230cacb2447bf809e00f4048817728250fc6027803d0122504c2639bc5163217f42fb967300ae032c37586f70bf22a6406482ab059e240c3df9bbb1022073c09b83f132de39a473d8e752ca6187c61d83b11811204607b834f0d021bd42fc8de51bda37c46ff9b9703ee0f44b6a8c3b0b1a2f0c40843f18f7e0244263804f007a504c09c9b270122032c06482ab069e18040489bc500be032c05b846d07e2218c40b8ea51e4607dcb6a43f1869e0fc41e88f228f7f131c04880cb01920b3c1558a99009e00f4a0980f7378a2c642fe85f72ce6016c02e8e0f1d523a3478287bf1bbe33f408d87d5101e614cdc39ba699fb17f42fb96732f565e2a5e1c34f007617dc2fc81f70c021e8c0b68d3296331134df44a9d87a2104a54cc5fd098e17dcb398091009e00f4a0980f7098e6f1402d805d01963a1c75281f701920aac1678f0106821576ca5812a898f036c76244c3824614421a7cf110aba0d3c2638a9936da130a263c55d19fa052c0f187f71e22131cdaa84f719fa15743eb969136d26f9423687d32d4236147179bd31c111f4ea5887d7314e02b2261c34f0aba037406d8eba86df036c0f6434f9e22131c2239b6937ca0d3cdf4846d36aa13dc2ae8ddb1b0a3d4c261814b01aa3c8c026842f06de61540568db900166f143db97c929d90dbe78884c736d20d3c2ae8d8501aa376c0a5836f2f4d130edef8f1086df16fc3388f11098e6da4df28681069e123c079844709a50d3e78884c736d2376c1a78d3703323c442639b5509ee15741b78d710b8a36e47178f4d2d225e443ea9be11e450dbe2ae814b1a6e06640758f1136da131cdaa84f7088e6da402186f50dee013c0489bc5282603dc089815b36d6020c6b28f23049a09cc1b787b7085610bc79c436f8aba052c78884c736aa13dc02780430122504c07b811d0fba2114d4985fd0bee59ccdb680dd06de39fc1948ed8869f3c44db6855d069e0374799434f9a6e06647889b6d098e6da4df2846d0aba0d3c6ea8dc1153a364458c87d30f92221c3fa81e500c6130cdef84971ba12c6678884c736d217e4bfd93c31ba12a762fe85f72ce63c442639b69069e3714db68dd51a6e066454e84470aba010c37a86f7009e0244de29a932826371c6e581130096093c0a89b6b1ba210acb68434f9e22131cdaa84f70aba010c1a7804f0122504c07b97dc869f34dc0cc80eb0bfa17dcb398f1136da131cdaa84f7088e15740218b19294a0d3c6c38d991bca17f42fb96731e22131cdb480eb0086111ca528d370332388cdb68e290bf2056cdb5808304e6099470e8e271c66125c5e14d9981f65f726c3c55d02963c442639b5509ee111c6d58d991b6236846ca825936d636b4026842b15292c662ae814b1e22131cdaa84f700a20154702982f1e22131cdb49be508da15746ff8d9508562c6269bc0eb0bfa17dcb398f1136da131c223804319fa34dcd498d8729490d3e2ae814b1e22131cdaa84f7069d38162ae8f251e22131cdaa84f7305e38026c3c05500a60114028855d1e4a052c2fc8f231b0e39fc7778e01065659244bf841112d5361e78884c736aa13dc2158e871c123a941279a849a6f157467e814b1e22131cdb485fd0bee59cc54e9b5509ee39bc09087db0fba211469b836f1ae217147438ee11e9a0964bc88f23009a360621594709ae33c44db68f329a7310bca38436f9e226db42ae805d01ba3c9476c9bc506de3a7419c8e631df934de78884c736aa13dc67e855d029617f42fb967336d239bc09087d703cf1fdc0f34cffb276048267ecf11098e6da46ed4be58bee17f4747967329d92e7e9b797d2965f1fd40f24b15b0b21ec2576cd6537ce5e7a54ac0fb0f6d2a4e2fb85f90cad))))) (q (q (q (ReplayFast.packedGroup 6 0x540c4ba8a25143e25a45118705137a6abc51449bd89ba229438689690e962494a5b830d32f626d24bad503133e010c01f97e100de010403a897514c625bc53784d50976485c107894492eb540c52685ef114a279c4ba8a7b0e0a26f43578a9a937b13744ba88a50e1a01cc038806f00ea286c3a58777124a52dc186997b1379279e452870d0d322934039807100de01d450d89e7144e1ddc49388c3150e12ec36786390c765aac5414a27914a1abc54349e7914a006400b801b003a115cac186af0d7633624d3da69114a01c4037803f008601cc03a8a532fc229344cf8a6714fe289c22b95830d5e2ab24cfd8a11a4d26660249a84932f01c4037807300ea265ca819b38932f229401f8043148e5f844f38997133e166c28884d709ca26644d38d871246507ca6c8d271321279e4528043007e5f845188d911246507c6938a4d0a22279c26b94d9138d36464528043007e5f8451888a50e1e1ddc35d89ce928f251c2cd85a114f5361e357938f149a26626bed35f12c535ee35786912e9d35c622b95829adb51fc4ff4d659e864d5a6aec6e128cd34de25d973c9a67167435d974e9a4f01bc01e804300ea134c2454aa58bde52e2452c8a5142a00fc02197e10e2e2934c3c996f0b661e5c2c88aa49583525caa64aa58082010c4ef89e7139e27bc5038a0f09ba1a44d45974b11561bf446189f734be18e430b4aa189ba5c42547c6910ec12a2e25d960494ef45c4195919e94e71be42884a4d808600fca7248a5914a285251cc71735d9229638b996d30f265bc2d99aed0f2e16445238a39139e22945034a3994f628e454d8aa10dfe1a44d7048a5896629345458a7332e2153c4524a4d8dfe1a44d708a4d14bd29763488a4c94a312ec9054a4d8b326b72525c41127b5291e03a807100e601bcd9c4a41a72a0b8251dc69f340928d604380cd379a6a52517c5ef0f5e2064a8f4a1b9436292c041803f0b2228ec517813d148228d4d168a50948316445258083003a0f14517813d145a4f64520841e945f28ec50d8a4b010616441e38d37145e3572518ca471462166c51c4a478b3a16945314a2f8b22291cb5d8a2e948f16442d296bb149928ee50d8a4b010616441e38a5d148e28ec69b8a77151e16642729929154928ee52580830b220f1c5238a1b14ba6a6c5528595336e2a3a50dc3c51496020c00e8591078e286c09e8a2d1582290420f93d9146a291c5528595151d28d651d8a7b0b3a28d2560c5910ace28b255cc7032a952ac620f854a94835aac120873d06bd28ee2cb85a3147128b6394813d0a8a665c37c992e9437292c0418d271aca16441e38a3b145a169450d4a3b9496020c6938d331aca00742c883c7315e107469b865714762ac455c85a5147a18ec5204ab9958218ec55c4ab19562291c55c841126292ac62c885a5322a28d251dcab10b4a28ea6b2c591078e359450f4d69ac360e84ce74d658b2234dcc8a8a5e9a67349c52580831aca34cc50f4d659496020c6938d650b4a010402186190d4a286a6b2c591078e28b4699c6a532e5349e52580831a6616441e38d6514ee28c45379a6914e61a7435d8041008612b4ac08d271231359600e841d315e11b42c883c71aca291c55c8411099e2b04256930c9acb16944e74d5d94be169451a4d379aba168469b4d5d94ee168c5184d339496020c6998d5d14ce0fb45358a67146211b402184cf0cae29bc2569ada9abb16441e38a4b010634cc6ae801d0842010c2d284d9147a28ec1f687031482195c31d92fb0a2e552a6aec03f007a29dc69b8a8f148e166455281f302fa068a69bc59f148d34ce00e98ae9a4f230cb9a861687070c34383869d070530ae1f6935695531a44a1d4a798f3a6bba525c591078e30ac52580550b220f1c6158053009e01441e281dd27de29e42cc81f3155133f602980510df21bb41b44cdf80a6013c344867d05d130ae02780510b2230ac1e281dd2ec2337c51985a102fa28da66fc59d0b4a07cc5324c2b80aa014c02885910e52152c37c83c506d1307e07393b4887b10f4d25462f830a0c6cc5e409b982a0324317846501361a2a60ac0e7087e5f9420f4b19adce5a1cbf74aab85660bda54cd3c334e65652476d3cd0a0a1bea408c32921351fa634c972080b7016c7044559867e1fa2263d7c71b4e034c75d405b898e0fc402d819b1cad016e26383f100b6064472b405b80b60fc472b405b8dea1bdc0898559098e016c1a783e50bee17f40b2819f0a2223b406980d11e66177422585750a2a3b14b398ddb1dea204474348ed8f7e36e22acca991b72131c4768a991556067c0698f331e8217f42fb96730dea0d3c1f2850f0b1e6c9c58c8ddb069e0f942fb84fb0ab23c9c7768e7b1e125f0a2acc0f90ab12aae1f8805b069e394c6e18d9d09f603e4069811d1c9e1f542c79b270fc25fc47264a99898e00f437a86f7009e1efc625811291db0fc44768e411ca6370c06f80f91c9e6eec72685598a3a1562476c4c70dea1bdc0c881130f7e23b45558db50a3a2a62555c51501a6034475d8ec1364e147475b4a999b4e36b454c97c691db3b140688d9101f215646da47bf807a17f42fd95fc8ab3017c1a784fb2d15131e6c280d71d8a131cdc38558898f156458c84c71d55163e37586f50f7e151a2acc4c71b0a035c06680d907e2393c6d88ebb378a3a747978e010dd6) (ReplayFast.packedGroup 6 0x1f3c43580bd001e104a518c60109f62f2a517c2672b0d28a613697513145289e2ee96b486ef0ddcb384a258e3a1d12511c4e30e36537a50ec729027a151a467c625119e128250ac35f2c260d8a507c01726760282503d2e3204a125c97449ff81aa60c24fbc43108724bea4e7c037006a3d924e3d86f2b49270635888c310fe12b4cf6499f88a61ac42504963856a0acc91f495da02a4034158902492a71c6ccc4494f8d2a09ec17682a492970e8413f830d041e1c1434d8919122e2444a6e881f106a4e0c9ab82a535f26d741998387086a09740a68a948de7005c379943128b524ee01c963a8f271c74ac344f9897612b4624432d85160b82180c017010652941398740855b06740cb81d480eb1b0cc3798e92ffe639a039c01700a2534a037c5332eea00bc210404386765f4a020c6ff2ace634a01fc02b08ca6844bc48490807b00d406a984a803700ec23884312afd00663cd8792802f00645078017138e24ec27c895312c6006c31c895d140e62b44fb401b940e267c4b180190d66283c380869112760e9c1769ba8802f273c4cf82ad002e12b4503401780de13e4039830100ea11b426780170192258c01e803f05da010c14f801b1ec500fe350827b00de13e403983010d7e114c03a846d099e258c00c803f00823af484091ed1d720cb4195934f320623c448c86d30eba2af2156c01912960ab44a7401b89f200fc01e801b00823db47cd8fa906520ad41598ac48087006455e869d12c61c043a486bf00de01d423684cf0086005c27c80c9008239f4800954712322444caa99e3057227041e1920693df1a4c15a82b928be670c47742ad8d26258c3a487010eb612b434986bf08a601bc03a846d099e010c00b84f90192258c00d80731232244443f88c30da61b3c31c89ef094636bc20699c332f20ab4122900a93df12b434984f9007e006c0208073056a0abc15999c31d363bec6e98e7d04860d2c1948ed693bf0bb4c5849d78e0267ea4ded1f3210e0cac93849b98d22269e1d798a8934b0ca48b749958e460ef4a704991ae16083c9c193d6803313e403780730602254c49d8a0705da264400c803d008249c47d782a323e526463cb804280330ea402187170f2e00641e4898b8f2201c63379494803b1c14b07401980861e5c38b807300e20dec3a195150036006418e9a6900ea195c02187170f2e1d4427c801b003a01d42fc86c12b665da49d8841c9023204494f832b2121010e0218a1492f7699c9ea9970868b0d14a8b86fa928f1a6c517461588b64f94cb84043933e18540218a070d7a1d2c49d827b05da27bcd3489f7140e13e40378073060a010403a8963041e47cc4a39367138e135425d91ec928f0e7c3b38946808769a44fb8a0709f201bc039830500e2010c03a950331421e74d9c89c707da4a04176893a92db1e743b64969861a59da4a3da6909f200f4020804329ce258c4fb869b041e28bc7ca91eb08a211bca7c46158c2a283a408c325102118564cf8615140e1abc49d82ed128d257602080432ead251e348803d0086122c25486d312f623c2499c3a3136918564cf8933076a262c503894712d2267c52386ff0d5e01040218963127605ec17698ad317e50244fb86770c2924ce4b6899112ba1c044a38a070d220104a1d99e5134a2654c738932932325b44a38a070d5e28744c886ff2b8925b64e3894700e201bc039807512da248c3d59581367125b650393fd0e1a277c4eb896989f225a44a9495d928e281c4ae896d0dfe67924b4ca070d2225a41d989fe92d325a44a389b92b0224449c189a6936b0ecc4de4969940e1a444da83b3315225a250fc4bb2651251e50f803f0086144c2a69503140e5f8428884e5128e288cd568a631516297a511c92927fe1eb4b7a8a7a943f540c01f8043144e2894bf08511143e139451195f30e0225a2513d5031a4d268e38689a294370e9c34e85ef041e6dec9ab935f1232207c46f846f055127fec54896293cf1c342cd974e937b0a0cd9746db874a1b6a4d1c59b0eed24ce4d1893312de25724d7c6ff0b466ba24d3c9af12c60eccb0b499f89f2254a4cbc30b15492606a3393f133f525d624f967e92df0fb44b749458e1e25124a1c9271186690a452c6af0da113e64a188a500e201bc020804300e601d44b18707127613e44fb9a690c2e18643268a0f140e0c1c33786770d1a27fc1d386af0e162aa4ba783ad1436290227cc93b041e13e4507899f128601bc020804300ea271c1f6920f0f3a27bc26a8a51140d13e649d820f0bfe17bc4a188a500e201bc0398075074e47d448c89171222537441a934b375a4d5c31c84f91316286cb558d6c89f31c1c3a5870f0616200c27c833292df4d7ca6a9356928b09fcd72447b8e0611ea4a1c99712ea250c5078043007e5f844b7894b0d2225143b0839f0772532a4a2c07300e201bc03a8a1b114a24449a58a07355a25124b7c043007e5f84039807100de01d450d88a512de2604a3f8a6b281e28f24c0c92312f71eac6be496f8d3e01cc038806f00ea286c452986f2d5618e44b7892712461eac9af898112f61abc37e98b923e925be4d39b7d13026ab44b749a7955a6ab4533494392ea265c039807100de01d450d88a512da29644a1935f12322444a6e934b28fe295cc3796ab3546294a4bac997134e291c2f788a5007e010cbf08a4d133e)) (q (ReplayFast.packedGroup 6 0x16d44e28a05007200ecc33942713ea2754303c4e30aca55822dac475141a4f5c4388875289e2464a0d8595139911d650285b5138a11d4445887113ea4d2caa18797142621e4a3f45b5940a24b435394950f2e284c43c947f124e2494a6e888d0c0e27d485289d528261c1c4b04477904227744f68477141a676c4e689ed140a12cc01a8037138a132c4458fcb215627d40d0986c88ef273401a803b0b6a2714229869d095651a423b45b5807200ecadd84630b2216d4509947f30ce248c4fa87ab268a4f5243cc59d139920864f6882113ea21e44e28a051117181cb8f847490f350c450686a7292a28143cb8607142622fc2cd972e904327b44108a0d0d46222c5098797292911d601a803b08e920864f6882110f22792445c59b28fe222c4e65345925a516ca0689c49117249c43f892512164d144e248798e2224b443c89c508c64f4448b93d90b222734208888b13aa503620095630ae23c92445c6ff09b2062c4459938a7b3524c9eac9d535a228129e8c9cd268b4fb444a87110b321044920818b0c7255144ea487980761a744e69a6510f2242a410c9ed104227149eb93d52a9920862c9892d006e208485289d52c9a2224446944f2689429601a803b006e551420086550ca63f1c85280b5024a020a410c70112c10ff641093d907fa275437f9413111a245ccfd8a0487fb51f44e289fd281a2774aac83fd13ea1e6c9e88a13117e1c2c9a59891139950362b6940d124a5164509948d8f364e421fec56d09c655644a995190a1609d41fe8656a81b21949f693d113ea551431c940ca8fb4f5ca34c8751232516eafb8960a7a300e401d869727a1516635a938ea8a315b43cd94438e2e1d0aa13c6ff2826566ccfd53d9a7b26a944f253d9904224b44ea89e50dfe2584a1389ad1e7a27341cf93d92885509e37f83a3284e20d448b9614a887645c4e2540da48227329ecc69d27b250343ae48c980765074961482193fa2084506488f806a00ec22b8693111e504a410c9390f3a00d401c8a050d2a1db4aa1839f13ea181c4648821055209fc1d489ac8c0f1a3c3035415a4825054a075441a76e638a418c8dd10611ffe46e87fea86300e401d9866a84f00e401b83a33399181e01c803b0c76181a23ac4bb08e9507601a803b006e3f1c0d090a4a83300e401d87050c11504e26d9938a7ff0ccca7f82a8a7b300d401d9906a7af00d401d869d2c594f4637e8608a76b00c40ff98f908094e4e61683a317454db635194950e7255da9b1c2b51bbd4d5619f964a9897094419f83272db521f638884110d6e167c22d84dd10fa128200bc01718954d1e00b94a6a63f005cc3b52fb802e6d5a94fc0172cf5061e00b818683df005c0f75281802e613291fc01726d9483e00b9ab8a137005ccff505b802e6482806c0172725400600b97329f37005cc9b4f95802e5d7a0bfc01702fd3d7600b98e09eb3005ca3442bd802e0af27a3c01731653d0e00b98b49e7b005ca0e40a1802e02822c2c0170b093ce600b95c09e6f005cadf4f25802e5c02788c0172ca913be00b84ee9e13005ca944f05802e54ca77ec0172a5d3bee00b95109ddb005ca184edd802e4d1a76ac01728313b2600b94429d83005ca094ebd802e416a019c0170065020e00b80829d773eac944847124f93ade150829d1f353a9637a9a2f069d3a863a999b29d3b05ec1e199fc8a7f0924af0853e9d3717bc382830b11fd3a66d799b1e9d131aec38685990eee4d8cd594e83802e112ca464e7d828e04aa73dc46d263d39de2c9974c9a4f01346934e758e9a56c2555c0d115551f4e06a87d294371d2450d4e69809a620240ac2531029129e2cf84a69cc70e8ccb34d0f8e92343a67dc749284d197e2df8cfa8537197c14d4e4f8a2a6ac2475c70d11d539363a69aea9c671c04d004e298dfe6b82713c6ff35d1388e37f9ad2933f12b44cf4a93889a2a4a6b4c27f1ad138761d09b469c330144dc543dd8cfa0f7248ac5b71229140638185009c1f1a64d474e058d3264aa700c6ff2b9d36b61d08dac9bff1a64c784dedae2e5fd26f2c59b2b71046e0a1811a953b10a454e406f888201ba00cc7170031377e06797da9bab0f0cc6e4dd38d5e6b2a545c4e315153746024912c9b97057c0b087469b8f1a8ca204dc58cfa67e26e1c74d2c01370638599c89b770a24c6a42278d5a089a6dac74932a936c63a59a3c9b5f1c14a794dad8e0a5e8a6d5c701312d369e3a699509b4b05f4c984da181b6646a6cec74d3265366601d980a9b2b014cbdb4d9187ae61026c3c59726a9360634999349afb005c2278273295935b6c0285c52969046e07c811a803711c400487c1015a0014007801a9a4f03746c04cd9828603e428f84132f7131263d58849061a5bec32f8380963359d4aa34b158e4604f42b285bb28a1062600b817f031205ecb9c9b1928852b1600b975a957b0ea4c364aad89c61594286401f80ce007c05b4a9b9f22472c23891be951701540288565150f1c6c2a34a83aa861cdcabb4a7fa69a5c8ca3d4a7baa9a544c4854a6fb5a24fc4d574a6b86722cea533c1f71631000e0a893dd06e6000cb42883e94c7005c9e2945894bf1244247844514b3039c26946e989ba1ba252bc0173059294e28f94c694a3012c3d4822a949b111cb4b4a47806a2c52520c0cf1b3128f60678f5890d705343f593b88827) (q (ReplayFast.packedGroup 6 0x3c4d9e574d8046020a69cc04d1a715cf657e82ed16a95cd68d09733218933fe0a58cfeae6710d44cc5723821204fab90c0f109a55c7e06584d2ae2f021c15a9b9aad3f0534b4f571382966084090570f8e8a15c42b2813ead3f5a7c0905701875a0ce416f8b3aadff4f645af56d9829a5b640904bd9a0ca26648684bd197a22f62b7ac5bf0cbd5b9e0b29834adb71d4c3a8879ea46b16542ce8cb0953b125cbfd96e515393fb602580471fd948b695c878b25794896916922504be094491a5225a45a489412a9260a45b094c130825d245948de91b825124c545fe12a826122fd46268c4825323510d361a699e8a7af021c9eb56d582a26d8ab68c26132b95b060c281b32bd757ac019569787f600ca66cd343315e565401898c4801b0acc0064013893e3362005d4c509f6002c00993d6ad1710ac24a8cd8ad0f12ec5795635ac6a02aab42c14d0f6d59ee846909720de52b484055fd893e57f2985d3291faa11c49855033a082126c24a9032acef1e3c0df8790aceb1e5c38b898b0f2e1c5ca4a866f037e1e3a8f9c25904ba47cab38d28f243a4adca5692d2a9bf0a0ca6f46638cc6668ab2cc3e534c9595e1fb8032abf71a7c13d874908b61afcb2b88df11562464a4886d92bf5595e37286d72e9559564799a5eaca70fec30b564b888a13529a4c59d0d761a741d2827f26921d8436f8db112315926027966701223b541f180328a4313742909a8aac8f3a6c491563b8d26230c43a847334b61b3ab13c5e70bc6587e0b180f114ad3c46cd78f10ac2f1bdc37946db84fe1b6ab09d35f13e20e8448b8835061a0074380820f0666053413f891127060e0448c881f29ba586c1309357086a1a7cd7c85ef129639d419e93c8ac1f116c3588cfaac031d3425d84570da623c4a0f9a49269d4d1e0279346abfb033466c55f7888e1cd40b393b12d4a15d2af3c43b04c2616a0ffc1ff0431575e37c850aab9f3e2c14f9174ab8b1834bf49806ab83113426955bf8a3a03e4b45556982ca15d2a9ac7492bcd53c6b8986cd28294f6e107951f29e25822951c54f355e166c9c05209a4124a8c194909e91ff17c4388854f09b2224e20888ff11264f6aa97c30d100655a2565c0292a5d2b265648aca884354d48598420ab733fd48c182b3232956c6879911f2232412406d804d08522a52acdd21906524acaab3caa51151481e2558b1696274bb4903860125bd1da63b486752f7d2bc625d8b1295972b2c578556181ca020a7b6d5611eda03747b2556181b20354830554b8c1a5c6aaa4c05100a60d7aa99d76103be07640718082aa5f009c18e552986161c3ccd1551780a609a4041516ba80a4ff28a7d38135c53e66100821e93230c341d089909d6f3adc7cc4be18d661ac43568b6a97b75f8421e8a2297a32f6c2cb859b17a12f6e5ed85a117a52f665f48be10b262f625f6c7030e0e2fb2425c3a110952e1e5c384ad16d1316638a957897372e841d88b9a962712b458948c5803a23149ab48cb8546180457f462591961892623c0f937ad311638d9a98988713e46238c5889f313e462284b318853f3e8a791630d9a45aa7ccd201053e3eea6b2c86f355d31763578d70985340e4dde8fce94630cac5184ad18cee19bcdd54acb95960ed45704ac995922b425c5c03b007200d47cc4b499692317461483af17152d266b28b49076a2fe26b2c3b307622d0a67ac7190c9a6a02425c30d338a5c2c31c884d10961d1ca6e883506d6359232fccf50cbd42ce0178031063934c60a68155216533be040807d0ae9197e677865f1a61544e0fb881495a32ba41d78ad095930ecc1d88ac8aa231c041d18658aa07119c2348032a9ff16c42f354f99cea22a2a79c3a92db9539e2dc96baa9cb19d40be97be922717344898760a9c31bec28583e5069d01de03b837aa12b18ecb0d4185863606141cb4b11966269fc5885089a53a4afc19c923aa0ef4254844833920ed535ea6b8242a9bf1acc3d754d784ce09a43a054d589b6115c1f69609358a534c46385c110ee11caa69c3ed2a925822334c707061a19a2a5fc71729366d043a054b980fe575aa5ac69d2e1e55320c4c3bb031152ce1868aa4a95b0a74a53c32515a552963948727285d525e158972aa9270a7cbe6547d889251a61ed8406a8b70354bd2545981f66d92201c485080550c606697ca9cfb0cec0f594b31cf9509e06c9830a70b17c4208938498930e8c624541b895a2d32a09c5951699503635884b31259198e331866133954f66d808b3b07622d1a9ebd83308e25b029eacc7105da2d2a9e8c79d2a851df62fb86fa8ef727742cb99aa8abb165c4ee877b0efa22b4b13401194fe587ca47400d84a200443e680bb001600342ae536f82c21424c1a4131867604c29a2c4dd299a10441a08524a14b0eccb234a0d8e1e277445685970e96136c2bc86630cce1dfcd4f892293bb165c494877b0b2e24a44ee877c93fb1c64326874093bb27f435d870d0e1e165c4949ae313ba331460c8cf12d56090409e83c506be1ce497b49fd8b2e24a4d7186bb0d7a2db24eec6b536450c862f7832b064263cc3044961a6de609204bc097016d24b62e499770d9d222e17698ea90f31d34d414871805a0862410c33f2f4916d6396944088ef1a943ab868b0522648c0194475807200dc83843fd87fa27f441089dd13da11dc4f28475141a) (ReplayFast.packedGroup 6 0x12a49cf861709ee0b1c7c1917501b2006a163c4a909164e7c42280d9098212f47c98f8b0c02338a10ac1a1234e433c0a3819509524e7c30b821512ee0b1c8bd917522da44dc01d833f01fe5f0426096e0858f0c948d7421589524e7c163836d21a242fc86090c9007207dcddc8601100e08521b6c04906e245d48b6985106d90dc6254939f06ce210c1b8918499ff1d4c7b287dd234e33fc12c826122f53d96be4826b3372086267fc4f7234e33fc6eec147219d33fe2548f5f273e21167c8801b237d1f760ca997c8243014c132808280bb1e5c2b8873b0ade15942b6873700ba41fc126826b04ca04843ee8845208e412c838804901ba2f4e01c9472908b10c421c842b2152429a3eec4a909ee410c82c906520a641547eb8049028e00e419f81f70fba3db47b297eb2b2a417a3eed0530072416408d81a50a760b1cbf64121a0fe0994135824d09ee46243ee80dd0242211425f8431087210ac5e9920d2b2a484a5e9c329305e440a422c0dd19fd048606e803720fe099412680e502421f6c31284bf1332377402590e88fbb13dc7eb8f6f0fba211406c8999218a0ca485f4845ac7e3e0a3eed189006e04843ee87d7108a3dd406c8bd29eeb3dd47c483711f093dbe8c4811b14ee3dba7ebc4a9273e10e42159595238d29de53b8327065245ca7b7c03709ee04843eb82c717a726645ec9bb921810b1e2608bac82373a943a9819905fe599c1d586c5058e58bcc7c8a7280bb1e5c39d856d0e6e017408d8bd30356068c7ef9063208e3f5c7f3907100723f6c02387b50ff21f047b74fe79fce424412d906a9fcf096413090729faf12e421c84b11fba59fc7b84f6f83ca12ecc2a8f6e97a76294c0588d9049a09945e9908f20e20c9484c453b8a764164192905297a75fd45e990470236423c838904b06ce5f3a5e9c11b20864164832905320aa3fb40a3843912760db642183708237034c06e8fd680bb12a43cb873b0e6e13dc8c4805d023606ac0d18f5f17a63f7c1b684bf087212c47f383291f6e64fc80f4fe79f3a64fc802436d99fe01641b68fe72206096c86b4fe7ad421f6c7f3901f12763ff27f3cfef1f690db612c826106da5a348704cff933233fc19491009fbf09ac10c82ff07565ffc14486c5071e0ba267fc99921bd2f4e2548f5f219e475caea91a682371e5c27b98a53016046c46c824d17a610e44088be3a3fa0c9c9024bd393324404193832921b125de85f90c5064a431a08dc0d3300603741938ff280bb1cec75284a90f2e15c4396856f0aca15b439b875300ba06ac0d18f5f023633fc25d83ab07225a942458ba2823712a47af84f7231204843ed87c3023625dc7ef8bad0976615483e4977897210e4c2a8f9280bb13dc8c481210fb600dc075805d302e189425f8977049a23624bbc03728e226640238fe68c4b0bac4bc897717ce2f4c0418691049a0994a388d27321610e45f186ad0e221892c0bd18909ee45fc7ef97f5897e2eb28bfc24d2fea45fa02ec4f700ba5a7cc01580b85fe23641d586c504ca0a2c1e082e8aff303ecbfc485b90b61f02c03c4713066006c3e0864510b7216c1fa5037a2c2377c81b4fdf933237740238fdeb00b096c12a91e29bbb00dc6ee4e7d81fe39f2bfdd05722fa466c12a8ff8ada34744b8990b0a31305340a58143218945fe8bf91889d973b3476586faa4f74204946927b24ba5b44879565facbe4202ab0c1470035421601d984aa0ff013cab0505db02e02da7b4d081210a3da483c905d20fd438e01b843913326ee487157f580a6020abf2d28d086a49eabc8c4bb2cfd5b461309732a0fb3e4c1308f88a0bb0544130843500353d96830939f20b2410c7b2906520ba051c83e4371867e0dc2b2fd25d21e64d54914532dacbe4cb42179310acbf10e4215931aac6b03c4bc855d5887209844cc507d84c2006a7f7c7d50fb61f243e19825095a615225bc4c1097a12dc6694f639ec6035406e8fa89ec73e1c06c91949ec33d847f780cd1f0d3d7e7b1907d01b2034c7af507d9f1e03347fa4f6381aa03740678f62a0eb497419d92729a734a3469c92829ff346548cd90c3087226627f8d6d10f9933fe27b8cfe823700dc7f88ff51fbe3fe40a680490236098421c95d4a08f05440a29046a08b4a4c2e292889fc7013c07080829fb3597cb2d90129ec303540678f6094d741d483c907d1fb229aa520d045218629047f1504fa272413c8a490bb2cb660ba80bd19b210a405c520914c9f5f421c87c8faf2c6a021c80c56a98fba0cfcb544fd9a0ea0aec7ec57e188920f5c21e864d083d5f767ae83e2afb319cc342848eacc747d437e9662af8f4f5457957c392ae0bb449f57bd8d866532587caf1161d503665c940d19095ee6b9e95370d221d8448c88752f7a2bccbdc8afaaf7b0bb49ea8b532f7312ecc3d57b7940627cc4e589e33226274abced79d2ecb12ec2568c7c970f5d945c38b62af4f03447fa55b19332432c85e814b2b61506ea0d8af3095a2bd2a0dc2ed28364f52bd1c6a9012d5e7663998b718d95a1eb438afcaebf12e425f8c6aa15356548545049a092428c02481452ebd5e663a996e90f0a042abb8d1612ee242babc8c44b12e102c614f80b09fcb011c7f2578b81a2035c7af5789ab2a10741ef8510aeeb65bc064576995fe0bb45ab575f8076611abadc2a1377d5d5edcc80bcaea3)))) (q (q (ReplayFast.packedGroup 6 0x48923dbc431087249fa312c4f70c2e210c31292950f6e5afc8f647b79086054493e860114d61edc2369787101649a2535c0cb175e0c9426992689087096413091f08c4b4a5406e81510872189401d88430c021edc25d897d95223492421d84b21a91ede30083f5009225f419290ee8c4b054487891eb00922f4a088c753022221548d1918d23524684722919f01da1bec26a95451f3245c43008559853a2bfa088d197082a5afc08844bdaa1a3e6476086fa82231d4cbeb90cb239e46b489d86fb01fe0444100821904c615648c14111a39e46f48bb86170221105636691d680bf01742b8873b0ade15942b6873700be105425e86250f6e5afc84647b78f6e036c12e96bf209242ba3dbd6bf2101189627b86250f6e036cb5f92a521fe4ad421a825f13311edeb5f925c8c4b189428896bf09ce13dc06d825d1ede066420e95b1264e10d49804625ad7e13dc879927b1fb2210c7f191ed2d1a098c19f9228897b1cec8d3841500be01743cb873b0ade15b439b84bd2d7e418225ec4bd275e13dc3db96bf0c491ede28886f9275e13dc17882f52d3e0c9c3db96bf23591ede0cc8acd2c5e0eaa25ed6bf2329105602f805d0f2e1cec2b785650ada1cdc27b841510aa3db406e918924be1b3488192a9009203e421887b7049a095c912976d23f9105625e8ce302a2037427b851114d61be42738199082a5ffc1d59225083a58bc5ec86cd2e7a12ec9848d9926292f6694a80dd0872438c4cc87d72d2242ea25ec4bd0fbf415c3669064897b144427384a9273e4ebc27b9189083a2f6406f84bd218646448c980f90fbd2f662548bd90d9a3fe202fc05d0f2e1cb439d85650ada1cdc3a984f707ca5b4c1a796a500be3df492e91a321fe4234a9e8f83828a6084b504f7da4be3dd636692ba9edb41e4366909090ab463436691a880bf5b4c27b885500be3db48558f6f890e0974b4f83272599121e946926904c2121a7b6c2010332087c1d5954507162906b3381d480bf0804b6984f700be29045358ce3a16e1b348414a6b94d64b6c193969f04ba4a52535c0dd0d9a10e41308999090e43ba520c20107ca0d3c3a984f703325ffc10f83ab04324894aa2860f06260e2c03c966705be025c3c3941b14d629048229016948303743668439208a2664520904e80bf4ebc27b97ff043e3f5caa2966700bd2156b6984f7082a215442191ed21ba486c837825d01b6266421795952421210e855825909ee210a42ad3af20c2210c8bb4487864e5a7a20ac4f7082a037424392210d9a10e4130906913324352243c4f7090e13dc85b87dd84b2210a243c0dd0d9a10e487a82591332420a20ad3af082a45bc366917a882b13dc8cb86cd1086419202fd65b2ff61b345ec405d8f2e15c4396873b0ade15b402e811b00be5dec95841f781d6048428881a50df2024c46c806b090d046e3a998a504d641fc7b2850503563f7c0d1405f8fba01743cb85710ade15942b687370236142402f977b1716185c90b81f704ca41fc20a9327259a202e1928baf0c024c0220ac19732f907de0a8990b03ee105489492d11f9a0a8c405441599c64b320fbc48b032e05443b882ff07561aa4155837d2c5e0f0437b998d274610548948f7b21ce444c88f80d503ee0ce4bf5441584b2215420a92ec90ab054419d83b706e6210442a441582a248f47df92e1067e07dc06a97ea80bf1cdc08d85090c2e048c28287dd00ba1e5c2b8872d0e7615bc2b2856d01d606540d08121082a017c86e91432436478c07f855880bf03ac09084f700bd37761928bae90170964968924d064a202a671c32510b32ec431d8bae80bf642c075875305fe1b14c7f881522123bbc96886fb2f4611b402f4815864a1086a658bb480bf012412c815100be0fd4921882122ad0fd601c8601086a216202fc2ab00be033c67182cf06be108418e81f5102a18041fa8baf10c60c9440b923b258e5b3495f4815902a490a671d5132015046e3cb811b19c533fe0c0803299c7068c4bbc1ab112f05ec1d5484386525a7a240d6a507220eaa08dc7970ae215bc07581210236069404988d900d6120428886f9090f3b24104828905fd120639b80eb0f2e046c421856f0e5a15c40d28ea50ea6043c090873b0a066234240848705fe1b141b6484586524d52421d5451e11046e08d980a8fbb01743ee480b867e202a3eec56f0ada5dec8e54625a73e2664865441581d6134a1b6c7530df6663434582c5040e3eca163c04d0096439210ac04b008e3f8202ec7970ae21cb439d856f0aca15b439b875309ee017428285091eca085420a80e520fe048412682c7108a037427b815110862e2c024862500922e2c06e9309248a10e4a5742c7a0fe093430b819503420b1c88080dd06da037495491f7087200e4c2542c7858e446c86f910d225e04461928110858f41fc12680e501ba0b1c1b6c03b0862612a163c04902a2048406e92c306da00e419282c6882b08543a98f650fba105444b91fb04b64aea44bc25904c2488220ac4f7082a211688080dd028a4a9c218801b1f6910565c580dd09ee054420a8843a23610c400d8f7c882b012420a862588620544af2441580920544254848b01ba5d7c3da84150f8212ec7e3985520550dc6356889686db47844109140858f5f3c06e8625097e51c210ac7531eca33fc072917f0242642c10a91a71bba) (q (ReplayFast.packedGroup 6 0x444a52cc677337527fe0a2815121fd216e3918a149043023cbab411382263b023efc5fb29ed0f3e0cc8195079d1f5e17a82f11599038607080912ee91f4e86186cd21a1105620a91968c834634861917d1cb6415a10ac0490429189646c82ff320a0994362809505d114ee06e81e50ff21fec3da8d2713ed0b1e02482c68903036c7ec43f58fbe4182004c0091fb10f3e53b853a86eb532ca9b4063a0f241ec40a906880bf052c823405d828a67040f1401b85d61b343ef885521a245ec89f91b9001f0ceca2c400981be5e9a002c7370ada15942b7873b0e5a15c402e805f090200141fa82d90036122c0078375079e002403184351f6e338c52c901e801311b427b9101028a00221e7d54508da13dc9548fb121fa05141e78ce30c490f3e0a280492782291c4cc82a122a2422c0cb929a86eb551423682d909ee05441e78009086a0dd40a8848b19c6296481e437582a21d4c7bf81e31b1613dc3fb87f90fae2104b50837506e63dc419b833f067614140918fa11f861bec10d82051f3a0c74192838b1f79002600497fc879f55141e78fc702a2122c671862514b240b2312c48b0c82190c65e990b04362bfcbb4829f046e4d1c7ff43cfaa8a0f3c88d815130250f3e5c587d307f9003e245954508da13dc1fa8753001e46847228f8923525cd482c85050df60f3c8b896b32d390f3e21a860110b602c2007d54508da0fd4312800f086a475a007c4f7219e00ec02481471b3255fc00483cf001e1f04056841d1f19189623690c923821894320864315fe573c65e87d38436642a312c14700923e2c01a93c12b9e5ffc31293c880371cdc39d805d0902001416c856d0ade017c1fa801b0fa50b6612f825704ba29ac8fe401b8ae21cb439d856f0ada1cdc00d82d9086210d4265932685b3390426589ff10160d3c031875309ee5d7c981842f0c864be47c188210a0a1bec67190291ed201e47b78337067e0cec92192df040a0b641214f699016338c814805501063da47b7c37310821fe49dc4f69867e0cec92192df04c60b6430b976899c7021c9dc9b9b0fee0bb4bc7480b9f921b347e2401b901642142658ce30036440c36690fe803713dc0a8801b2249338e7bd86cd1efd202e3a9880b19c6390688e86cd09964462671c035309527fe95286cd2551208685186cd214d202e1a784f71f623de47e48147009226643668f6b1f8a1414bfb86fb00f251ccace8b8a8fa715b424087370fa6132c9cf47d38e6e15b439d805f090200142b783f500ba1f4c405882121a21b3426590ca90434ebc410814710aa132c8d1482189ee006c26591ca90173e4c36684cb1f1d1f4e8e086cd099646f2312c33f23010fd606580db01be035c2698f8e800b120402f805d0e5a1cec2b785650ada1cdc31285050fa63da492f848b2a8a11b43cb875309ee1efc1fa800512ca6c9c37d8f99104210d47d690f723e2202c0cb926f0546529a405cfad034e453440583aa90433e94878927f23d6190c57f82a324ce065c1d5914710170df404480ff13fe59f40b740058ea60fd40a8880b007600246cc87c1000a55fc1e7800f015a10747d34005809200140568f7690170d3c7d290f10df6012441093c1032e499c7cc82a323d50fd68c890c323363904024814707ea1bec7cc916e8fa7017439d925f0ada15bc02e805f1016120439d873709ee1efc2658ebb0fa605443db8ce324fa00ec004957f0f82003c0568faa99c71edc02480051eee43cc87b980721e11ede3db97e490433e9452391468fa73e1c8c890c3273e55848ca46258902017c02e873b0ade15942b687370c4a11b47b487d320f243b49308f6f04b6338a3e9c4f70f7e20840a8908309ee00dc7b78f7721ee43c43e9843500121ec43e096ce9edf13dc4cc978912c93da6b8f848a8c4b120402f805d0e7615bc2b6873709ee202c312907924b643b493091892d4210d402487db133224ec671ca6b23c918962b6856f00ba017c40584810e761cdc27b87bf1042054431284cb24f525964b2927f08524a1a4b2c435085e49e2312c4a90f6e3da44cc86251eed208682b919121865ccc8cd480b819613547b147bf94d6210a312c999003643c2240c05f0f2e1cb43a983e50a120d3c0d58481034512f60a8982282234204b4690f280bf0174396873b0ade15b439b805f0a0a14240ca81a1022212f492f8f752d7e036c95290ff256a00ec024814504be611a25ec7370ada15bc39d872d00ba017c2828509024606540d081110ea618943df880b097a036cbc389650076338c78584350df644a48b0820110420864131924c99c7036c12e81512cce5ffcc25821528e525961a7911922ae1bec41082012486098c10c480b81b609740a884f70c2e202c23680b519c625947b794ad09a6486a7b7c4d325a125966cc803b086a2594c2590dd2736436a4b2c96507e9338e2698ce290175e1c9938f6f2416202c9604f6f807610d47b7880b309643727b7d84b2211338e90594ad25811efe3a987bf19c612f6aa280b30979338e36680db04ba5d7c984803b309644ba5eccf99043e2a462fe86fa8f7f1b3406d825d17b200ec21887bf295a2a425ecd20d295a4b125e9cbad09762e8a548d84b21c11efec2591108c4b1cdc2b6856f0e761cb402e805f0a0a1424091819503420444312875332fa1efc37d8f992a8a599a535c24d2eda) (ReplayFast.packedGroup 6 0x13dc08d8dc92106121c92e44c7865659ec5bd94cb2db24a7208dcbd318860f3c1d1941b24d501be65e8c9d18fe21f4654406384120012001c73b000500160198ec907c5000e00280630a621754274815b0e6e07143c184c70f165ffc0378219049a15bc3cb811b321616443a9854d039e0b7c21196b517c23e0c10f85f726e65514c2286770d1a04fcc5f83371c322fc424080032e7a187c4964e19875610acb2d83fd079e506ca65925927ba463a30fc3fd1f062c3c9ee901b255648cc30f82b316b12fc68c191cf2b72470c30f8b58961f10d421792f8902b4f74a39814b211913a639b84e88f03052c3c0435b80a204dc1ad8efd0df51e16cbb86d289d3001403185d5038a1e0c3c38531098e1e2c0ad80510ea6185c2748123039e68342b7879703122fc440a88ed06b6642c2118784902b048c02886710d02386477e8bd72f0e5ebc76c8e7f102a3bba3c2d9790b721e2c2ea827701061e1405a8b0e8f0b0b7c26580f503421e147b48dc9aa6e532c9664bf18a62056cd0681cf038a01443a98bf102b601441ad812111da03ac77e4bf1aa5a1bdc5f8808301d62c3a5f8d6b517e22964dc24bf180f25e8c587c3ab034d13a60028063038a1e0c26387970a62056c587813f09d21442587c051031207147d04785a836310c5e98be1161e2fc23c0c1511ed9131e028875307ca14241a781a502161cdc3cb970f03120eaa084c14b02a24232037c02d040204fc391836080c700140ad87810e6e018c09185652dd1018e2b280050f02056cb748005021213a407b802d00c61e047c997ff32161e143a984f7039a0f241e1806f1f063e942b7984504323d94747807909a63c2cbeb84c71b925a147584fa58f323e861d581a49f27056c1f2834f0aca5e623c0c56500c61cdc3c085092ffe048c0029a0d0e4652141b093731f31000e3db928d24ba4a0c914804d0c3e000a750d50f19091e06031800502b61d4c3c097ff0aca1cb43f28679308a04fc53983608f03018c002878108020fec75081a32cce076a750c3e5069e140c028810902f23e4c01982011d411e061f2834f088e140c03187531f42068c10f8bd90f024ed27d0c3e5069e140c031800502b604240bd8fa12e4660647504fa180c6140c3a9872317b13e760a5946f344d02fe7c183f5239e56e48d191c31fea33540049183006e0534217861f017d3e4e0ad80510ea65c8c0bc872320b65a92157c297055e28d27c7c35b040a092a312da27277a5a42195c6250656425c19492009f0f4ad490d8329215d3dd619492b09a8304f43ef40c3818641824d2d057134a463266ad1cd1fea127c8e1462586560c9c192906e8b0f204490244c3a102497419491ec83ef1a4434a9a3e8187468c194917680c700140ad80510ea6153439b856d0aca15bc396879700c6185c26196c30fca19bc33e86ab0cf21b14211810b027e06245eb8ce703ee141447683e30b0e0d6c82d952302f2076c04880c3034e020c1cf827705d62fc436988f111de1eac66a8f8b1a8224747c482830c4a1eba66acb7b23ea2eba5f8cce717a62e1c27c8283079e3e2c48c88c30da22f7c67d863b336a32aa5efccd519650f3e63984bb197107de2b6856f0fca19bc33e8bd702b615943a98679021604fc02883cf03ed2f5e2488489016a134a0fbc189066e15bc2b681f71f192dee5e38bf117be21f45eb491d96de2dec5c7887d170107de26584f701c2076c0cc81f71e1259ec065891d2e266cfc195491da75e3e1a1e7c7e50cfa19bc25484890ade1594028815b0ea61f9433c810b027e06242b687e50d8a13e45e9830d0cf25b0c30b8a73120e0f3c0d581a3073e05a448e43cf8fca1b145e9861719ce12a4b6180e103b605a40cc83cf03ee506c7ba90452f81130e0318565000a056cbcc96e90dea130a54ac14b152926e64dc8b8680c71e5c396856f0aca15b439b800502b601443a983e50a12140c1a786fb02165e6409f835b2e72521430980631f1b0eac0d54f8b8e026c7a7c4cc3b18aa313c43e8c56923b339c5f08bd3170e13e4141838727c62474c308d412f661896cda8cae80c70cdcb6193c332de0f9427b96d301c2076c0cc809320b60fdc7c18625244a623406580632cf63e1c7b497132a6e0cac19498672ed13e1e1e796d92345018e0cc8bd3079e0ff4baf941b28e6052c031432ba3f24234195929c9f0b033c81a4f83809a012c02390089ba310ac6e8853a9ed71a8cc624f63806e00ec01a8f6a95230864b4e8a9093ef0d1c37d868313ed3b067b18ec09eff4c3c21493029eeb2f4c27c8f75161f0e841d18b0e9efb468c12c91769ef701347f24f79a0c246d48d19177219644ec007c25d001d3dde8c49043028e4162572caf115c93dd65e984f9170e0c3435982830da26a1c1c34f7187ca0d3cc0695989edf093412492249ed349a48f6881524b927fe7b389fe8f7f0b643df4f67828a054487686cd2205202e4058fa49ec7036c7b14ec19ec6037c06b8f8e9ba303742e28dd128e5396e01b8039006a3d9a6cccd99264d39260739b3c9c8308141ab831c9b33171499a4d8b9c926dfc57f49b99b1612b45fe8c85174a26e46174d8b969631cc5fd8c2d13722e8a4fbc2e5285510ae21589f686730ce49509113067e48f219ccd8b21fe0ce48734d8b86760d049194d2788965afa5c5d0512d1a42f253bd09d2d1a))) (q (ReplayFast.packedGroup 6 0x21f456b49358d5e3432001c73b0005247613f83a52c1d1f76d8b8032846b08d4cbc477d8d9a54dcb3197688a930e9c579411f8656047a274cbd309f213a4a6583a11609121e8f39259065241ea1fdc81117c641ca1b6c3bd2c7908e65fd84bb180908d629696c2844f58c41de885a8237046c08fcba517622ea443e8baa8237046c5658e7e823724747c5870112361eb408d8b6916fa2ddca748b6282372d942e74003890e000c2ef81650ea615340f8811b0b2206cc3c587830f0e16e42dd8737023e17e4ac78d2b321665e426981ef0472048413193a32b2a1074b3a82370c2e0f7c3ef8227073209e433b8bd703ee5e8c11a836d259a131cb9e999d2a6e3adcb0283fb15a9131e83a90f287f70e9c3808af515fa2be473b8afa86db4b341b6829317210db6a9b8ebb182d0a4e1d38ae2846b2f4c5c386b31436506c26383cf074e5a1a113c19d2f11047e00181650bbe046c2dd87370b721e1c3c1878b037a06cc0f884870ea615bcb3a84d31db20db411a822705260ce49ca811f072e65649fb411fa72e014c2a684f707f60b942a4828d1d921f7c01980f7024659ec195811f16f61f54a6587e122124a7402192be87f74e5c2a6824b0bfa081437d96a50a0a185c58942938b7615bc21196750b7206f40d9854d09ee0fecc7f82df2ade0b942a4829300a61a241468509024600121fdc56f03661df41cb9b1907324fdc33b87dd2b3a3e6403598c507f65b023eec27703de4b344d4895f074e24d23bed2cd2996303230fcbd930321df2149cb8b14ee0a4ca65837f1f110a4e84b968d2211089e00185df090e046c0d981bd0f161e0c3c385b90b761cdc2b796751db20db411a84230ea60a4cbff82df0fba089c1cb9b19030a0e64ace8f990cee0a44035969726e5089e30f97ff09ee2f64282850308562674a65953716ba330461f8c5f198e0a0c113499da44a54ac83b87d70d9a266488847dd837a5ffc16f81b31f4e1f741cb9b1907325b0479b8f990d126caa3eecbf1133a187eaa289b88527000c2ef8487023606cc0de878b0f061e1c2dc85bb02ca1cdc2b796751db20db411a81f10ea63ec40299395049a0a4cc7f82e50a920a3476487df0066048c2c3cbf109d2532c64284b319710a4e27b824b0bfa0814d8c86fb2d4a141430b829317e2161c30f8ae5098f6124877429397262fc211ac1f109a61d4c2a683372f1a0d7c1b19549288a0c54bff86f903de093411a8293259a532ca9b8f8922920dfc939429389ee0a4caa2861717a614242c38be70fb90a4e27b84c717262f4c0d4851101660a4cc7c44c78a12066c24584c69727161c30f87dd15cb5f04a6584b31a0e18ec6854587ae7a1f5c36684bf0b0d1f76877968d20f50db600185df090e046c3c587870b7216ec0b287372cea3b642b781f109a61e0c0de81b30a9a048417f830705d20d7cc7f806b04d6152433b86830d120a343098ec906da048c3ee833906562e645c98b9710fa2e523eec35f0bbe13dc5728bf10fba2b9ea6596688fbb477c83b87dd21f64a641a0923095cb2fc44cec99d09662ff24cecc2317f226745738c272c26307250dcae5143612cc25d8c109437308c6138a1b18253b662b781bd036616440f88165073e06741d59b191f4a3b641458eef05c93b660f884d303c213dc17f824b1f660ce47db820b043e55140fb8ed91f7b5cf448995369f6f0bfc13b81ef2f86130c4af4fb39f6655147db820b1d613ede17f8fb09f670bfc10f8fb184ee07bc7d6c9d3096627ca7d3c9a10966264a7d2d54903112c4e195806f17222cd45ce83af16253e4e19c8b909ddf0484be24e8f867230246018c0110fa2ff25f3d4cb079d2b2e3488f8b3152246c61b8c33186a1eb42c985ce82371cb42b785650e6e1d4c08d86c132f265fc181841d07be1f7a08dc0030bbe15bc0f884d31d1e1cb4cb796750aca1cdc2438eef0236066c0c880e103be0f0c5658bc7978e54dc36694cb25b52f1e841925f24d6532c1938bc709662f9a08dc1f109a665bc08d83c9078606c46e4c1a90a12122c4dc8acb9b924a2208dc7950cfe632c21181f109a61e5433c996f03e21d4c2a68b7502363e4c0ef81a90192141456586fa9f2705a40c781af02fa3e4c7b694cb2a6e2dec840832724b93e4e0fb8bd318862e1c1868283079e532c380884682371e545ba86790cde65bc3a9854d066e216c9e2835f06c6552410297ff285a1be4806811b0352142426392cd299654dc5bd91ed064a4972263cbd3170e506c1e78bdf1d7662b4579411b849a13dc0c7811b098d3db684b92c725a2442496790231f763da621795fc9ddf000c2ef856f03e2134c747872d32de59d439b848702ca13dc1cf819f03260674c0d83ab0786588cd8c83032a66092c33f8b7504ee0e741058a7307ca5ee476cceb106720442758cbd3170e0f3c3809b1f1232207c4a796869d1f1cb4cb782fe880b140c3ef84049cff32146518cc710fa32ba5f8cba509662eb2513c6910d1e3302496cb4d05da2bd2476c7050c06681c45f461fa3e249bc19292608b0f2044839899921c113a693586cd0b0d121e39b8003037206dcb6181b5035a01442ef87530aca15bc39696750fca07bccb7867f0cfa19e421198452e1e062424385050a12066c47683e30146416a243ca270cf219f433782ff075606a424380b317ae5a941fb905a890f) (q (ReplayFast.packedGroup 6 0x6cf4183801b017e063c0ca8ec1101665bc5fc997f04924894163841513fe349408fcb97208902fe037872d003602fc070819b03ad02fe001938900de0584396801b017e65bc0648027024d02fe05f800319de20449c4806f02c2020cac7936f0e761cb4d9e8307003665bc1e48249023e4a243eb83f5a24a4ac49249035028e374208fc48b2836044e80a8fab24fa609c94940bf800601bc396801b0ea61e5433c944080df01bc0019389023e070c05f872d0036038439d81b115ae1cdcd9e8cef060e65bc1e48b990492110491282c7082a120408983fd172a078c3fd8d392e7a3664217930c8227120408940bf80061cec9c4806f023e06c456b9b3d19de0c1c76087970e5a1cdc00d996f0792071c1e18b990492110491282c7075602fc0898f6d07fa078c3fd83751a71044e56b8d06817f489405f83f515b2044c1938854823f047c001872d27126cf4677881100361e54337867d09d2056cc2f808289d3000c9c49b3d00de047c396801b0f2a13a4362999a82272b5c9128113017d13a633e866f03225b9c246411f80064e24037811f03621e5c0ff824b87863e3208fc003271201bc0ff8cef060e1e5c39d8737003615343f296c30cde047c0ad8575088e4dcc110817b02fa0eac4af41ff812602da08fc003271201bc00d87e50e6e1cec3cb866f17f24e246778307367a5b9c0c9937302f607fa037c24b00de000c9c49b3d023e2b2c1fddb551eed047e001801b0e6e1cec396879700de092c3c4811f1826000c00d87370e761cb43cb806f04961e2408f81a28607122c01584652ba5047e9c48cef2dce55a4b01958f33020c0ccb78307367a1534245819f178e088408f424b80de000c396801b0fca19f43379389367a2dd424480e12dce076a0ffc22109d20cac6868ba280df000c9c48cef060e1e5c3968737367a006c3a9806f0f1207fc05b802b00526424bd897a30432185a0ffc1a9012b0c0c1d5406f80061cec3cb801b0e6e521c3f286c50cde5b0c9c48cef060e6cf42a680951dde0694b73937300dd0256a4396c3073e0eacb11824b36322b9410c8bd31d62184ca0d8bdf041e299a00dc0030baa4e24d9e801b012a07fc9b78195091507fe00185d50f2e006c3c387370e7602540bd83ab271233bc1839b3d0ea6309c1fd8587044207fc2fb98f92c05161e1d5832b176a2e945d48ba714ba2eb21fdc5d50b0e580c11083fa8b0f1e1c2ea875336aa63e40ff83fb97e20eac1fd40958006006cd0c80030baa1e5c00d9389036605ec1d58f088037000c2ea9389367a1d4c04a801b26de3ddc2da44c78342122a089cec1139e1f4a00dc0030baa1e2c3c187870e6e1cec3cb80950b0e06940d180b3271233bc1839b3d102216443a9998115ce65f408997bb05561dc41d5837d06da6c64145839d04321bcc16c868d00362b5c3df84c71ef2036c0f187f510a60edc974401b95ae2fc400d80dd03c61fd442983b72411006e00d89a495cf056c2ba844714b23ddcc22813f318e0eaa2c3d38919de0c1cd9e96e72ad206e40de958f07fe161a56dc4650145161e2458a59033e0e641728a15049208842c3832b1d750fee11386cd07f5089e5738486812b000c2ea938919de02541838737044d20565ef83cf16261bf46359aa718c5089ed9e87532f6216d204ac0030baa1e5c39d87870f061e2c113990f000617543c587830f0e1cdc39d8797044e4e246778307034602dc04a82e5271233bc18381a3016e00a4015981f32f209149128f83321202540138f09367a07540ad813f082a50742ba8337318e12042138e191029089e9c48cef060e6cf42c8854d2ad206e40de958f0b72089c05b819f012a0b9450a824915b6339ca0d9274844f06a41d5822727ea6c6410c824716ee339c9048bd29f134d847c494548497515cd8c824a95cb492494492e9264a0ac45724f89affe0f727bdc04922413dde338868109112b6656c91b09ddf55cc3f240059daa595c0024ed9872a0614af54ebb86be3e4a73fc683375d339e17f8b87283625745bdc2bb2455257e26584e90656257c5bd8eb7299249a2089c6f70dea044a625c10134192c4e1e784bb19363234ae58cb295b74574855912525624b34924928901f6312a408c06d00d215d2037cce7102201bc95892cd21560c9c5894811879e2f7c56d8c4317e20e8c408860125852b6e5ef979d2f8218ec56d4dd1867e00323e9cfd707ea1f4c02495389a1b2e945da8ba735ae2eba685c2c90609341e5ca84bf096231f2613c1ab036606a2611cf531e666d145ef4c1d80923dea60bc53b161e3492609c0e132f92fe636287893335202e01d803510152f8e22383db0ab52e66ac79979321610740188242947b452c8228a3d20292e5e06d8b951ba22c3c9934a67a10647bc8a5925f14ce48aa5cac3fd28e51efe5ff8bfd180638a460642d98f7e0b648f2825b24c12e4e7e58a352069105620a91ca97174dbc0d14b7d84e641fa4b1c96312b92dde19c8bfb181a3014b028c0284730ebc11c4b1396f62eb45d28ba917561bf473b44058ea60f241e1840495cb2d945b48b77170a21f45be4adda51642048098fa9250657f48794adb897631ba56cd18f0d9a46b23eecec90fb92b5e02f8f76888311042114acb82b65e6253bc753321665e49d193aa94370c5453149a984fe5eca4cec2733191257e56c8add15b6) (ReplayFast.packedGroup 6 0x5d0433c810f09f25b7c0bc800489f319e4afb8480890f19f42008bd6884325dc513873d0e2e00f40e2801b0a9a072c0d985b930f20724a4d879110222b5c2208c1d084233bc9c493e7297e09240048e8f09f207fcc77860d0ef9108601e81c5144e1cf44bb81cb036616e438b801b30f2526c4088571089e25743c881990cde1dac21081c9088230742a687170f22002433e8ad71022526ca2a94bf049a09a47478d0709f11086049854d016e05ec03c823904923a3a113c227084241ec92c848721de489c8f3825930fe0534b544811a9366c3c408423984722f9ca0d926489f346747fd89ff21a600348c5423989f208e45c34345868a1d0254ac6910e0239da533c07906f5289e4bb8717003661e45138cef27ce0d6a513c71730f254242b8895d06b525de00d8717007a072c3c8866f144e52544bb4a27836600f62d9803c939f0fec4e7453b8a76349460b8f7e93ff46ac869833f2315273e9db98a30e8126f630f855a842b6d54c7c403d842a4e24d9e803c934f48bc87c935524c5090e10182428fd71fac91149a5aeae40fa01ec2150e2e006cc3c938919de0c1401e85878e7a0d6a01ec01b007a0854a7585870e2e61e4bdd8871134a0f0c7d081610aea113c3a049a58e2e006c3c881d502b615d422398ee90e31c5cb7398ef2ced161e01e82150b0d1df668391f3246d161e00d85871716122a2c3c7172dce57e4b3b44e98dee1bd478244c781b65e2a10ac03d003653ac2c887530e2e15bc2b89879098e161c269877d0a1214140918f7709161bec0cd97bb12ba0024c7799850f2204341e18e410c3e0c743ef82150046607c0418637049a13a439e967110e2341c0a28151220921c68d98375273113a600484e907fa4cb4c25913521f21b34895477d8ade00f400d84c70b0e134c38b98790ae253ac3a981a503523a94b3b81bd037e2574337867d2c722f5ca2a83e52d4a3e642698a2710e22fc44de953729961df22c3c0b503e2069a263c5710ade1c5c4d284d30b0e14242634587a9d63a9442a98790ea61e44337867d16ea1224d08819f2f765a941fb99f30b0e07524d2c71729d602d40f881a30a1212043c8885587860eaa240c66f346d002624080088257051c1b9883f0fc25f4c09580ff20a11f76944885501a240d2398c03b0072482a01ec7170e62006c2d99879099633bc9c48305007a05843ee403d8e6216cc00d84cb19de4e2438b9879060a184401e81a48c23006c308956892c72bf41d38bac92bf59fc7ea485b9c820c7410382e28e6315c42b7856d0e2e00f400d876d0ea661e4265885b075a06fc0e881d30786069c0d28505024625741ad91d90e7a12044af87311c8221524afc4f9170e2f4c6d583ce92bb03ac9f388ed80d60c0242dc56d0036132c01e963910b521c681c916325a64bbc947837f3761216e97b92dd22d24ca41bf84f890ab0fd4944481581d60c02408c90510b500f600d803d0e2e61e417f47e5828a3f54671903e8e630d6c799873082230974a39403d8222058400d85b3099600f43eec5750c23113c1add329252e1b3499c403d807a006c2d984cb265100f63a981110a0a1c5c00d85b302460684c3c8161170e00f40e796e918960d6c2ea403d8b66044400d819d0e2e06843089879170e4a5c1778fd522625d7c01e46118036476200fc0eb003e0c0225bd47502e104460888717003661e42d98cef27120c143ee801b0e2e61e440887dd022216cc00d871730f2164430881d107920f0c9c4801b0a9a068c3f28639089e1cf42ba84b72a8602dcbbf802b0052607ca1b44b789964a5c25b9125206a42ac8e5915d256203fc06883f530725c1c1949216896f12dc5c384f90d960bbcd8390b9281a48b47ce89a717e11f96677871700365452308c01b0e2e15343c881d50cde056c2ba86110996525440a93288fbb16cc38b801b30f20444ab496ad0e2e16cc00d84cb30f24ca4a0d92968fa7485c7ba90aa8c83187c13788708a2309bcace44c381ca0c02088c5710ade15b427b8717073e164400d98790b72132c08883ad037e074c0e883c907861e3417f83ab292a5e24aa181a30d1a3074202851109ae1f4c31c873d2e362b5c83687dd20ba545c12686510c821f9424084c310aa5da2261c4c32cbd1f9600487e48c830bfc25b86408fbb029417f80790926088c3ee9297333a4d64be3485590aa68ec5a38991166921561768ad315d651ccbe383eb11d91f968dd90611efa56c23eecb8709f22f4c359941b11fa53bc9f547d3983a0bfc265951509d23f3c12684810fa64ce458795b12161044600d871730f204440de88108c832b5ca0d8d070c811f4e215941b0fa504462b6801b0e2e1e4433794950cf215c43a9811103aa1f9408641118e2e1e44337949503ee19f433f949b099661e427b839f0b2207840cf81b901460eacb129b19073a0c6ca6b830914e60f940888b8717a6215431c97b70fba2f7cce8968690ab1d04a90836b10a9044617f8fbd022243cc93983412451215617f84b717a62f7ca0d88c51f5d2046bdd81a28fcb58941d547d3952a421a3dfd76518c612cc63546f38ca2020a2eac96312ba2dec93a45878216416c09f44e9a3ba46721c2cc31192a2bdc1c28c8e817f09fc152406f8df20d9200dc79b000601bc9e6800319de20449c4806f02c2020cac7842725024dbc39d872d0e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc47b4b7bae7a6e442cb999c89030b7cacf956f279e4f2c24080310ab51f3e39687370996112cb5f96b50f3e1d4435385290df63904ace86132ee612442408633313902be3f187e729621f3c05782ed37792dde95c8fd125e640ec0a8971692eb3eac949901512ea4a12589da23190d12de85c91d922d203ec04784b7344d2b2e8338ffb21a6476c8e8968b23912596880901d211e4aec9568acb2571004e80a908321ea4a4c9428965002526e680a9289250a125c4dc4ae7a562078c3fa87c90ff2097425e8337079a0aacacf903707fa5ac48178ddf22b12b960cb9063219e52748eb8c47234d2b7680e8ce31f692b6612e84bc959710bc0094405880a036c0688ff6880b41b45398b95080a459c217915a880b101407d81e330721fd43e4965d203a0ca48014a73a27a3fdc9d295e2880b078c5ca87f5080a1f24b2e8fdc944f3fdcb3f8f909373497c80a908325124a54023965d006e3fc2007d0b9257a4a5c89892f722d2003c911495f92be40fa4d3c48b0f7e269a422c6cd2f2240f2302d7030c091e063c0810885ab0b549d042dda566492c8569219108a449a16bc3e5069e0b7416b98f8914b4ff4a0288a4905b20b40f546418c8245724aecfcb0d9a3f4a1b0d7ff2b3a0d82482c0dd01b64522438d139227e1b3489d435983b6075c1ac83cc902305440a291008faf1f5c366912f25ea3d9c95d8e7d0c811f5e93a925f229643d40a88e7c8efb131c81d92931fa24ae48ea815119c5195e9b396668c83452c36691668c236e4450b87b728e515ce5798af915fa553457d4503aa065efa261d0252cfe3f02243d6211e7262fa202c435085e42821fac0372a090e1665d8afd186e6874602424badf21b4a11cc68f0d2a2bfa113c35f30320c7413b974c807b082c4a7401b84964c32002c0050036241401e40e9809e130a01ec03d00360014c0e8c4b0e2e03a4070819b032a075a074c0050036554401e86790e2e05843a993b701d21204284812681d31d4c002801b2aa219e401e871702c203a49db84cb0ada049a089c14519c5043e26387e482171df48ec40e981d2001400d95510cde5254aff83c32aa600f42f4936f0756069c08781c702264a22074d635000a006caa895532bfe06c401e819d07866074337816101d2113c08581f30ae9042ea4a856d1b9100f601e815b003600143a987172bfe5544b7486790215046e40891d480c740ccc7d9040807b006c002955305fe018c002801b2aa6046cbdd81d702d2554433e95b317c257fc1e183ad007a089c254844b2d7e1214076856d0ae662841fa86390e7a545ccc08199047254dccce97c30d223c9436783851c0223c21fac063000a006caa9811b2f7600f411384852b66110485c933923b24a5c81f9131266e4c5c24380db0025089e002801b2aa21c5c031955302365eec0eb875301d21cf433795ff078600f4c0e95b331de52542f480b50332043c1138cef049208e2113c73d089e13dc2b885032a2e1904113410f8bd25de4b9e40e980360d6a031c0630036046c01e80e903e621c2074c44b0bba5afa031c0630322046a069c0d301be4062031c0050036046c03181df078600f4a7584f701d20594aa995b30ea61c5caa8856d0ade19bc33e895d367a067c5eb94550a062f641ad873d2a2e195c113824d2e7a1f5c1fa90b9226212fc4cc403d80360014aa9811b2f76006c002811b007a101408781ff03ad043e0879388880b001408d801b01d200f4aa9981103e633bc1828610821f03b42f44063aaa65eea01ec0050036554433c87170ea6046c070803d03ae043c04985712aa615bcaff895d0ada5afc33e867f0cde56cc22083c309ee6074a4a819900c61cf400489b92da242c495b832725a5018e2b787172a421d04a8a84052bc209b40358a7300c500f600d87170ae20014aa9811b0ade57fc4ae81e12cea06c4c0d8005003656ccaff83c3075a15b4c0e95530a9a00f24ffc0d50159269e9468add085e4a0a4bbc1f32ad1131e2638f60920b554c17f4811a38a127c7fb4239a4e2421c9318327134d046e08d81ab000a006caa8866f292a57fc11c838f07551f968ec92970efb1f948984619829605148264487886a10bc97e442188426014084853a88433e1cbb8437582960544849424b893e40d211cc1a30237046c002801b2bfe07cc0b2871719de55a4227874107920dea08dc01b000a56cc38b95ff2aa215b42b7811b0ea608e433e866f17ae3714200981535fe1d0211cc6792d4a120208dc11b000a006caa8866f292a57fc0d8824a807b132c4dc803d06ea4a3a08dc005003657fcaa8866f292a606c2b683ad2aa656cc2a6981d0786068c0d481e1073e00f64dc811a800b00f40028195047200140b084210b664dbc2ba844b0915108611c80050a1200f438b801b0902072c3c84239800a00f40818161024e00f40e584210e7a15bc00285050a1215b438b803d038a006c3a9949b10221e4433786790d8a525437d81970c32528c24384cb02f608e4b3846198caa567430c44218842006c38b856d0f221b1417f84f989960d6a243c26f2d3910860e5803c848f091c4828244800b16cc210844b2d7e1084002938936790016002873d0842112c38b803d0036072c26596b529361e44a5f93a7090d0016210801b0e2e1d042b8803d08961d4c0e584cb09a65ad4a4d879100ce) (ReplayFast.packedGroup 6 0x89e05a85270a5e0fec37d853115ae15ac2b4852d082a19046d0822703a63f8cbdd8095049a5c9c3eb82319a0e12cc4e84227882a14c456b852d0a5e149c0628c1d044e184cbff87dd244a62246834227b1da2f64012802f0106390413b410b9a4e003e2b2810b1eaa042c007871b1eae5102085c00f0e6e042cbd896db0b69047e08f804d1ef5047e408811e840f1d44a20410b89961594085412b8716216c1ac410b801e4f34724800f0e36034c0ce812b2882131c7098eeb1d9a051c085412b801e004c095819d1c921e7c9e6997c838b19cc3428490825715943a8871b2882034edaa8bc2801f159400740438e4265d2007c0d3009e010c0098569025613e40d181bb036a07bc137800e825715ac2b480d30256010c009848b040e06ec0de81b5015e54ca069c12b0086046c0958043002611b4994989f21724af494b8fd522d2257c06984b1284e00dc12e814d297904ae009812a815f1c6c3a0865528fa02ba095d751034501be3e981c48087081c39b80132ea2010c0de81bb036a01bc390879516ea04aa037c2070086038c0da81bb009e5d4439b80130f3e1d9c2b481ef00de04ae32087bf012b44949749327256203fcdeb406fad8e2dd40d68303285a0b840644043840e5d44b6d8737002601bc0218051037204f429a852b02723bf437d809532de5b0c3ca8f8f16ea17545c392e925625c0492440958f3e1d9ca00856930320c740f7820504ed010e103806f2ea21cdc0098515012a5d9411a86cd008502569749289224a4c9c958825f067604aa037c207037e01bc3cf87210f1202520ead8ed2ee613b42a5406f840e59d43b38013040e059439b9751037e06dcb6d99b1073e15a4396940103e201bc1138a830462269c4ae81d516f64df41c2823309662112119d035224a4c349938f69215508c602a8529250213a437d8bd904ee0d5c1e6852925021f7c5ec841f046e09da113d5b5306e152a037c56909165b1c5ba848f07b263b42ad8cf52ffe107c171806f0a95081e00981a283ab4c9494986cd266907168558e0b224906b67248a5f09160f64c7640c583aa14c40ed40138332065c06281af0026225caa1871b0e825c6c8ec90b9257a3f54435922282371efc994410b9b1e39946718dbe818b159400980c50b7651943379495112d03160be80c4815f5dcc2a540439fa644bc81e90b725764bd4057804281eb3f5485c903f2262258447b40c58ad615a400980c5021601440e281ad0a66066407a8083023611b4985835b0caa5c6208dc06312bd042e0c980c50026066400487e4818b15a4b5f8013367a132c23680670e360e7c06281c5027a208c1c8838512be48d499b40c58026132c2369b3d01e2032c2b496bf032e145408582348027159400980990382071c0d781c90a2a0314390996f2d861e5407080c90cde19f403c80cb01ce297c50a82490e6e10543df912506720172062c013038206bc0cb8099038e07240278177033205f40bd80171c921e7c3b387510e5a15ac39b8569009e15341cf811b0df213b429484ef27e610547608ad7040e0314144959f010609341188209058e0b8410b8dc508123d8c29d8d99208a1b345878b94840f0e7c1c28d99208a1b345bd877c8237013c2a586fb02363d7418e8f1106be0b5434582db0d8d046e7608ad700620c5410382050402107c72d855b2dc6122c20a92250f7e0e1430882dd246a688a009c193032e05f42b2871b0332046c39b80f50c1e15ac2b482272db6070c56b838f039600240bc82e50df214a4ada841500260d940298083046613ba009c80b183a12041e599791ede2e5c0094481879a567c24082d994d60b62240c80b183a047e08f853a85cb070c1c781cb19c20b9400b80830df6120485983c906ae1e7c13b95771f31183e0cc856b0e6e15a408d82272db6070c0e580f516ea122c17286f909da14a45f198ed0c62183c33d83c536160d9233dd6c716ea0e3c9cb82e3079a1e5c44b42e599c2152c04183d70901089e113852f0a6a0772113c56b0e6e15a408d8177033205ec07a822700a214ac04182e50ea61f3a172c13d038a05ec3e7867b0d0e0b947a78ec715923c0a3e7c17b1a821202113c56b0e6e15a4a6780090a2a2b5c0ee8c1d0b76149c4b296db044e4ec49f985f90cf24ea478597d71cfe373c7b79472844f2b5c07a8009044e0814029831d01060cdc12684150f9e2b6456e47cf80121f3c20a496581ea0fecb638b752fb21bec1138053040a3b54a05879e8237159408d448180d605dc0bc801700661bec102820104ed01be03783cc87231d5c1c8931f0df5046e28a811b0b2260242dd852d039612023e7c05d097a43b2240c72d0e6e132cd9e80cb08965afcb5a84a90a9a2b5c236839f02f608d45728add15b20cdc240877db7220e149ec914e8237132c2369b3d0196112cb5f96b50a2a05ec08d81c3046a1df48318f911fee2e2c867477d88965afc26596b5367a032c0bb817b00ce005c08d81c30efa1e5c1d5477d8a2a112cb5f84cb08da08d439b9b3d01960e7c3e7896515b21df419b8975870a130e91a8b12846b3eac87a90152106615454088f682371cb439b846d03ba533c09e8481046a046c513423592ea1cdc5bb84c3159208d412485d52e7a504ccce4ac996922b241768b710b3a165c5b34b71970616545b844c3a04a130c24f92e29717)) (q (ReplayFast.packedGroup 6 0x2bc0cc81770396131c25b96c71b2a286c11340af85fe0aac28a80c503460b4416283c511b20854126806f08560e148368c1d15ae12cc26094710f4e1f6c3e480c11fd6400c7ed97ef2039029e0068013003e1cdc38d856905fe0ea43a880a70a6614a4a6782c905a20f143ef80ae814f03ac1cf800d0962004c1d487510e36510400f87670e6e1cec3cb80c302f266dc17f80a703ba152c24084ed08d5029e0068013003e1e5c39b82ff01d60e7c25883a90ea21c6ca2087670e76030c0bb81990ad20aac295813d044e1efc7af80e5153604247e590351726029cdcd40eb896200341cf801307521d4438d9441003e1d9c39b873b0f2e030c0cc856905fe0aac28a846d091e122c5ba8461080e156cd40826b2ffe3d949e1959d0a566ca407283851ebe12cc25f8a270b8a42d4989903b06b644b2072cfcb206a6154b409bbc81870bfc15587510a2a076c9bb81a326fa0b2416882c50a6603acc5288d9012e08547c1906d049a030c1c284b30982039483191a7029a29ca072c5c5262645949838a9d2075030e8368f83018603947c28420818733540618ba481cb04246cc903505aa033c3da87cd2fb6457200fc00d0e3615a499d80e9001a004c2b4871b267653ac00f875128820bfc15584b10a2a039429881ee81cb003400985690e36075499d94eb003e1d44a2082ff055612c428a81a301ca07be3df83fa83ab4cec07788ed3579059617f875109f2528c3a08271068903d623280c88027159400940e5832614cc1c840af8c662ac2007c405001e12cc66d4013802612c429d996d0f3e046a009c4b1001a004c02797df05fe0b4c16582cf32da1e7c057852f2f8a072407288d92676020440a40e5afb2122c0d1844702c22df44e740af8f3e013c258800d01ca067c0da848b088e6a4c05781ee81cb1e7c258800d01ca0664bd581d9133a14d43a040e581ca013c24584470e3615ac1804013896200342ea801301de05940cf819d1b8a122cb63844702426e140b284470e3603bc0908515036e06fc0ea98e9278603d22eac00d0f3e16d6cb682fe8b0f1184c8e40138962145400994cf018a06640cb83910a6203d21c8d77900c631f2009c4b100265f641c8852f0396161a009c00d01d6066446c801326760204476439189625de4236800d0a2a3d7c5ba848b0a760b2438d85b50386065c0ea98e927862b2c30c83908b6b1c6cbec8587a882068a29dc2ff00190e461c881e489f30b44164863681eb40fc98b9329092e03d2263c199091512de33e866f333112c6d67800c89030b14168868a88271a44c398a8e880b12ec0074403a04e0ac415a900e87f742c46149bdb22550fe69ec9b832dfd0f661e88429082d0e463fa87f70fc252c41c89855025a3fa21c8cf7311ee3e021bac867082d0db62ca974686b723dc20987e686b3096c130922504364792096c7f50fee1f84a58968902590d5e07f97a0863b416c1b143038d5e3a6201fc0b3007d0b960dd92fa85c7099468540b181ae02c2170c74d32d104c60a2813085bb1a5444542db8d22697a16bc2511555093e127968285ab10e458742778e460db2124c25d108508d613795c484671114201420588c20fe20e9c26d043104e638d8a78821f16e46ea410baa92298a083c3c51eb1034e35b88ce812b0354523402f8eaa3e6a010c7252135003e68284ad19c90036007873b0e7a0d6c7248095001e1594c718107020a009c0178021279a1cd439d81a1033a065c0b380c5098e5ad42658ecb06f6034c19b923f069639947098ead1b7e051400640958216003c39e835b1c920252085c73b001d025600780950e761cf4ba8835a812b0254007873b0b0d025622596bf001e1cec08584c725ee3f5485c91d9252e025481f410b8346003c39d81c3021d02560a59716802714bc29a81d6801f003c0d0800f033e0254007810b002615a42b58fe323b20d6c85c92bd04620dd413787eb03c5038665d8c7d0b46329a009c10b0012004c04a80e10a9a0e7c8ec835b265240fc85c929722d20dd431c86cb011e18946b689a5096e389ca06412b809a011c81840e1812a003c2b494eb2f0e046a04ac71b001e025409580e10271025604a800f033e004c06288550f3d04e604a879e825702542dd879e823f0ca470540958aca003c0d08797012a004c007819f02161d9c3a8839f0ad215ac38d873702563f8cb33824d07f608140e9841514b263bcbdd8631119208c409c811e8463036c06e9288840b003cb3383fb0ad215ac7f1871b0ea2004c299852903b21bec1c58205150612245ec952704ee08dcbdd42058122013c1eb82d7247e0f3209cc52b0272073437d9649040a0b820e9d6670e3615a43a883a903a604f42958139044f1f7c4de41d383b20b5cbdd412b8216003c0cf80130e6e1c6c2b480950ea203140eb8009027a14ac299813907520f343ef861f0556156c09584150f02074c51e412b87f663bc09586fa812b003c0d085bb0e6e14c4296852f0a4e042c3a8800f033e004c56b80952cce031400484150c825ec44dc86fb0716074e3df8ae6812b14c4007819f15ae042c00985bb0e6e14b429785270ece1d441cf83fb075202cc113848931de2a0c16c84610c622f6420a86410466013c0e9923f012a037411883848467190420a906d0a622b5c296852f0b76031460e8009137214ec20284b315cd) (q (ReplayFast.packedGroup 6 0x1d3ca5940a5814a30d46198c4126ce30b462e8c3c814b61b43b793670d1a10846528cb118ea33342c984dd09764d6405281a7035605a408a839088431dbc346936730da10842158c9d15f22ea4650820f343a480c60097532e362892215c70d091e120413f84af09622eac2158bb2896317bc386830d0e0a55e465689e913ca3592257cca9197e115c779939c89031d3c5698afb0ae62bfc1868480891f27244e28c6d15e62e8c6b28c708857115c164442188422be41d08ba8884310ac386848f08422eac5d78bb315a622ac2f786af04fe21e2247c74f061a0e8457d857315fe120626e956688572bcc1d08ba2870b10ac6208b07176e0e849b3838488574d9c2158c3315f22ea41d08384885761b42158c39173a1c143b78c3d0cea6abc0be81a5124a5efc08a888d2c9a30c2215d86d0ede0e14a72870d0e9610ac5d38ba3176611ae25d92a288570c341d0842a870b132c1c2442b95ee2bfc579854f09b22392210cbab2a9a2e8a202daff33cd0e465db8cc3188236b458342fb85f63cf41c88c9b186e32ec65c8cb718fa503c49187ab30c22eb21fdc00f1a7d0e463cf964f05f605f426581a726d65afc376844d0e7d0e1696a91af0b8e4b321adc6ed0e7d0c061ad83010b86171498e435ba3a647542e091ca868b16742cd8c7886034c942e3932e85f71e7c17d879f06010ca6b1995708603530416342fba3b24cc42e182c685ab033c41042d3a84257ca168c6fd2e9d0b3e22d88a734150b365d583a715f50b262f7868f27390b1e2de9336858b32e461b83a317590b0e25584a2844f0efc800421585f6036c416420799d612ac68841dd86520a7c56a41798b2e05e20eac13d078a0d7a0e5c925106a249ca6e820f035b4d5cd44833282f3136c331416582ca465c06b8f9082cb036c06a8faa82170d3c21a84291e4d037e6498cbf07da31c200fc01f0ad21594c3280df36c2003439b86f50e3617dc3788bd91ea66d1465f40e9869e00ec02d8e090092051c07f955a81bf007c06f86812905037e0068cb7001a037a02ed3e330d1007e0068cb7003e0ea402e40c58f2e22ba02ec05d0b6a0312072c3bf05fd031602e879f003e07741df856b0e3615a40bd81d501d2031200fc01f035a1e5c02e871b0ad20bfc36295530f22149c296954302c9037e1cf856502f2324a00fc565001a324ccdb820703ba072c072801f0ece1cec39b871b0ea20174006854d195a2ecc38399e1181604f41e293f32d560d7c18a80df059a0b0c0854207801a30f200fc565001a324c07281cb336e007a0f7c3b11815007ea75801e83bb0bfc02e40e5b36e03920e5c00d1999017602e800d196d017602e83a90359017602e8565001a324a02ec05d035a1e5cc31805d035a00343cb839f32da16ecc0e8c3d195a320c5ad8c0b32e22144a7a41ad8aca003464999b7001a0e7c0bccccb195a4f4c0bbd9711905047e0ee838f03ad03ae3a5870b2af651fa06fc4db0b2e66d42bc88ad289e24a445a947f0b9231bc2558c80815f50843af8911289e4d2c486405fa89e65c4643405d8aca00341cf854d00be01741be83a901be0e4c0578d3f1a8a346c6758d110dfe564a02ec5650e3603ac3cf873b040e0172075c05f336e15940068c93001a333400fc5650e3600341cf8c3d195a693ccda8b031766320c63884db00221a8413f830d0e0e007c65f8dc1021201d466240af9926332c65b8c8318e21bfc2ce959280bf159438d80af0f3e1cec10383a900bb66dc2b2800d192600346668cb7001a32b42a68515187a28245028bb30e0e6784605813d19064dfc1b684af096a017402f947321ea097488040af8aca00341cf94eb015e5bc406fcccb1926333465b95312c2a2444a278cad0dfe136c6c399710e1e3062057d4eb0aca00341cf854d0a2a03acadd96ef0b2214c40c98ccb1926333461e8cb70dfe02bc32c91d9252e44c406f805c81d753ac072c565001a0e7c6658c93195a136c07280eb1905042661e83b316b503aeba4961481cb03942cb85a31a01039669f85951a21030e15a8826815f5404b0a40a7a6b6429204ec69b132101be48c894b0ef1007e35d86a104fe5c2cb0c93e30dbe54fa009d4dd26ad003600680132f9212c43408671069e0f9424485f70bf215a4a518c22802715940068013003e1e5c39b87670ea215a417f83a905d60e7c2a680a7059e6364cc897f327f2686ca93806f03c2067c0de81ad27de030a037c013001a029c00f87670ea20bfcbf9933b0e6e6644d0d85692a4e636483f824d0e761c6ca2084b10a2a02742988ad7058e01bc05790cf20c645e408f91a6815f0374683409d80260034053801f0ece1d4417f97f3336e15a439b99913436549c04e98d927f20b3c3cb873b0e3651041d484b127de02bc23584ed0fbd02be17f82d331b25f7c1cf81ad042a02bc4ba838509664d9463f40afa3960e144ba8d992156566c42c40a7801a004c00f87970e764cec39b87670ad20bfc1d484b105d60e7c2a680a703c203bc0c9819f2d3204849fc9a1b015e039429881bf06be030a072c2ff34360784175937d01871efc49a82390da623e43d685d1070902be2c3848e814f0034009801f0e761d4438d94410962145405385270a623d9405787bf00dd02be009800d003e1cdc38d87510a4e3d949d8852d0a621e5c39d8767288215a41d484b1073e) (ReplayFast.packedGroup 6 0x19ccaf929f01ee59ac50a4a2780160692512c7390bd928561a78ef1298a3732504c9b312ce0e8c50849f7942a0d3c01d94711a4a22847298a0929850ab61a589f68017002c0cb800b055a3aacbcb80e98de215cc9e680e8855b289400585ed0f3a286c2df86f10bfa1ce4bc28573279a289c5239bc5277e0ab2523c14900b653b43ecc9cf147905263ec8148947b0d3c01d8d251cad289e3788573279a016c0cb9785069e0f942fb85f90bfa362c1d587d9147a561cbb7824d144d28f63ec86830dee0e7402d963106964eb4513c9cf14360d3c01d8d24944b0684005ca1b0b7e002a50dc34f086210cc797400b9436002a50ed31f00d601a41bd438f8dd61bdc98f838f2a15286e2df819911b128566eb97d480170d3c7a08f331bb6002c6c24a09869e0f94bca4427aafa109c1a783e51e923c647958de12b7e38421b3d6b5152503a602d834f0bf217ec7a08e2f1d0e3b84704843304b20d9c07f87e701d25fc428a983d1e4528162f0873f2c4e1d0a0a4ce53029237a24e7c04b009237c24e0c25f04ae5e1474649bd95f62bdcd7b8af4937338f46f4805b069e00ecbcf87b3102e397c12749a7934e39140a38de8934f05140a88df68e4305440a3815521990d8e3908362928753ac4a1424384d2090a4d2c42908663c7a0eec47103b9250eaa1958a801b003400248ed99fe3b62287c94311d9047e064811e85af094415982d70456204c41542c18d7a0b02201c40324ee48bc15d9018899b69d426684450a1d26462a38975887a142a4b2d3c31439030e12e80c292c3138c2a349438562250a4afd23924ca0acc810495d98ee319464b8c8b284a325246cc34f1bb638bcbda8f408ad304f409a837a89375eac2b488d88037006c24a849b20612516073939a887310e44a29321086a4bfa246c29f042510e621b843881eb4f0c07a848d00f6549a293c1530a4d03d607a848c887310c421c930492971bccab54945886610ec98144c38c9a4dca070c4c301c11bce32786f292870ad4803493590462c1a1fdc26f0431003e00783fa921b1654afd45c58b8a1efc65b48f9886e157a47bd2d70a3a443a476d76b202101de03c807682cf059c2ba48e58b2a4c92467c0c70a952326107869b0551229e2c984bb1581227e3888a4a8f0b1e142e6465da7da1974b2a47358df2135c2088711112a4fb439a4897912e334425d8cf0912f12ccb2041cb8e0a072a445c18d098d21aea7c94fa80bb0ecc02e9a5090b718e416d485985da104a42ac64d2ca5214626e85931b85211e3a586bd04f650a2422d99d1959210e1dd946290730ecc4ee46539a3e54eca3343ff8ca60ffa416c5170a3e442a302c68f0c09123e26e848e904f31ec2568c689017202c5a5482395c60ed4566482185da2d3a40ac8150b461684678481599ee169468e48119022168c2d08c789023687c63d480b98ea0ed45fd47eb8e2a265a3f2c69f2865088e2cf874d0d6e088a3efc6c3310d1f761768b50854f1a54176827b054d1f5e13f8283159d19461d88bfc81d717c40754237846e1944ab547d382b204323e7c89f0abd088e20885f109ba5244253872d115602e413c88d104460ba23c4c3b118051e062549a1686bf0dac1af451ba5964b2428d91068efb678c47747678e021a4435787668ef31bfc3808ba68ecf1694ba7473d8d0a22aa392c6a50e491cd6cb293e88e5b116c9f29a8a8e57139caec472588026312390d8df06d116d61dd817f862605fc2da871d2a151b2e234846719be00ca363c591075a518a343c6c30d0b1a4c4e040d38822034a33dc639282915ce37585728447088c9f446738e026c4a331c7012a69195638c9714890f05fc24346418e2a0c44a5b4631ae7a32da053c3b3014e23f230fc4011e4918662cf8d008c2317bc38189448c1f0a3c18c82088b1b1be42c64359986e32ec1d98b54849309241ac91fd04ae498218ed549063917163df85c48bab4cec17f83ab2c6255c22e2cc83095631c22dad739062616321acc25f06b1163679c839c8b0f04941bd45858b0a16322b9c6f70dea538226adb932972299c26a456bb1a26e1c2b4c2730e89156e67e8efa8a970a3456d44498892545a29dc76f0f3d0416c5181052ec50d161a28ca50b32321a29acec92bb200ca299cb0b15e22c8a298c3330a5f20e43ae440baee601d4a1744098816102404097e88a571c0418688468a4f0524293452984c25ac2293c155218913e606e97a489db05140f144c7b49a5efa260c463099512fe39586fa840f250cd71400f801e081a1eec71907b912de57783a717410d7e120835e811b023404588de8963033cbab44af89f656fa240c6ff0dfa1c045e543e3888a10fc1f1442184ce090a17dccb3191a0fb463540a585f60294210848130da1dbc9b3868d1936329c65d8cb315fa31ac65b870d0e9a13742f784570d5e4e749c7827b12462d541dc8c051d362eb2240d86d0ede1a343538480891f1abcceb85808903326c6538c37197632cc57e8c6b196e115c2f7827f2739108679e80a505f661b4210876f0d4e326c61b8cbb196632346358afd09b21c3438183ed175a10ae2f7874f061a63cc9ab4421b0da1dbc33a84e50b1a05a42868115186e32cc5d68dad15f9029617d80a51e7a1dbc33b93e102f606940d38c4b0cae16f40eb438595ee2bfc1f68af2814b0bec1c280a48723)))) (q (q (ReplayFast.packedGroup 6 0x1bea24dc6913485123e1f2987a8867168c26894fa88633254cd28c8488574fc4d71442996a60ed4601442782b23af21f8d92d35150f469208b7e87370e54476438f8e021bf45d74385998a2d6cc378cbe86ff1f7457c4375a80e64621b3c5a1091d0d3e1d1852a80bb1af402e43218b0a518217dc70508550b0e22982c285cb5614c4342ad8f323332139c0f32c95099e1a38a2e846f1b0c11b41ff84ce0ab20eec715268906ce349960083531c14190419384a2525a0c3c70329a90526352920e8217036c56c40e98b3e148206fc69f0db5009e38194d2802f0dd43d3400b802e037c033806d004e25c400540df81be002c07481870326063c08584f7002e01540a4804f069e3c8c6dc8f331b0a0f449eb410b804e005c02a804f00da002c085834e8327009c00b806d00161bac37a8ea5035255a40d98ce0830f0d3c013801700aa013c036800b03360644752810baad238bc7918db91e66145454e40df804e007c00b806d0216002a049c3a51475009e00b805500a2002c1a780270126066c7a08f231c1212bc6ed40938dea0d3c1f2850b002e1a043388491379201540288b8d0735005e049800b2c6a005a049c00b002e03c406f80932b823aaa049c017370e005c005816301e2295c04983f081bf005c00586eb0bae281200bc1872f92002c00b81871afa037c049834f07ca17dc77a8ee11ea63a1cda28ddc830f024c00b8f550e6e6d3c1b340df8852005e049834f07ca1bac33880df0e863aac7bb929f030e6fa4b5680e90a763bd479980170796310c717837f1e01061e1a783e51eee1bc42b98eab00163bd476281870336361415082fa830f3b841a785f71bb65e5cd9f97ac81bf024c00586f10ae63d5439c80df1e823bd47a981872f0a07fa0c3c34f0bee17f4b39819b1d0e28c46ed40df8e720d3c1f28f770de215cc06f40e983e6002a049c093003e002c375867903ba09cc3a085df033e064c0ce818705ca03a43ca865f1e9903a637586f101d109ce214809283bb024c00f800b089e042e0ce8ea512ed024e005834f07ca1a043388093021654942f0819f071d042e005809301e21bac226961f1d9e1d0a049c00b033a024c085800b069e0f947bb86f10ae65f242fb819f1e823d4c7998d851bb66d1423884fb19b9042e049800b04e66af2074c1bd037213a2049c00b033a024c37587452f0a002c07481930dd61d141a78f411d8a3cccbd88e2f1bb63614db880d71382253427d97f88127024c0059797033a03a41a783e51eee3b147708e871e6636140ee8dda81d3067c005409384ea1ce40059b810ce2064c0ce94950756024c213405b8b7e07b2005c3850862002c7aa873701d2014c219805500a2269cbe4805b021610cc4d38e45137238e202dc05502160d3c01d804500a2016ca3944338866098412a8e9288673ba41298ea881d303a4338876f253e1f62218c00b08531cec7aa43f1af0a0d9a1c2c5f70bfa087c00580e91eaa1cdc1b3c34f07ca17dc77a8ec51ea63a1cda2855881bf0d3c2fb80de85f70d3c2fb838483ff0d3c2fb8f531d0e232c6c24149869e10a42188f1a81ef1c44dee40e98bf217ec005801f35860d3c01d8e571e460fc402684291eaa1cec39b8ee11ea609840a8947281bf5ec406f401f8ace007a005c00b01ee3aac1b3800b2f361bc42b980e882074d9cb3540f782065e147aa87390de215cc9e6815f024e03dc0ff858f364e2bb4013814900b63d047438f531c123c8c49d87e72fe107fe72b8a1b2f0a002c1a7803b0bee0fc47aa87392f363d047438f5302a6096c300897c82070bec081800b086606ac37586f50de217dc4cc800b02060bec7aa843337a6163cd9380270e7207fc0bd86710ede59aa219c199069e0f943408671071f124426542fb871e0bec72b438f8dd6126c0d142fb9eaa1ce42fe81d307e26fbc1a783e50bee3d046ed8e2f1d8a3d4c21984fb01f62704da28a5534f9040ebcd800b37de03a61a783e51eee17dc17d40938d061bdc473839c8017002c04981031d562a4c03e80e902063aac0058a9300d61bac3a1879d01264c7c1c79bd31f190e3e0818eab00162a4c134824d0b7e016c2c789cf364e009c4fb41038206057c07480928207040c3ce809311b206ac1c783aa91b3040c39c879d0dd61bd437885f711b226661368a9091b3024cde9800b0b1e6c9c085819903fe05ecb35438f871e28721cdc34f0bee288452783ed14d1024e005834f07ca1bac3408671012623643a18eab15261e7422680790736068424884ce91b3002c08186f10ae6024c46c81a7279a163cd93873902162bb40a4805b0f3a16fc1d58999049a28f24ccc6830126631cac348d982061e7404981a107371a0c37b839b0fb359ac77a410380161bac2fb85f90e7e52acaba40938b7e2362013c9a5069d002e0138eab2f02024c00580e982061bc43ec400b804e002c1a783e50dea536c75597971cde0d3c1f285f71eee5eb2049c0271d565e5c0748a26804f1bc4049815f004e040c3ecc573024d009e00581a701260d3c1f28f77143616fc0ca85ed0e72009a1a5c5b11895009e378857302be4f340938027069601dc05b434b8fb20d2c52047d98292016c5f287d88127024c00581aa8127289c51295250f3a0d3c1f2800b0b7e3ddc04941ff80b60d3c1f28ef71b9a39c46fc9b3304b62662049c09303fe) (q (ReplayFast.packedGroup 6 0x512c3bb8a3505721b7cce149f7a36e06447e049cf8996287a4e0c6ad0966663ca1f45798b2e22ac4938d5d0af107461d4937126ce61ac37781d11323138c4c847298aca001209dc20b11861a94aef82dc80431ca4a44824126861b0cb84828d0836008482d813b2c51152e059854a934f54dc94b4389809655b2060c3890181141600f936e83cf52c40f344af8a0a12ba0acc159305526660af88da92fb0514b304341819a0d02484c42919611e664088cb10b3e3292393c44d2a2d1c4e0f985e68ce30f5cb47460988da613a2b5c25f28e50a661888bb5176615ac5db82990c122eaa14cc3110ad62edc5da8bb30d220a643bc99b732222ea41d6870d174a1694b034609b34e2e922b5cbb305931f94a464299b54a2eac14c84e3175215ac5db85a10ce22e8c1648bb128fe249c5d9860911a22ec45d79adf17491826aa28639282a2e92164c311176a182459a82c90d222eca338daa517560a642718ba90ad62edc2d08311176a194c5d94609b54a2eac14c84e3175215ac5db85a10e1a139c37c8311176a2e94c57845b31222e44491941f10925d640b498bd173a6c8456942c98532138c5d4856b176e1bb4d528bab05561af49c78d71124e2e8c1648f89354a2eac5d2845b06222ed43a4872685931af49c78927118621fc2d084a917662e94367845b26d218e41649545175d0a6614c8bb70ad71e6c2d99aa5175607ccad99391345617a45d8854d175212a443e8ba4853315b428583e5354a2eac1888bb50e922ecc34886af0ad6249c49194dd0f562e9422d9425174610045d786fd23ea66f4304829915a515aecea8ba912122e44387989117490c463ce83110ada26645db874b17662b4c34a875903e61db4a4a954329d6179c2f6839f12fa19dc5d78ba30b2216c45ce85ef17522e9413f93852c322ec41d683b307621c6459a8b910ad6635a188c759174e269c3cc9a6b34f616cc338876d2b666b345d78bab166a0e7c4be8bb1172217bc381874d09b62e7438994f506224e2a4d3c9a713731e74aaa49a7976e2ecc3578ba71756136c3ac81f315a61a543ce94eb0eda550c5d197ad12fa2ebc22b8b9d0e06674c456887711224d3428084fd0b2269524d2d7ff323d26663cc939092fb0ea45da497783e653fa4b8c5670e3616c42a249658306140a4a6c01f3581243edcf976f0e89241e362879091fb52842c448f7856a6e721a0c341173e600246cc5af0bcd1f962b380048cdb1d243f2435f8d3e5594c5582a480e31e5caa18071191a1c5c3cb94eb0b2216e46538c6b002232ca038c79700e25542102c5b1040a671c2db85bb0b22236447b8c7d196e32cc22d8afd175a1c14186868f0bde27c44f6827f10de0e84cf79a33041e19b4a25947f180a20dc19783ad196a04f41af48f78b62676246ccca711b232da476c4012b1923665d699c7061a31f457e845b04fe0e8434a866d11b21594271958d2e5a3014c37896491b3323403a84db0e0e370465a466d86fa2d541ac80a711fa4f8c33644658e9e4f7a102c5b10b7632ea0e2c4e32de6100435295452ece0494ac6844f010614b405a8205038a124423285d6879b076c0eb813d0799232e06780dd094919c63cc9a7886d3159c0f983688c23319c3388bfb18e21abc3088c6515e6232c6368abd30da30b41cf99ee919731c45d18af3138a2724386874b119631ac2cd9467124a21bc3f58c2d09ba226463448cb97462bcc4b6879d0ada0ea461683b1109518465fd84d9119631ac4b693d1073e0ea46368af30c2230b2465c4d918e21c343a5859b28ce249444a818b081a2e8c5fd8707132e590c63695a518dd19c663399a118e230b438e88cb18ca2bcc5d183a1061a2364635879d0ada4f44d64873f18da0dac33848d997460c3457983a104fe1abc4e289c90e1a166ca3380a7124e248c4378b4b109231b41c3986f02d231bc2f89a3308a25efccda8c68919730b438e870d0e96136446583b316962364635859b28ce153c4928895031610349a18c63113e31ba46cc96d0f3a4f441cf8c6d04722bcc5d185ef0e0654ba465c71d119631ac3ce93d118da2bcc04e8ba29197166cd71892310922bccb858ba289f3153c27c4899921e19dca00485982fa110a2e5c79b0b6657fa2bdc71b09c612ba27cc8ad0f5a22642bd85cb0b9213e4a36482d89660db23e8c6911ced0cc6186870107460cc4c304229856608a43e89bbc8fbb1ac43d747d984166c523e9c1d703b20f2c0644795882203a23c4c3a317551c9e3938ad28d071c3c35e86828e831e2461a4727974a2cd4d7a8bae8df717c4d3b46878e4e1a1a1b4c5b112121be4394813d078a68541b446f787662d4a37ac3b3346a1b7c9fe436989de08ec1b446f197f65d5461646eb8b3e38a235cc6b926991b6e35988588d7322b44949ae28d171abcd4e4683876a4bc2340c6930d422cc233cc6930d422c0a338c6391b5d18062f886b91001026604c98568a37146c41688f68bfb1c44069400b80161f4a25fc00b097d17ee0059762820b002c082410d8016043204bc00b012d17e6005944088ef002c23b45f780165a5204dc00b0135177e0059b3a8baf002c91f458f8016547204fc00b013d1616005998c8ae7002cc45455980165fca29cc00b0a7114ee00596208a6f002cb9c452b8016241a290c00b276d13a6005853689a3002c34544af8016) (ReplayFast.packedGroup 6 0x1bca23bc01b0c3d0d9600d858c8643006c19042278036089a1adc01b33e90d0600d8534814b006c05243078036140a182c01b090d0b9e00d8476857b006cb0b41898036062214ac01b1d05092e00d8a0e843b006c52b41dd803636f20d8c01b0bad052600d81488323006c82d402f803600ba0c7c01b1f29041e00d81068287006c15e40e980363d1a069c01b1e85030600d8ac4817b006c79e40a18036028205bc01b1e6d020e00d947880db006c277406b80363bb2034c01b1db9018e00d8ed480ab006c7644033803600ca028c01b0105013e390852723490116357824a804b43ac923851d24a1008e3479a5c8037008c01289e30b62013c00d8023008a015402885430bba075a012c02300d2018c4e985a5004a503c491941f13b616b4a7d89ea80d30144022804f03ae018c4e985a50046006c2ee85e100aa014499991332631019e05b81a2804b2a2c012804500c6284450589e30d221abc074896700d21c34ad0974f075a1644bb04025804615b43ce802480a74e043bb404580ce014c2c8816900c6006c254805502fa05ec2d889d313d626cc4f186bb312a116c47588ab07620ecc43f898f12ae12849a1804480cf014c2c8816900c605f40bd89b313d627cc03588ad12520154a3f855d2932280c1d9898f2686255a029c06703c2063c02981b100aa013c02889f7213e4bcc88a92e3204a021c06680f90286147c24f966f0179014e033818f0322018c029804f00a207cc0be89f313d6165c929912d20763f4485a80870681019e0bd89b302fa05a4033406bb12a274a033d6a3075a006c033806d13d6134c2df806b00c6013c028903f23b24cdc89880cf0b4605140f287f50f920304173406b80c6006c02a80510bb6150c4f1870d2b8d018e50c80630f36008a034c3a7127d018e01183651431009602a8053004a01ac03694952a86250c337849306b5008e00d806700da134a00dc01b00d2282c50c802301a6284403189cb322e27accd389d280c7015402781dd13d6274c2d6806283bb50944e940d3809e40fc02a954312ce543449f89fb041e485490e849713a5008e00d8a0b0046034caa18a1081a7034c074c70112cd034e00d806914161a444f98a190d5e1d2c027903f00ce0154029806b060e24fc94b97c305be274c7d683ad0b3a3cec988944b06061274493829511bd008e4fd802300d608744b3893f041e3eb490e406993a6006c1b281dd00aa013c81f80d31416013c02a806301d201a44f984b300aa4c44027903f00ce01ac2dd83cb000a0c1494b895926450d965058365000a4e421b2c05500a216bcc4242fd875225b20eeca0b05fa0eb41b281dd2f864a5a1b2ccdf15a2161217eca0b05fa255c1b289b305061acc34883ad33161c5cc2e89e313d628c42f889d30e921cb21b2ca11075a1c5c4c5433185da4a5a17ec3ad00ce014c027806b060e0b7a0eec06700d60bf2074c04f207e01540289abb2245034e977849725c901a6027903f00aa014c9238497249d01162088a0280370d9406987590f3e006c2dc801b0f160d942c8806900d616ec0ee8045066e0dea022c01b0b220d94069878b0b7607743c18d2b00ce01b40228a43132628dc51f8a330d22156c29d85f10e2213744b58663136d011600d859106ca034c3c585bb03ba0dac3c18d2b00ce0154028806d008a29f4544899b150a298437e8a5d0ab614ec20889731376447cb468330808b34ac0228ab514da2a5c3e8870112fd01164f185f100ce01b438884dd008a2a7c4d086910ab614ec4bc8663137d011620887110d6e116c02294cd351603a445588ad0aa6154443f88d11236128492095c3096612d412a892f0c950776aa4898f1a56014c028833903ba274a15bc30b10a1077615b86fd03ba29c42598a648dfb29f42598a88856f2ad42598a9683bb27cc02a804f351622a444a81dd140d034e0698a0b06ca27cc3cb86fd13a621f400d806700d61ac450c82b7060e272c3498453127e09fc45297c312ae691475c877c914b014c0278a2f05be280c1d69350856f16444e5806700d60c1c3588053009e229449b83a9113265644a497c3126206cc80982b72451229635889b307522264cac89eb2f86255c13d81b290fb006c2c8806700d61a9c9b39401073e0c1c4e989b314321ac449f8053009e67bc4b3898f061a01744ab83c505bd1bf61b28fac81a70d9400d8591157e2a8c37e8d2b156e16e454688a50b76291453a845b10fa29ec38880d30a9e28ac31c863b14b6551455748a58966291237ec79f06cb006c1b286fd0f3a282c508859128fe248c45286390c7627ec4a085ad13d52506329955f139655144ed48a58b2251fc491892711a222944f5955f13b62a2c4f19415128122962d489d32482278a37ec01b0b6628621b2ca03003634ac2c8805500a6014450c879d145e1c645088a0b0c6a1a4431c864d0e7227ec37e88a5131e55241b283ad0626282418148a592ae1c3c1da97c3114928c66958a028037274c02a804f00352506cea89230f5625ac9af8940945f1c64bde4a278d62691a512c5952921006e00d98fc81db0bfcdc89296816f03b405b4a2182f64dc250ec20b06bd101620284d50e89286e38a8850942b0bfc94b45ab82fa16ac2c585890cfa1bb4b8e4a058d62114c25684a485731a7435d87490b3a551c48c891110ea21fc9a5937b2a36))) (q (ReplayFast.packedGroup 6 0x83c34d87051b5a4ffc0b680ac81170e84044845f01c5016606c8c9709b6016404587050bde1d3422b869907da05bc2df8b07041e25bc6158e05358a009c45f88c7006a02a42c8854d087621dc44884730a02053c254819b037607440db80650352228c28c88f883a312a44e181d904fe1b243d741bb8c8a07620dbcc2b118e224428081170e0a053c34c845707da21dc23984db041e009c21d8e05015237fc0448035117e6b142f796c900ca1fb444381b7098a1b340dd93da83376dcc6308ac7061a0bec46285192bcd05be0b78b2712f62c6a0b7c699041e061c65d40d998ea325c34c808b160e25bc1078ccf030e0bf465d405998ea016404587050bde1d3422b8c9709b6223c1f68e0f14fe51ec3f48ab901b222fc46384bb086e513c44898f50a02053c044811702de066c28b851907aa200c186830f351a2a9c56382fd1385066e64b808b00b2136c53f8ab90e0a115c3f484bb086e51ec4638891029e12b42af889b1162169a0b7c3ed0d1e25bcd6a97cb03521f0428c87ce80b3325c63a84db01161c142f7874d08ae0fb434c8e0f14fe51ec55c87e9117e231c21b85c1289e2244c7a8501029e022408b8059154e066c45087f10abe1464dad816e80b3022ca3d88c71122140408b8e0f117e513cc7a808907da136c382814f10ca245c53f8ab908ae1fa42e084a9086e15342c880d9006a1a642f7874d00b207449af81d9158e066c44187f1036d076615685e283a351ec46388911c1e22fca2798f509b61c140a78ab908ae1fa421b80d9006a5f2c3e08ac30f690166045947b118e224428081171c1e22fca2798f501120fb426d8a7f1572115c38287e90b8210dc06c80350d3217bc3a6805903361fc40e897cb0f821f1c44384c5093212540b787af07aa0a143d241d18e9a17bc26d845707da1a647078a7f01161c143f4947b117e231c55c84370b822244a2798f50112140408b805903361fc40db8d10837709fc0b741b7a89e63d422b874d0375066e06c8035110a1f0c26280ab093212543d783d504fa0052045c5ff0bde1d345df8987130a2f3c22b83ed0d322fb426d819b0b7e07442c8808b1c1e51ec55c87e901b222fc463854d086e12a4a27889131ea14040a7808901f664f43ea87db0fda22143e19471015609341068221036e13140ddc49902de09fc3d741b7849a0bcc2f29abd23e25c648f5408b977e066c5e7808b123256041888bf481172f3c34c83ed08ae537443a960908e658b412d80d90376022c14d9693036d06ee0dd8bce829f136c1f68501029e13f20e8c699179e0fb422b8985130e4d3453f948f358a22ac454825b087621d444684732c5a140406c814f0f62201c0db81bb9b3a2fca0dbc1f9053608420cdcbbf179e2fa44bd8bc881c7136c13f830d070e213c456857e816f077c0ec80e30191029606280210752656c51083c3372261ac18d86ef2dba2af410f876f0cee19d417f876d288a02dc9b382fd036e195c0cd81a503a26e4417f80a5189615bc39b873b26de5e1c12487b7001206ec5888cb1199a2d7c63a8cbb19861acc13d8330837743cc8ca87313095066e9b381bf03e2066c5ed84cd040d06de0d381bf036e06ec62280a30066081c1f1980e840f003c32f928a80430ea4cad94450042081c5ad9367181631c46568abd0e1e115c33c8cbf10422c0a010d44532b6031405b936700422af43b68a2130d60eb4184823916a62cd45ab8b3b159a2d2c387879d27fa2d5449381cb09761df443a82a1328900860108207875a2882010c6af288a656c06293670ee22af411c986b061225b4172999d05da2decb9e82f105de5da449c893d15c62bcc56984bb0bde1c14387914f2ca2081cabc802085cb1dc4c35831b0dde1db4cad82ff157a08e4b6e821f144251149b3914b24d647bc01c82e50e6e159439d82d92e1e184492f90f5064a051c02480ff17a25b2c949870f037e01148cb84b92bc90b96c3586ef0ede19bccad82ff157a511405b93670a1610f417284050f7e4a220e8c56503a225d42a048218bde4d4a3e8d2650f1649b2062cc93018a2af464747838d5e115c2ae85788efb165c3acc4bb00891c8617f92970de7208457b40c58de60312198c68f0bde1d3422b98bb3489031664b8af70f2e031417f8331169d1bce64586f30b2e1c844939449355e2ffca988c888e431bcc645872115ee18ec64887190d5e1a3c2f7875111861d6463286a70efa2d3c13d8da718ed1df6145862f077e1b0cb84806309a11d6646188750d1e17bc25d845710f2691414b84788e7b0ea49b347218d1e4cf4479886515ee586c5d346f385fa3232331c4b30e161674b76422384461e5c3794223987e198c38b86f3187a1a7436287210b221e2c51c8c35185e088cd45873d18751c8638b996e8dfb14346f685128de7198cd3c95530796526c61d85b9186e30d453d8c2e8cc765b4619464b89b217c438888928c0b1ac425986048c3f65c478b8a2683ab1dc4070947f19560904b55873903a917863088c748baf16e4a43458d8a42049a2c2c17d1229157622b84bb2c75156e09e992e8a771e5c3b64535a2d6691228fc43708764c3a281c15b052913be35e9af0814f0e8405344b58a42628a010c43b02a658aa00dc01b0041071600d81c486d3006c1b4449f803625921cdc01b0735125e00d961e8927006c4a544878036) (q (ReplayFast.packedGroup 6 0x3d441388f3e80cb14249e6404f9bb2013c0328f150a0a176c7ad40659bb2013c0ce8161052a09ac22580f302420aa404a803500ca03347258e431c8e38ec71b8197149a38546f380890331033604a804f055203347874199809617d42f985f1049e03fc3d440cd8a0a065c2df85db019a38d428285db0b7e06646c88f288333054428485153796052c5268f28829737f43049836819b3b4c7108d91149a1454de58df480cb376404a804f033a058414a82a900ca3b4472185090a0a03540cb85bf0ba638847718a53279a37d2032c0651c8e026628285db1cc10196217804d006a093406a815100ca23741034095809e058414a826b049a112c0798121055217cc2f88d731aee35ac6b38509032e06646b08d6302a202546bc842f0132105c28a936f0bb6363204cc039009617c42f7886d10ce240c3d340958be2364452685151abe0d5cca4824e809f0aa41168f511b06067479f804f012a16fc76f824109ee4f3204acf3f009e10ec0ab8035012a055404c827101aa033472589451b350266079804b01323c1c74b844502410266023804b01e610fc4a281211b45025607996991da23b4c7218e6d088a09cc4a282d904b611b40cb814b012a3882027c19d006a013c78e8ed31bfa392c21d852700920354174404f806a0ab47238de71ca2390c02783d70092084413888d5019a09946cd8e1530824f0c04c82cb34350ab607982d905e23c3470182ad0b7e4e6a156c04907ae355406a82d9087e00d41888db33082307c28a848308fe531c2ac809905590c4606a808703ca1fdca5880ad08da6b62178c0d5006a0abe76f8e07009209c2156ce211c5609c621d82e884cb012401a85f50be60992116c2a901e609c46c48f151e8a3b9c01a844502aa0ab411680d5033a3972156c25904a63a2cbff8ea6845b10b402685f50be21ecc00b8233102e145470681571896048419b822d1d4d09c615480f30bea17cc2f8842f055a111415782f11ae635fc130821111aa219c407841704e214546af81571896048419b822d1ad50bc616c842f009a03cc01a80d505e20ba4188825504b63a44bff8e6c8623013421782e90bea005c11985151bea055c6258121066e5fac74842f181aa10bc02680f31db65a64740977b0b7e5b5216cc15102a63b6a157c2af05ca00d417882d902aa0c3e0ce8e4285e30b64217804d033a390c174c2612f260842157c2af05cb06746b142af819a0abc16cc19d1ca10abe21785f30be206747218d9b04222354433841704e2145c6f381cf1cb10ab6217804d0be617c46bb8ed11e1a00d413081550422235446e886700ca105c13880d50a2e37ec72381b91e250aa6079835b088a3c3a119c0490a3a005a0ccc01f0331067e159822a816317d42f7829f042620243e080b081233bcc04881a11bb1024604884f71e1e08cc015938c8333112c2ee95688297012c02480471b2636a42138da281233bcc787819f03323954716814b01f602449c640a984ae084a048c0370bea17cc04280910152011c6db42818fea13b213ec0f306b509c62f985f10a3a105a132c08901fe1e8200bc5f30be210b400b420387ae18ac30598430c5a080cc4e84d080e709c40394241842222f42b04073888a03cc03942118be217bc130843b0c8d08362178416840f17c42f7864683f35cfcab241f58d5e1ac464341f188022a0a0ecc2832e55074634983752b0106eeac693c312c106de22986b10d2621d443f88c311be11e4a8d82af144d06a617f9abd04ca5f120cdc7972cea14ec006964e830b1b0c12093430ab60ba420d80c7032105be9fd86c70eed053e38d9b4a8233159c2f24117830a0e6a05fca27011623ba02fc1190aaa13fa01dc0bf0076017c06c40ed8e9a185201dc059176e2c1c05f8c9709b61d3417f9b913142083c2ff8bed23de086c10f975304425c6c9158031005a07d416c925f010201f494a8407024e49f4841803b07ce045c193831f199e17bc9af87631232200c40f861d2a3e09ec1408a50817f02fc02fc05f0e7a016202fc05f188102fe02f8c41199e1a5c5db8c9701da05a40a780bf1635053e0b48697074e010422d8c8681db321c5db8c97199e03b42ff8bed0d2e6de43ae8911289e658cdbe8639317a656c1848e3306d6253465240ed8bfe2fb434b9b790eba2444a2789172c62136c3a68ae91636590c3f58e2732e22cb458f8591164e159c31783bf317a6c649d981f3342a3d7205fc45b36f20102049d631077205a41cf804080bf017c5db408b8e9a116c3ee405f999a016402f98a100b20df42ff8c9717da6dcc583830d09b611b42f7874d01164e0c401970b199e1a3c186875d36fa38cc04989190c7218ec19e89ab1576207cb5589df12b5022e13f820f0d1e0c3445f881910661d8ca0c961b35f20ccc56386430c8a0464045405f8d1e03b402f8819160e083c1d080be80bf325c02f8cba81db325c02c8cbb0bfe2fb402f868f117e5064419830d08da2c1c10783a105e60bd4b0d93570666190c36684fb02320db4524808a81b31e7c07640938d1e1d7448b88351232207c186820f04fe6df4719809335f20ccc321864501b1038e22e845f0f4102a600a97d080b3016463a408b84fe0e84186820f0d36136c38287b50f8202a404582a9103a206441a839127060cbcb8580d9867a0fd2045c08b015902a613f83a1061a) (ReplayFast.packedGroup 6 0x61f471d9a391c6e095c246406580b617d42f885ef1ae6390c078815d0e4e020c748824d04de39b414f8213100a203c132822b1c420acc0d78da880b7016c7578e4302ba028202dc15f092e028471f40398096113402d80650072025404fd54b1cd902560af80a12a9639aa032cd6f04fa35ca01cc039009211342fa85f31dbe065c0af81dd0142387c04480ff002a1f9c4be833700ed016e2fa85ef01b6016c01c825700ca0a7c00b821310121f0404a8099832e388204ac44d032e0774073809480cb012422685f50be635cc0cb815f03ba358407380ff1ab6023c3d187cb0fc661f44be8d6b066e60a202dc05b1a8e35cc6b3860d3106080451487330ae5016e06d81970296552c70b404f84a2067a025cdf51abe065c0af84971bc602846f38df3002e552c6f540178bea17bc12b829f101a524a000cf0f0002005c025819d1bcd012e0ab80a10096067471f404b8bea17bc12e82e502ca552c025829f04261f14de1404b833a38da00bcd83009e016c703815701423b0c0a8825d01aa00d475180171e4219c40cb8f4b1c5a170cbd4984f053e11b411a8e84802f012c2fa85f1085a005c3d98515102e5a6c625405b809e68e402d8e0701aa17d42f78157014211240738065032e3b0c14f821310121f04be68095b77e365a032c1570892039c0509a391cd6367c0438d4d01aa00d40a89bb511ee1fe47398e6906ba080c73c405b84b207ac6f581570141013e027824d04b2094c04c9a3903d637ac2818e80809f01940279a39012a1424282819700b5025606a85f50bde380c74081570142112475f80e7053e36cc10980872d25019603285091c06055c05081971c560224aa58ebf019a3a040e6829f03263bfa032c19700b61414032405b80b64f346f1405b80b601969e68e0280b716fc0a8816101424f346f9984f2f5211b414f966d1bd5013e6f780651d3d0006787804f000204bc06a805b0132025474f8505032e16fc70d80b10159026612c954b1ccd02560a38099032e386a02dcf0f000204bc04a81473472030c0f5826900b6026406a80350466027c0a39a39018607ac134805b013203540f287f7100e065c2fa85ef0332387a04fc0d5006a051c02484a90cc2199c32d85c31d86027c04393b9022212c42a884a12c8a04b204fcdb7038e38b204cc0d5006a01242fa85f30112099407f87f50f4e1e8c0f287e30aa20d5a02dc0d5028e04a404c816904ca08443fa805b0a09026604f8098818703cc171409f81aa051c0cb8e1f1c560a7c0b08505268e16fc6cb8113042902660cb8e16812b68e4000812f01aa0264050844903d6039c09880951ce6367c08980c2812b035401a8147009204a41b585f50bde0a7c1098805100e1f8413287f710521ec417b8155012a05146a9809e82ab051c0f682b502aa36ca0f6c1971c4905160248147100e1ec43fb88050fc208cc04a8ef882633acc19d945b02890266d1c812f0002092c09881eb01320f5cb6241eb84b20974735409981aa00d40a382331d6a026473c413182c23afc740825d0131027e04f8e24812b051c04a8130825f013c000819d1c7668e471b8259025e092c71f409f87ae18ac101860b013e529418e412fb47238dc2fa85ef053e084c402826502c90006027844d1ad609a40008d6301e205740284001809e35ac134812903c200046bf81610a0a4d1c0cb85d303ad00060278d6b3472359c12c8039028e04bc6b780f305c635d419d8001019e66446ad412f9a8e051c06d8233000235e419b8202800317cc2f881eb1af210b4119851d000204ba0f5c3d70c5a1b720ccc48d1c2d05960cb819d1c29013e027880f04a6051c41f833f06e5055628285bf06dd05160cb8e1e812b15440f5404f84a617d42f89b36808f3c3c0488d831de602440278dd9008e02540a293cd0a123cfa0a2c19d1dbe3d44761814502a639520a2c25f01ae4f342838035028a39542e18d571e9617dc33881cf18963c840958515002d051612f80d708764f3428384f7006a05146a585f718961454559804d0096392c71d82670a71051612f80d7087617c42f782070c8d02c613287f4812b067404a8e551e7e381c0b28505032e05142df8e2d04ca2cba04ac035033a059472a8ec31ea2381c0a9819704be10ec0248e2d04ca1e9a023cef30122013c6ec8047016202542a6819d006a38fc06b8de700920662058cef301aa02540aa836b006a0abc7a8409982a203542fa85ef053e02c4109846d100e1fdc0f685bf2971025604a81970422142404c421181aa380c715814b84ca0a0204cc19701aa14142df85db015a38d43fa809904ca3832056c15103c902660a880d5006a1fd43fc82650a52052a04ac36b006a065c0ce8e15275e397471f8e511bce022413280d70a1201240a387bd0f4e02b4217846d306e392a023c22d008e067404c8e50808f02540ab8035088a05540cb819d1c2a397471f821101ae235c13894b1008e5f2c6cd829f01ce38dc1318050845b035404a8035032e0194761822d1ea23cfc0a885c304e23d2c02686711e4108b60a880d503da1fdc3fc94b110c208b41088e3129265ffc745422d9c56524cbff8e80812b025475142078ffe07b204ac03500964f340ce8509012a38fc06b8198812b012c01a80d502a202520ccce5d1ca204860aa8270819b17d42f88ebf1d0236cc14f82d6812b))))) (q (q (q (ReplayFast.packedGroup 6 0x440f68ccd04662af4620986d073e13dc5838cbb0b2215dc1398c75080207c4ac685bc84e712ec34a827f061a15740d988e1106e213445588b905ea0a7c1c394d90b9a1b64312833283db00445838cbb0b22325c1398cb104fa31041d4817b32b61cf45af9b9118ea333413d81ec84fb325c1398cb104ce00f66438011160e0e8464b8cbb08b665c4455881f007a33242f886b73466333201ecb070c9a01d466693f9007a2d7a139c70704ce1a8c0088cbb0b222264cdb8c41194a321c3a7830d0a9e192c66482718e321934261959504d74fe44d2959684cf00445838cbb0b22330c34d8267192e00ec6588899336e31046528c87199a0e8426c854f2b220dc463a8cc90d4e6aac01f87190df213c427980331b762d7cdc889df11f6289a133c4f704ce22640974267802233345838cc31882099c13584e30b7909ae5838ccd1882099c65883a104fe0c343a7869b0e0a17bc0b0819d990e07d40ce4267874209fc186874f0d361c142f7817d09ca07d4bdf816133ed092e1c88afe84671aac356821d99ea33220f4c3b131364d6c45d41cb89c605820d6c5f10d6a21e20cec45b0f7502b69b09923015905b63a5934b2bba200a0b0c20f10ca20d40d641458bde249448081ca82731bdc61a40ff82f653ca062c2ed168d02261fb9abe80231e740088717292a19bc2d9878e80b3116c2fe40278d7608ca008d3d10f3a1d44c5080110ada1db4a4a86fd0cde19d433b80590bda009c06281970246068407f9753011258341348792811311343999783043a55d4073823f014600cc02a949f011218da07fc01131421e742b693d10dfa01642f687430e8e1c6422680ff099d03160af81451b9501663ce819d0ed9009e1259b872a9d00469e898a104ce004402c879d02c21842008c2670aee4f443ce803b002203145d389d513b2323c6188af7192621bcbaa99d50e422ffc1b48c8880234f44133803b08ae1d343ce85bf09b600444fa89f9175e25b417e87070cf22bfcd10839f187209fc357830d312605b40b5816103e6327438681e92e49004613393d100760bf41f6869904ce115c3ce8299002216442d0826b10e611cc25480270a9a07cc2f5402784ce136c55c80270c72083c09c8af884d70fb438184db0e9a2194446947b2c12140427e86390646153455287090e7d004626d874d269a0044d6288a90e121c74107899707222b8201dc03b198509a60408079099d099e3ce955519620bf414c89b9186a31ec4dc93d10f3a32a457d89e513d20584437940f1931099617f8845252d098e370944f0b01011638685a5008908f6d0d9727047a3d7212dc0c70a95096604c8cd884af09fc186970b070e0eb4ca342538d2a0e7c40f88c30fb20a92128ccbd0d0e31fa127d9b7186509063888794846b1a443ad891b0f5a246446184b30b32289cd2f9aa70b9a097c21d8553346108ce13f845b0e965c2c37393e3124611f2116dadf11824252115c03300da5f720d3c1a5034e4f34cc942298ac6001210ac50f12bd084e36293f48423578410442078de6324a101c7190c6901fe327807f00f61b0c3ef8493083208f401941ff8e72621a048c09107e907be5139bc134bd07b635981b283d70b84493947e83cb0e847799a32838f10cc36f80ec835f45548a986cd2289067eb8288c8833317bc1f684570d3209fc26d874f1856083c17d88bf358a1dcc3d74193a6ae11bc46441878976481a0c2c469006505e69af8afe82cb4d2415c41618ace25da0aecb5f02ba2cec38793fb0d762d320aec15d02c216745a6416196aa05740b08b510b4a2d320b0c15d027a2d342d1966516a50576a258b4c82af32cc6359ac5194d0556068975a82a313dc44580a48297035c17c4147852200ca0a2d77f0e324de204cc0990ab64d0c144828d062e3d72098c899194d04be0bd80a4825b115c25d996b0af104a63858d868227245c49295ac82232224446934b122e56b207fd3d135fd03d60b188da81e712bcc7140f181e233dc2c98cf081e316642ca8d1c80b3016467440dbaa8a1004352945509221134b5f40d58d360b42056d7ff0159023e04781533739033623184770ae2558a065c7170e7d030e17f89a681630eacb3592dc815b18dcc1d8632815730f40f78ccc815318e4dbe40a18e9e190202fc70700bd027e3a794de81370dfc6504083982a020a04cc3c50309025634c8186812310b428f408986a607fa041d7bb01e90196376873480c31d34396405b8e9a05e2028c06305cd013e073809a809715bc2b88050808f0a0c1d996188073300c5fe85a3181d005e4088c86800302447798dd9008e3c3c00080390202055c05080171d5e35441aa93cd0ae60d24bc140178072012c6b9830f02ae013c6d480e7010609bc73680170131013e02d80d70bea17c404380ab0f82202440980611cda68e40278e9080c317d42f780a880b70a7c04f404b889a065c0ee849704ea4f3406580e70a12012c473805b1c4a35846cb8e2b010e054c47b405b80ca018412b825100b6078c3fa87c926c6367cd1c8da280b709d4473805b1d2901969e685090a0e04041aa815700ca099ca7087391ab10196bc185f5066e17dc6a48d470452353a02dc15706a25e0a025c7391cc100e622685f50be617bc02580490072016c032819703ba125c70a80e71ac6022413280ff1b3600d43d288050f9a) (ReplayFast.packedGroup 6 0x4407e99b735526aac01f86f90dda13c42798033023a034407d411d96ae36ec65e40fd802232ac601805716a503ee64c8b511802216464f40d18e0a17bc13f830d0e96145438685bd3556118c26b880305f620640cf402f83da0c340099367073e164402e86a70156075457f8b03159a034457d99b702fa6aa4d558463005e2be457a8af709ae1b0c2a783711601034658180ab15fe1a3c0f681d501a218ec3318af481a315dc0f6801100262c0c35780ab15fe1a3c1869367073e164402e8acd127224f40ea874b160200dc4938925124621fc461884900ae2b8c387891f132e19ac143828509be138426e87a315ea21a425984a1041a697a02bc0990b79008e02d99e10e161c345718b0101322be2009c1ed015607542c8801315fe2bcc58186990bde12ec02b8b0128fe501401140578d5e1d2c38c8037124e015c1418acd0d861a1457a405791be114c57a4037b55e52642778af915c602645664013861a07b4055859104fe0e840098c6d197e1abcd0e805d180e2d5c01b8cbd013231fc1289b25193900de3a585f128fe249cc818c7e80270e8413f830d03da1644382869b041e004c30d870b07fa029c00a972f117e2064419961b1192547cd7c801d066618f431f814b029a20ac02b87b507120ec4024883a802b1c2c84a950728cd004e34d85ef074209fc1be81ed015607543a585910026178463789c9138a66dc4378c6918c631c4cda802701161aec4a383ad11de1bc400d93d48027083c38285ef074209fc186874b00261abc35e803707621dd400a883710ba007419980fd029a015c40e88652c365824130811d2dae0dca02bc20f0d36547cd7c93ba802b083c34d94dd103e0054b0d4037841e1a6c1d0827f338a5c2c42694dd103e00569ab951f35f20fac12f82f910621922009c69b0bde0e8413f874b00265c2c42694dd103e064c46f40138d3617bc1d0827f061a1d2c1d883b301a24e0c3d7838708b2115c22a801301f605c43f78841002a35a46d7825d006d005618683a104fe4e0c1c380fb02e21fbc420820f002a38741308037829a0dca00ac0fb02e21fbc40987f1006e097c11781f10f72015c00a4013841e1a6c382833327fe20dc237801283e34d2c01b80fb02e21fbc3f987f1102620bc11782f90f726abc00a89e1336e27a2068c20f0d3622fc40c8833116a586c9ab88c92a3e6be400e825f08e212f42e64047841e1a6c38285ef074209fc186874b0d766c7447184ab33ba114c0238881106e251cbd987af0942007419980d12fb622fc01b814d0f9a14a4b0d41d58b2200444f889ed15fa32cc1078157186e21bc1028cb7355a326a0abc011113205ec39e8157014902ae0f6801101560874cdb81f1186e329c39e81d518d507c610e81f1015609ac55e8c3a84d70874cdb80ab03da2af412ccc2f186a2bac3858c3d03aa1a54616866335ee18e4aa28c30843b02ac35181ed0b2200442de889902fa30dc61e8aeb186630bc34a9aaf09661c344938925008a230c44a82ed34be2d1c31c93732b2a271c61d94f1082211440c597bf186108060088c9b1932328461987830e7a17820eac011157a30dc3c18c3c8157004405585770b7a02ac18681ed0b22075457a81f1160217c438582010aca21ac57b420180222bf42bb8b030f0626f44768af283e31c6c3a8864d04a64fe4274852d0402074c32a41d581560c340f683a103aa07c413f85ff0b2200440f4805d043a320465a8c0919221aec0e386950709087613f8cf500ea08143558b5b169e2d3434a81c683e31c6c35185910ea215ec55685652b1a049420081e903e225840dd97e10caa4fe4bf196df03a507c638d853d027a094c60441d587421c6c2c8861b0be21ad40ea85652b1a06ec200813d03d251fc5fe9a0317f5075613f830d0b22071638585f128fe249473a8c9318ee1a540f540ab861a1a8c0f6874b0b22004405581f1336e1c6c57d8c6918f60e84a75992326ce0ffc35d801f33de01746018b5304b2071409e81d51956107c6458547124a17c43858707120107c6055830d03da1d2c2c880110bc24d9c1cf805d03e209fc0f485bd29d60ffc9b3992303da1644d549aab083a135c3768253043a31dc640870701d508760f6859100221aec0328cc5196a327cd57870d124e249449488950f5a0872129c64d04d5087600883fd198a32d464884b304a6153c0c5944705e60bd42e7840f3095019626b947f01d624943838bff19122d3c1e2806483e3004457e8afb15f22b34d54807515ea2bdc580870711fd02ae18681ed0b2200440558afd15f62c0c25d99b730da2be457a839f1f3e01745808acd0d8633d2055c1ed061a0e840f8846d06fa17fc2c88011195a66dc6508c830b8a68247cf805d070a02aa0f8c46d0d461644008819103e266dc3df821d04e2004413e8c9b1f3e32d213ec4530d5e099cb1d892684cf6abca3f8c9e843b004463e8c7708d631e20f8c6af0d4209fc351874b0b2200446538c8b09766874235805d180632645a98259078a371c6558c7b07ca17c49c3419184fe1a8c0f4805d0322300c5a98259195617c4a3f89271b6231ea0c8c46d002266dc0be87bf2f7e19f4234846719ea06445fe8c011f3e30220c8c1910bbd07b62c88b0704ce07b455e8c41199a1d3c13f81f1196266dc0be9aa9194a321cbdf8c75270a19f410e41f184ce)) (q (ReplayFast.packedGroup 6 0x5cc457a404796062be402b870d09ba092a022c01d004600f45818597005e004c385947f124e249449188d1283e011457c84dd2a9a0e445798aff2a8a19ec57a40459446103402288f50c762bfa01ec01d0b2e008c0178013074200f40238ca1356e320a023c0c503d2302a01ec02f074209fc011801d061a1d3c00986950d5e6874023805909c6031401e8bfd0bde1c1422d81610f7501662cb80130022015c02c80658b8a016e265932480b30c342cb83a100ba6874a75805b01f6016408e405b980e2d5c02cd6ab315e1cdc39540578f0656dc3084047808e00bc1d0801d343a1a542cb802300260ff45008c09018a099c64f8927124621bc461941f197a55346378c8134de5512023c01d005e165c1d09a1d0d5e1a5413f8023002600442f8801503d651fc49381ad3466114401e861101b631fa01ec0c5008a301a011c01d005e0c34008803d15fa2bd457b99710e0e008c4568839159900f6008857701c20074017830d06fa004c13f83a1007a011c38384db00ae32cc63e8cb708b61a546e08027196a01d41ac4057802215dc070804704fe015c65f8c7f0d2a1abc0e34057802215dc070804709b609fc0f480eb00ba016c36f80570d7603b434a83851815015e5a680751901011e13f8c8f192631dc34a81eb00ba324403a8b4e807b0e8413f830d0ea217bc2ff87050d36083c01e804726ce07140f4805d00b2015c6498c9113b227545ff8b4f10de0264d578c8880b3004465a8c0518fa32dc5aa845b273a026464d40578aee016c384921f043e5c6cba98bd9006200b44a684f4808f00446358c6518e2318c35780ec807b00440cc8c8d008e31da00ecb07005e333401e84f700ae330c10787050bde1a541d0827f142e0c343a78c8703ea067422d8865106a251c4d4961b003a0ccc17982f502d6190cb424057807a004465d8013008a00f40088ccd046613dc0178b07074232ec2bb8ca52dea09cc63a95b72a8a321c664863909660162022d86d0022007c271958d371e10042658300807b00bc01e803a805f00bc5838c4111320ea4cd0817b01fe656c39e8cb1181e02940a88b5f18ea33343a6830b0e0e136c01d827b0d661a0422b8f6b0df660dcad28cc8805f0044022802f19662af461b402f8026011402b8597005e2af4022801300ae165c017857715d630f43578783185a4d9c1ff807d18621c1c26d80652a5208045fb801f145a2d1c17f82ed252501f6adb825918750196d57892909ba1c3435785970e0e54a427c405780ca015c61a9915336e05f461e8c2d1866606c2358c3080af22641d499a102f6656c39e8cad180610a44228c690d5e1c3c29a404580ae019403e80451132668457d80e3180501160328aeb186a038c0228bf680fb015c032859b00fa093c61a407d802222640704065802204c461b4057802600442bb80e10bfe004402b820f00ca055c61b406580ae083c2ff875100ca01f46188c3d0d5e02ac1cf8103185a115c90f95831f3215ec61940ab80ca015c03e8c31187a005461d820f0e0a1d2c05580d106161c3c0a540ab8156249cd578c33018b04f462240ab841e537440f961b129e18e4b558b4680fb00444d689b1041e1c142ff84f709b66b146169367243e30f410f82212e365344ba986af005a020403e824d266a4a4c4a692b92a52049c2ba864305ea34c49e4406580ae083c2bb8705334205ec06880a506161c3c02d40578aee004457e8aeb02f61cf403240138b2207b405581d5002600bc02b8aeb113205ec39e8afb00cb029457994e31605015e0f680ab00260194cd08c3d03da02ac0098065334200440ea8591005e011461a874b0d5e005461d8057168e09ec1768331185a4d9c1cf894708b630ba022d9a10d3666dc0be8c33185e30f411684b31876011422180c480cb164401781d500ca038c5fb88991805038e071812f11321cf4634412f8e1e1d2c6168c35336e6aac61984d7187a591cd5740e38e1e0c2c34d87050e96038c61a99b702fa30cc61e846b355e30c40a2839f098d038e44c83a902f6656c65688450eb101962c8802f041e1c142f781d50aee0344185870f00ca016c0a680e318b204bc0088751186230cc38d84e317b217142659216829b1c3c18587050e961cf49b38c31073e30f40a5c1452891038e61699df169503462bb8bf702f61cf40529ac517f5019635e827b041e1a6c2f7874b06161c3c1da877f141a249c492892b29ba21e446f883d132e5064b0d935707a60d0c270843507de217c071822503f500be61c8899075266840bd995b0e7a32a460380a516ae1a0c6364013815607b42c88011061a004c9b3839f00ba00bc0f480650aee03440a58b57180e015c65e414b80264d9c0328577002216f400f871b03da02ac01780d10b220e7c0f4827f061a01740ea874b0bde1c1434d814b02e2015c6058bfd0d5e03b422d814d17fd05c634d87050bde1d2c5a686bb01da116c5a7814d83961eea0a5ccc518123204357813d01da06ec648411d96a225445ad895501fb21bccea40fb9312302c4c68d65180103462c8827f0c3651fc1fe892711a218a44378cbf0d2a07ac63f40658b2207b40099367073e00bc0f4827f061a017405580d10c3651fc1fe8927124623444248629070e21bc0b48ca928ee4daccd8806518fd03462c881ed00264d9c1cf802f03d20c3402e86a70156) (q (ReplayFast.packedGroup 6 0x4c60088b44825f004462d412d8022348a08ec011187d04360088d02821300445c441038022321207fc01116dd03f60088cce81f7004466540f5802233e2076c011075503ae0088bb481c7004459240d180221aa2061c011192902c60088c50815700445a68b5116ba2d6c52e8b4e814f00441d58088814b236cc14820880d301a4d8c8321073a119c234809d863600ca044c739011202740528a39014e05f4074858911fa162ca4386f932f21a241e48210814f653cdc940a58b720276008809d354a1e7a04ec0110e5e1d5425a879f02fa07cc0d2408982fa1cbc04480a50b720272052c7551332148401198a2813b00443cf85d903490226397873902ea16242c5981b2eba13cc04486750cfa11a4c5181fd0c664d0404e80a526e656d403d9b74814b00443cf826d017a59ac39d84093666644400883ad11ce146c6528d191a2650e468a409d8b1611a4a43826d11ce0f2403b80f50fa5025600880bd2cd502261f084f3030901f60088cb880e300446574065861a1d244928923296e1eacd38405d88b64d7c48c8911365a19b202dc79b0b55011ecfd8919118621fc348859509665d2c9b486e51b4d01160089b72807f004405840218022328a00ac01500423e8c14e8f9680430a8c15091e8802b47fc932829f1f71004e008879f018500460098ad30022016c0384011808a00540088071004202ac009869504fe2ea45d384e300fa165c3578751155a15ec2b283092bae0f940968ba326ce01941cf819703425cb402e8b91166a233c0d84021807e05ec0104015802a022439e8047008a02ac357869504fe004c038807d038e2e92023c797008d0226a758015802a01f601f80131755005600a99a10139005604e808900e201f438e84db345222ac35084f700262e7404a827f175e06b400a8bb0813b004c038807d01121dec04a8baf0f062af45cd409589b668a4454888d115621d42cb870329c60fb404a99390536260c23d407d80e2022403e8013175e25ec5d2407d80e20224350804700261a8c27b807d0f2e2ec43b58ba50752007413f8b9c8113004c5d1406588c2139c04440618caa6332008c071002600fc5d5801100b7011cba1805a8023004c5d28065075a00445108b9c8023004c0088ba500ca1aec56987710a2a00fc2de859304fe0ec41d98b91166a02742f086a11e96018204ec01315a62e9438685930a2a1a9cc488923013a1a54022409d80262e9435d845b0e9a07ac9a78bb10bde33645d740658e1a1ba2024c04d00921492022c013176500fecdb80131752019438680710b3614540be80a701a200fca338927124a230c44a80450c2202949b3839f013a07a434a80131722289c5d39a570a9e227c2218bb0808b0194038859b0e1a00fca338927118621fc05384b301a205f4235899f28be5c347cf840d0c72038c01184c7073e02740f4804481c71bcc3ef8c90807f01c4053851500ca00fc30884ab0d7605f444c859b281e3a247cf8927198a21fc38c9737081a324c27280230ed25efc295867d07ba5ddcc4381230e6e143201fdaa919260194053940f124a22544938825355613c427986ed0df24d9c1cf9aa90d4e034444c870d00e2166c3a5854f113e062c662840d04a600fc0198dbb0fae04243349a5715be2fac59c82c1093a6bd2068c8990157004c5ce40a780262e92052c0653552184204ec01315a501c60088013175901960088065013a539c038409d8022019465d407d8e320052032c04729ce004c2dc99b733022ea45d28ba31c9e2e9a02dc0130022132c0cd8bb280b34c943c592e880af14cc0c38b0909662c32023c013176d01160098b90807b056c0864037985e2d341d78bfc805f6c640a3839c804f54644a982750b0d008e2ef8317062a0c1a00ec5f10d6e03b2009c013003a008c00987170f2e262c1d6876d07520074a7580110996066c581809d1879008e3cb94eb00226884265819a803b004457e80130f2e1c5c29d9543131632dc1d4800d19660eb44258c36802b1a8c12998370985004e0098011003a005465d8cb1322a66dc0be8c75194a321cc0d8e4f192d005600e802f0026008c00a8afb322a66dc0be8af315f22bd4c0d8e4f15ed005600980152d76004c017801d00460e8400a8027061a27a44f28c992dea32b43869a1d355e25a4601886f16a61c7465483c5032218449b084010e4a085c9b68360804f66dc0628cad343a300a00ac01d004e66dc6458707005e004c00880e1336e0e840118cad343a300c09e86950e360c3402e8b53013232ac63d80150cc603ac654863909ae550cc36894d0e761512013c013005e00740118011004e3264c8a8897068a016a013c02f00260074011859b1e9600dcd128026806f135c26c96b91915009e009802f003a008c2cd870d061a1d3c013801100c9009ec8a8c8b0eee1c1cabd4023861a1d3c0088afd194e09fcc8a99b702fa17142658c6b193631f4ce3981b0b121a8438685a508a6323426b8f350e0e5c9200ec02f0026004400e8023006e2bf465b83a10d5e009c65a803d19360314cf78c04807b004457e8cb70d2a09fc2d081eb18f9009e0088afd196e27b44f8802719361c342d080a716aa1b0c67a80fd1965009e0088afd196e1a541d080c51dca009c63e40378046007401780130b2e00f458186af008a2c0401b8927124a21fc0238a23081a) (ReplayFast.packedGroup 6 0x57e07d8cf11a425c4468e415781f61c041ff95b70c0e551431c80ef119a248c0a4945101ee34b4a3f8d2881ef03ec0ab8d1101ee34220abd241281e350a0a4d54503ba057c05a814881df1c04b9d40e3ab6e181caa2863901f6038c0778c3b1742314c5778c4d24821c040fc40ef819a56dc08a86072a8a18e49b0820b01f61d24077869f04fe03fc5ea8bdd17de2f142f886b72482116ca0140ff8d3e04549b0820b0e020c3429840ef81f62b7c5958b17163a1c04186833329524902071c22d096d00c62d6803081971934ad298e92b2a5ffc30b408189c6288c2b293c30a1500c60be81da804b0094cc58c79006200146504031804a662c650802533161c5caff85cb193616e40108691193207fc478885b0e7d009638b95ff0b22032c071815701020944012837d007d00960128201185d00960ab80250e2e241c07f998b0061020638b89070f22662c07f803101c6032c355824f010208bc9728c83299a0aec253408181c6662c1178717120e662c07f803125ca032c2a7815701fe662c38b89072936172c0188081252e03bcb5791c90b8e4c42040c7170562491c01f820704ca4fdc2954031a9365f9c212842300620204b5682470805093e99881578e2e6174cc580050a9a038c64182411959038ea4d998b01c6001466240e381c60094004803e804b1c5c3a180cb01fe662c483949b0b961d4c29f800b04a6055c94b82b10049055e39f977d01de593a071c0ff33161c5c483949b2fce109421196b700621d1cc6f96ad0805032e2e5949b196a03fccc585cb049e055c0868005019618e492093ed11e60b74071424f81fe662c38b87910d56241ca4d85cb25ee096431c824f08224c5cbf38425088240fc01887470576637c92a42598e224ce4b5b93170822340412c8627056250243808bc084b323343d589d71781093e31c8d01000a032a07fd98b0e2e1e4433795ff0b22241ca4d85cb049e001407f8b8516d2104412c924111a622044cf8b6304ba5adc98b425d92424c6a128d5a904a103fe07f8717120e662c12780052bfe1644a4d873f0c722d64128c4b30bfa197492040ff8e2e241c1288b47049e57fca4d8b6b01fe2cda129d11725c903fe38880ff061a618438088510b722d9a128d98b049e001438b87910d56241c12884b301fe1a4412c825311e224b4368425384ba03fa128c14f3316093c00287170f221aacaff8591120e526c128869104a6096436788f104bb1eac4eb8b3684b318e40654253ab521a4416d88f311e24fb40ff83d084a305c407f817508b656a42fe424f8e2e241c5ad423d806200a401686dd308208f4064404d809a10b49e394730b9900ee01d8cb0841f03ac0c8820f032509360819ab700e1092e0578ba48493503c60c42458d3e2a84afd8b3e8467030c010846b00f9071e0e3811c845f32842088c82845b0e945814225b22e643a02cc59500b1088625684531232244443a887f11864d2cc3a8479140a267ca2f944b28fe0ad4dde96e507b1087e0cc932a837f06fc03e421d8f3616bc2b18712804f009c556405980b24ca210bda13068108262159ad083ff507c3d59a97144907f609882931665073e34983e883732d44b188c0082231bfc08884fe836f1b5caf441898f3605fe2b381fc826f34dcaa3411f9892248c1d186e329164d7204dc0d90182099417f92970c62026c08f9a5682674d7c3808715056d04ae361862f077e4fd4063823c81231c5cb05407b8782172a03cc6e5036d00be360949b0e7255aa004d8c3040206241de831300321c5c3a981ff0f0e08240bf817b073a6c640218137001200ba030c1e310ae1ff2004c1b9026619dc27b93cd034600242ba98092712111c52c80968013073c0dc84f7279a0bfc00485fb07b66302004c2ff026613dc19b952d24be5ffc03098c12ee601e4b6984490012092494890830256024203cc07b00f251a4b5382448423258c03e417f82f60ef400c817f00d2322c64680c30ef2324c5a7804718ed08261de819b003218c40bd817f2c6e01a44229a570e02081c1cf819b0ebe2444a279971125a320a0c4c18903ff05ecb114189aa6209dc100873b04ee00641008753062617ec044878706f20ef417f83370e2e631c0c494530cee1a24147858d073e0d8c0ff959507be61042448209041b18c404d819b108a52d4be34209b18243d4b469082840305ecb1241fd83e62362011c17d004507ee2cb898083ef1bfc2ce898083e316c4d0740ef81de5af20f5c74501121cfa0dfccb3175a6df457e4163a726061a08fc7012be503c60788d2f0c323482060c19b1429029e03e854f1059022604480a703d61be4060838d0776047c0b181bf014a03a208fc089014e07ac06083bb00ee05f437c98bd09d613cc1a6810f023e162c2d6819883db1d24afa411f88d2160c08f41eb814e1d5404485fb0716053e0be8068802300440a740d9802203620f4c0110861075600882c4839700444ae41c7802252ea0e2c0110ba906ee008966a8363004475041ad802207da0d2c0111ee1068600883ce833f004462f419d80226c220cdc0112a6d0666008879e83270044660419180222c120c3c01118e506160088c0c82eb00445c0417180222e3a0b5c01116b905860088c4e82b700446794157802234f20a8c01118a905360088c56829700445b941478022331a0a2c0111a75)))) (q (q (ReplayFast.packedGroup 6 0x5ac02b801900021a444a88b5516a62b345a686b10966116c2ca81ff1c5221ec45b88f1094212942e485cd144e033c0a982f3009900ae1ca85cb00ae0004005817b31fe0e641cb867f05220c6c0218005068202ac5aa400b8102002ccac85cb099600241ca805700022e1c0bd8e9d03fa0e641cb800532ae090c1fd833918960cac59a400b80120204cac802500ee045c015810f0b96015c38b875700022e1c064817b1d3a06b4108839916ca002c210997d005e07845f085cd0f0a22dc0cd97c729022112040c3950b96015c3ab8001010205ecc7f83992c6e0ca40e986770cfe0a4403b84d5012e2e1c06492691f763adc51a9022810300241ca85cb00ae0004265808102f663fc5c390892b123bbc1cb85bb000a655a040c5cb00ae043c0bd98ff1dde2cf45a1813116822b8c2c885bb048901762ca81ff2899015e1e1805d28c6000402b82ed01ce1e6c155863103362bec57a80470e02695a02ec00100ae0bb4073879b0556043c2dd863103362bec57c8af5152a2b4a02bc0ad0786043c000869101ce1e6c359800902f66c6402e8e9d0b76660c040988f073e0034337867f0cfa0e7418493b327866314240875d1232230c36986d1095218e42449ac100ae2f4c5ef836b1c65017605f8c9b175a31f457e8ca70b3e017205fc0bf18f22ff457a8c7b02662e9205fc691144e23c43d581ff15f64d7c5d540ad81ce1e6c00086b3021e0f0c03e810300e206442ca827b0d2a27040d980bf0c3e06740a381870bde030c28a80ad0325039e1e1802481bb040cd688c7681ab168c167403183e600c205ac0e7047901961e082128097215405a400f8f561d2474d81788003320c5818065001e00043cd8ccc8003003c000806516b669e4666400f81ba012c07d869f01f2168c35d800f284a03543868ca0801f003c07d8d170ce62f3206ac0fb0d3e5d3c06a870101ed037603280f101f5012e000806501ba16c42b38a23188a012c0f994352b1a09a4bf085693581012e2d88a230ace56349e18c45026a07cca1a8143046e2d6a000c0dd000232840328001022a03e42bb811101de03ec34f845b0e1a211c07c80fb0bde1b5c65f804b2c2104560888ccc8003003c64980650b6203ec078800103e60462000d55707ca2ab408a800081e30e9c14c4001895209ec35f80fb0d3e03e422d874919f60004400943310ee2464c3d935f01ed019664180f100ca052407c80fb196e243458140818b76660c3608080829365b45ad406581ba333403280f901f6508c6414113833200fa078c0f90aee003c07d80f1192632846419a8b115a246cae18cbf009631c4aa087011765019607d8065165104462b6948c81f332b406e94e7354a6aa40cc8cb71906132cd9a8c7081ef2ef40258bea81bb003c6494065809657c202dc1130e9205b4a5b8911036d003e032800f06fa016c6568c8332e222b448d81bb2c2a03ea032c0dd199a01942db800f00b603ec37f99151906059463840dd80ca003c07d8a3916b605f4cc0974518e22ecc1d699a880cb03ec02d86ff1942153c0328ccd19061664ac9998118e1019602d800f01f6320c2a7859b09b21c3408886ff0226225429180f91bca56bc9ba80dd281e0194c1c400f801e03dc04a8cac81ef03ec07b8ccd187a016c37f84db2be6361c650870f2a62302a07bc0fb00b630f40878c83195a1654714869f1605003e07b800f029203ec37f8a39021e2d1c3af891910fe21d40878c4d0d7e16e41c9857701f6016c2df874902e666043f88c2d0996310c3e1869d2a36114c23c8f35286650c2007c0fb0dfe1d7c488800f289e016c0bb8cac801f05240b48393187a1d5407d805b0dfe16fc3af891b0f5a24449a581572c620a2cc5e83bf0c5e089c37c83190d96057c69693753556003a0afc0fb00b61bfc3af8911269651fc66286c309a21a340af870f1a66320a0afc2491835055e02d85bf02ae16dca0896ef0982171410f414980b616fc07b8149033230f40c6916882af016c0ab815f0d7a268c650415f96f2503c5b6415780b616fc06c414981ee0e4c07d805b0b7e1bfc087875f12361eb40a48c5326ea6604621414980b6043c2dc83930b7e05f4ced84cb1886457a07bccad09b603ec02d86ff0ebe2444a278a25190503cea9880090332026a04ac39f0129016e65b805b01e666dcc8b80fb0dfe33346418ca133d631c2079ccad199a320c07d99a5115a246c581935f1765016e02d879b272215342d995b3195a320c662817f04823282071c183064102d6326861331ca19bcc43404b81c61004a7e954526c209bc07184010a26113c02580b509165c840d581a302f603b2056c71f0d8202b2077c81501dd038e30383ff019a038c40a80f10292514469a40efb19e3442071c0fb01c62c0c1d38bb281c7551406695b70c0e18e40718b2116562c5c1f88b1c81c7038c9b095450a220334adb86070c7203ec0778bd517ba2fbc5e2845b0be2490435b88cd02f662f46878b3881df03ec34f80e326c255141378219005a5ffc28880cd2b6e0454303820b0e02055c077836b0a5e0cd2077d6b7022a18e407780f30b7a331407d87010d3e4d7c92b931912322444311862111a24d2cba780f71a5903ce3ab871701e6510a077c0fb0e021a7c3ab8639097e4d7c07784d7122e2334491883506660c2c0af80f7132a309460c97111841) (q (ReplayFast.packedGroup 6 0x8c73d8102809300842a780c2806b01c4021801d006a01242cf859302190126096859502b500d600e8021004600d422b8043003a1c5c03e954d115621fc011869302d6040c05586c500ed00d60118043030a1c5403e86b309ba115c34984bb2a9a229c45588a9289e4d6443a88c3112a22d401a84730d9e1b4c02485c9086a0bbc2a99a408087006400ec18932da05ac08e807d0506010c01186930792623c2c2851502062c540ce8071003a030a021c04303090166229845701e9010e02d80430cfa520ccb6811d033e016202dc33732da008c34983ad023a040c03e816b0e9e114c358828300b2539c06181bb358e11940c985f134da051a02cc07d0206132c0d0805900e1008e0c3805b004627144e48c6b17461c040008c6300ce65b411a8c6680cf008c0008c630d22016c635800702c62e8c380875d12224e0c616830d16966c6c02399bf075a31a40b485d68047008c63a405b8046033c63a40238002008c0c386af0192016c63286ff363e24449a580672a62319c386999f02de31a2033c1870046032402d8c650dfe6c7c488934b015e02d45fd405b80b60eb401180c902f66c641b2853700ce18bc24f80ae80cf016c3b8880a80b7016c6328067006231a4011817b030e032403483032cf262642d18709060a3042034c1870e020a62033c0230ee2066403380690ee203240564069873e02ba033c17b00d20efc0729a59252d016e02d8591030e1bfc011806718d2210cca1839f31322fea033c1870dfe008c2d085a318ce6794a988c1080b7061c37f80230d160c0c1cf80bd18d1008e0008023185a061c34881bb00cd008e02d8023006231a202dcc6308b61aec073802306d2560c63340238046058c6328c2d01d20ecc0738187174631ac5a5830d00b6319c04c8585015d016e37f870d09b2166c02d402381ce008c0b180af830e31a40578c6281d3061c61680e9023e2e8a074c59101d2319c0738c2d030e31ac2ce80c518ca03bc66b809916c236ac5dc40ef830e1bfc5548c7081d303a4077859b19a503be0c38c2d023e2ee4074c187185a039c2d2811f000231ac386818705a607dc63280231775039e5fd8c2d030e54445d140d38e020e8c3a5935f04fe1a7c48c9b312e9d03462f287810a85033e164800081932e8c2a48186818f1e1c3c68024818301dc0a340bfb302171205ac6af0e1e05ba016c5a9005902b60cc92dc807b31045af98a9176d00c62d6802d83e666dc074802d00621d54d52991502fa64a40eb86ed007a049c2fc9a630bc900f60be822480631d54018991501a605f4c9486f90dda02b405f85e5016a00f205fc0d3005a02d4d31813e816b02246d240ad8bd2179c225803d078a041c11d837680cf26d45a54031b2521bb43aa80310bca00f40c7817d354a03b40d3403181a600a4c2b803103865d74c0d80d300524f34033408587da11ca03bc4b30d6221fc46184a12b4e697a039c69103fe16542599a60802b158c27181e10bce63dc55685e50a1601cc51181010e7212a410e851509ee16fc1bd9829002a01dc0e68a99016a307cc2b846d090a556410b8dd3010a08e41cf80ed001602b449a82ed0da64a4447885571036227415394b113fd02b60f389ff1f8101de0f085630bca138cc7b8a23293e2ab44cc8101043a076c05683cd0eae183c2bd80770716085a056c43f3436107a00ac999038605ec0ca819703820b7c1fc81bb204200547dc8215146901de0f08563372601dc26785e4815700840a381031216061a04ec0050331020ecb68043311e19bc04140178f32005a04bc103095a061a001c0030ada0662048c71b2a3215942bd8a232e1e575c9e197e1090e0664264811881030304c61803e80ff16c408c407b986e30c45378c3280cb2fdc6208c35185e30c438795aa80c31a4451388f10f5607fcd688c8a80af1a4449686f31c466672028c5632b1a1794254848e80971c342d087011af500be6588c352a22300a015c69d0eb90066002948c8017002c00c814f16a500660038b5f000205ac59a8acd26be24449a599d516a254c459d870f31222d32005c00700020eb40b5815d12461eac4eb8b34800f001c17f88af051602443628007267606a4cb6862f001605ecb18813f32f9002e1e08091000e01ec000802b001a07244ce962f038a655a004c3190139001e00c800700ae000408784cb00122e1c00592892652211449686310f0e2392005c10f00ae0064003800900022e1c1e1800b073e132c021820d2511002600c80010786001c005800d073e06b40bd9b1900121c5c3ab86c505160194196996d0c5e58bc06397ff0066243c025807f01a2069453b86392bae0202003c061005e1b1414583c102f658bc3179b1900a2636c15e868d00f60004015800d04b60d0437c996d00120e7c457809100ae1c5c3b8875706fa020431c9957038a01dcdc9810500ca0cb42698ebd08ea06f4487814132f2102c21c84150462078c3fa87fb0fda214c00383b728e624ec12f91e880c300bc362817b2c5e0af4346862f00f600041e0802b001a096cd8c834100a200241cf809100ae1dc41be80810c72655c0e280773726019419684d31d7a06f40d7887102820edc4828060810306fc0408a8f1232230cd2f8ba515ea6df463f408181d6083c0c9810301861c1c302402f821e00ba026c69109661654489402f80ae) (ReplayFast.packedGroup 6 0x3477940558026074434896eb1232230ca2f825f10ea3604256845308f2073c43f9ad70d62297402a8db5005a0a5c575405581ae097c25686b10be2191c46a88d710ce1f24a5883d90586021cddf81550db602ea029c6b100261a446468c97000e014c3bc813680a730c400980531232230c01a945e80a71de4aa3403584be12b422980130d2221d46c08479086a00b42f785f10be60fcc4598862805b114c35886910e9268cc6da808d03b1008601887710332132c08d401d806266dc04a802300261a4400e8c9b17523e2c48c887500420274ad1965918f100864e78022803b007401184cb0042539c65d4021943e539c0cc401d812a1dc40cc870d0026008c2658a1f175a1d9c63e4013803a03f40168021006a01f42cd9aaf124e230c00980230466014cb864013805a008400e80fd006a01f4d57892711a22494386874b002601c426e8055013603ac0c989970102061202ac071005a008400e80fd006a01f4d578923283e07a2009c02d0042007407e803500fa6abc49288950b361c3402a80c3002606c40c54055805a008400e80fd006a01f4d5789270b360152009c01d01fa00b4010870d006a01f4d578925112a166c061818b081a066402d8239124e230c05387df0025016e38c80cd07fe19344fe81670e7d00d601a809680ab2344a6e802d0042007407e8053013603ac0c9961b032100d600e80fd005a0084d5b8102805b007407e803500aa01f401680af00e1015601a801d01fa165c04c4035803a03f401a805b00e20154055807c80ab016c038803503221a5438d801d01fa1abc2b381f30b621794d7184a9124e02b443f88c300461b4c367819b0c72015408183690186116c06884a1030a136c2528135081a1c3c06a80b90a824ecc0b4854b00da5bf414480a4810300740cc8080806b00d404cc05b00e100d600e80fd0d5e00d43bb947f0e1e051c0c280992a62071a01ac3ad003a03f43578927124621fc461941f006a01f405880c309b6040c22d858102d207cc2d8807f19da076a058c1910d2a007407e8055348612a40f9807e806b248ca0f8927003a00d407e40af8b46040a056c693003a03f43579ae30d72249c06188c300aa1b3a055c9dd35c622b44938035806a07a202dc01d01fa00b4ced85b700fa040c2ce805a806b01542b2801d01fa230cb86802311da02b200ec0350fca01f42a6801d018602bc038882d020500d601a80ea814f18e40554035806a062403e8007023a0c3400e80c30e0e02bc03884db0e9e040c358845b0b2a65c425988ab115221fc250840d32da16ec0b58543050604f4cde8185032657b4ad28146806b52340818021003a030c05780a700e100763948771000e00d405888ed0326007411c80eb0e0a56341f2860310ca23cc10e80ab00f902c60108729015e01c4081859f0162523403e40b1800e06ec0768ef3023a064413f869501d602bc0388771006a040c02984b308b6022c2fe88bf028e586cadb8192815f1dc40039981006902b611c80aa812f00c4038405580aa1c6c31c8565003a254cac681990022138c04b80ad27866e52056c4e3015a05644b840adb1d219bcbf1856903e1025e00e86390aca5634008871b0326264421e863b02b2080c0a34055803a03f4081871b0c7215940f580710b46116c4a995db03320044aa28193047218ec0a39a9b2a8a064c2f78125030a60a43879a1b02d6211c0c8401d8c721d4c003801d2a8a064c31d8147155a15942bd86c12bde048cd6083472eed014e31c851500a603f40038005006a55140c9863b028e1c5c395997932161d1420e9595043610fcdc98a590a1608fc24580b300a9014e0818053020618e412681eb0e32051c31d81932a8a008c04b8f9e80a715342b6807d0e1a12cc35880528157697c081409baa8a56dc31c8147036223d2024c5bf033215dc0708049058d016e26587bf043d01262bb85bf01c207d434880492846116c25981ff00ba01cc509887b11e2054c46584a103de5ff2024c0490b7e06646438ba50e0207ec033870b004e026464040498aee16fc07081f50d22026c06e8c77190e246437f82093542136c09488c3075a1c3c6408bfd0036016c5a683b30091026e34894231c52325a02bca8f1232230c3489a5f00d21b44033857700ad01de4748c7880d31acc5a6406780b603b40dd806900ce16fc05682ff0d2249ac4968aa1162a0dfa034c2ff0b2a24b4935406780b606ec5478919118616fc07680ad007e1a44033806915420dfc513406985fe00dc49687d080cf016c07681bb0b7e02b42dd92d880b7016c2df8007033215dc17f80d90e424a5c2cb8209001603cc176882280b716fc2bb817b0b6a001c0cc8027013501665ce870100932d1c0238c2e808717d42f98e2d33e2395201ac0fd008601f4011801d008600d40d084cb009216e40388023003a010c01a81a1099601240818723004216e402c85910d2629ecaa688ab018e0302024c3c9267e0f1c35581032d86001402d806702a230ec0248a7b0299019e00280212d8639ec2cc854f1e6a4bac033814b02e2539c53d817480cf1d3c2298693050627bc40088811409016e2298693025e04b408481450e9e0a0c2f884110c02649c9a7888111de2334251945f05664fa201ac043006a01f2024c5b929ce0584058854f1cf500d601a801d000a16e4a7380490042))) (q (ReplayFast.packedGroup 6 0x28942ca804d00e6129436c857d008e023a001c01900261a44008876100062e9418680250046000c008801300322e9400e870113a227343488761122e22341be800500ce015c5a68069006e31dc141834f09b6017c0b4802b18f216ecc47813d290a320405b81df0c7600a40418c7f319a4fba015c6910ec2246c3d68917111a2464412859335ce57249ba843505aa1b34af28255057d009638089170e9265b463c84dd143664345fe8c8130de5aac57a80a918fd008e5d2830d0032004c34880110ec224449c1944f00066c6c1c08b4d0cd665b403b401d80260eb41e59b1b16990046001801d00320df400986910d62116c01180ed1de668cc48c96fb0021008e00180cf15f900760678c7c80330df40dd400d801a1b6436a94170b010036d8f8d7b04c62442001c005002601240068cbb190e0df40228b07142e284c0fa891d1986006464b803f08022edc00180ff0a25006622d86912dd6010448c816903e6010cd19400d86fa06ec00980490d22003437f96eb333e26bc32c891118fa2bd45fe8c79270607cc12b824a801b0df4089801303ea003463b8af708b6168c0698ba6801b004c0fa804906fa092c0768f8b2a223bcc488934b33aa003457c8ae3040a0312006c0131f1624449a599d5270607cc348827f01be573404583ad0ca205a4c928c78800b0034003801d002600940dd8019000a008c0678bad18fa1c0401594e91222326c9c1996d162a2d54a7a8c04804b006400e800d000e30dc010c229291900660118013000a003400380190446016200cc0130046001400e800d000e1d240dd94b5151e2464488944f003231e4cb68b15169a00dcd8d8ba4803312ec512859500f1001600e84f7001a001c002802300261a445d58c350f121c0463d88270d620064653875d026e246401a8412803b001400e8c8b002600646539ad11232230c43a8911004612ec0068007186a1a443a484cb18f63cc4358806126f60b6ccee99e3011a694a00ec019001a001c01180130d22115c26587bf1e6200740109ad12ba224442c885950e2e65bc617809f1699008600e801300321efc2658f31004600340038691186e31f438b96eb2ba224642c88e4d32de2d5200ec019001a1dc4011805318ed0066006801903120036002800d0396004c00e80050046008457d8ad30ca6115cd5a859713ae164457c8afd123207cc43a80508043004c00e800500460094016803d05324d7c488934b0042005c329403d8d5e001401180130d2201545d5870100790156009865308ae6ad42cb8c9a807b329c4f38c98805b0094016858f3536044a016c013003a00140118a8f123221d4461802d053207cc2d8870100a2300c02a99e4805b004c00e819912a618e43df849a804b0074002802300260b341d380f10ca6165c5d6401d80460014658800d192e004c5838bb726be246443a801d194a012465d81f30b62014200ec013160e2edc1d3870129d2321a00dc56d150e0d2c511401185322eb2006c0110036007400986ff001a54c4a2998c3073e002c36d8b0736222be2006c00d03e6004401180130d225bac488944f003663d40b484572ba24d2c48c8005002e64941d683c502ba0094a1286f5185d009600986910079004601180130d225bac488944f003663d40b4891910ea0074d7e95d132824d2c461800d0b7e13dc00281f500721b3c369825f03e600440329755142e321c021802c8023004c348801d00465bac48c88c303ea1b4c17586cf0c72006cae880050072005c43a987b07ca115c04284db122e003437f829903da0044a128b19190204ac5a6401183e6330c03f86170022698c46d401b80261a44b75891126960014658801b0043326400b9aac8037004c34896eb123200740028cb1004224449a5800d0dfe009400d8cab28760eb402a81f306d204f4a2e40558ace0eb46588741121205ecd4881f303b64ecc60f807e8037230c0098691000a32c4d2186af0da6097c175863910ea008c63d845308f201549fe801b0e8204ac484401b875a1abc0098691003654c409c4055800a32c463d86af0046004c36f870f1b6a00b401c8279318e30d2012c515000a008c0098691044231ea010c0130d22008cb7589112696003400285912ba232c4d5685b1193100760028827004612b46438023002657442c884ad0952003437f9b1103e6046463c400d8026008c002800d194e32ecae885a3344500360118199139d00160108055000a001c643400580aa00846438055003a31dc0dd8055185e00c4265803100aa008c0098691017e1d9448c88753282230c00286670cc23cec779847908261b3c044800d01ae3b5c79689d10241001601880550046004c3b280bf00b60eb4012808918fa661c48d87ad122e223448c88c300261bfc63c800509b255749ba854f014231fc2c885d1255e2ff40858655078e2f84d22405b8062015401180130eca02fc63e807100b605a41c18ba480e3245c00986ff18f2001426c854f01424b9c1e48bfc80b7004c3b289112706246446188750d2266b45d284510706398cc54970b08f2199420986cf04be6e8202ac021003a00c401184cb00a612b422986b100261a44b75891910ea230c23c945f00aa001c0cc8f3b1b6a0a5c583405580a6004c0e886912dd62464461945f04be21d4256845308f218e402a8cbb186e1c5c01681eb03aa) (q (ReplayFast.packedGroup 5 0x1c0018cb10d5e004c3489531318603cc64c8299059a1c3438088112e9d002e01f800b001a00c40cc400b801a002c0018013196200fc0cc800f005e2eaa007c00300261a445d589332df62d4c488934b18f6503c1b48c98801b004c348800b001a000c0078bab2df6246400284f713d231ec3588afb007e03b4037879b03ca32a422880da801f00340018c8b001e31ec0018013019e65b46538a5d1931003e0098003001a6674132879b194e018463d400db3020012005c003000a30d4cc0800b001a000c61a8013188200c403d400d800a000cced8c348017000c61a9aa90009000e0018011001630dc0068c410042004c001800b1862004461b800d188230bc34886eb031230ca006c0030016004ccd38c2e80170014009800f001a001c3ab80170af615942c786070e5601ac0048027071e060405982910146066400c84e30b1e001455680070eae009c0cc801b0aca1cac2bd8009030202cc03582910146049418d83192bae004c12d81f30b6225c417f800b00fe085c0488483009e0e7c00a918706060ac48cc40198eae15ec2b295d707ca2ab4092831b0612163c38d85910b4651ac14c81b5039a045c048839f15ea31fc1b588c4802f004c00786af001a004434887792a62005c6468af717fe03c43879afb2e9d005e006953102f6004c3bc871b001e001c2bb80050e92136cd6899a7122e24449a580170b2200e4cf2943d075a002cd8c9a9132b218bc12d806d00660c2400f85412bda106c6404017ab7a1c3c5fe400f800e2c1c0098bb726be001c5db800f000a004465d800d00261a4448c94dd122e2edc58387570aee159c00b8cc300764d5c2bd83e52bad005e5db955900ea321c64b8cc908b6136c04981ed181d003e0038005160e004c1d3870116be6d4c13d935f315a0d7c48c813b198500360038577000a004c348874903ea005c0068c8708b62c1c5db8701074e389c64b800f16be6d4c13d8947198628749b0400f800e00340098577002e321c5838bb7194a137422d874926be245c488944f0b0205a4b188c0f03da1fac6648cc30d86032a006c019001a0a64009800703ea4e3c49187ab124e1374ccf870d000a1d249af8f8b15ea2bdc1cf845b06ce05a4b6e8725001e2bfc57199bd06265872006c013000e15dc00b81f518f22be45d4845b0e024d7c1d3800d123235ec0b486df0e1e19b40dc40198026004464d821100962eb2008c0110026001c02440118022000c61740118026000c34886b108b612cc2ca807300ba07fc024815310f623c400384a111960b6c51389ad136210b42b5400380261a4400c80110ec22464488887f289e000c358845b0966) (ReplayFast.packedGroup 2 0x8013000a002c003800308c65bdc05e972901c600c43bc839f0b220eb41df830301b1000e005817b000e000c00280130d2232c457d86af001a300c38782cd17561c049af974f2b4224641d6890929ba6c6412d9a910c5e018c0049923195242549ab8cab07ca08ac408400d8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37800 : (runProg 6 (evenMask 217) (s37800,get4 s37800 0) p37800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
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
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h90 h96 h103 h110 h120 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37800 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3477,Z6953,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z4451 u32 32) u96 96),Z7525,(R u65 Z845 65)⟩,⟨Z1755,(R (R Z5434 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2576,Z6210,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z173 68),Z3686,Z7112,(R u68 Z173 68)⟩,⟨(R u53 Z1033 53),Z4628,(R Z7666 u64 64),(R u53 Z1033 53)⟩,⟨Z1957,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1957,Z1957⟩,⟨(R u117 Z2747 117),Z6381,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3837,(R (R Z7244 u46 46) u110 110),(R u65 Z415 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R (R Z5122 u32 32) u86 86) u96 96),(R (R Z7804 u46 46) u110 110),(R (R Z1231 u86 86) u120 120)⟩,⟨(R Z2161 u46 46),(R (R Z5734 u103 103) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2953 57),(R (R Z6586 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4298 u90 90) u120 120),Z7415,(R u78 Z633 78)⟩,⟨Z1469,Z5290,Z1469,Z1469⟩,⟨Z2321,Z6010,Z2321,Z2321⟩,⟨Z3242,(R Z6763 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3534,Z6992,(R u65 Z25 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4480,(R (R Z7562 u46 46) u110 110),(R (R Z916 u86 86) u90 90)⟩,⟨Z1815,(R Z5484 u120 120),Z1815,Z1815⟩,⟨Z2632,Z6249,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z219 65),Z3729,Z7145,(R u65 Z219 65)⟩,⟨Z1090,Z4666,Z7699,Z1090⟩,⟨Z1998,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1998,Z1998⟩,⟨(R u53 Z2763 53),Z6430,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3881,(R (R Z7274 u46 46) u110 110),(R Z466 u14 14)⟩,⟨Z1294,(R (R Z5168 u86 86) u120 120),Z7835,Z1294⟩,⟨Z2210,(R Z5798 u120 120),Z2210,Z2210⟩,⟨(R u121 Z3037 121),(R (R Z6637 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4344,Z7436,(R u78 Z695 78)⟩,⟨Z1505,(R (R Z5336 u90 90) u120 120),Z1505,Z1505⟩,⟨Z2413,Z6046,Z2413,Z2413⟩,⟨Z3317,Z6816,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3583,(R Z7035 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z961,(R (R Z4538 u103 103) u120 120),(R Z7604 u64 64),Z961⟩,⟨(R u68 Z1853 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2672,Z6302,Z2672,Z2672⟩⟩,⟨⟨(R Z306 u15 15),Z3776,Z7189,(R Z306 u15 15)⟩,⟨Z1153,(R Z4718 u120 120),Z7742,Z1153⟩,⟨Z2050,(R (R Z5641 u32 32) u96 96),Z2050,Z2050⟩,⟨(R u117 Z2843 117),Z6474,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,(R (R Z4148 u86 86) u103 103),Z7312,Z546⟩,⟨Z1358,Z5214,Z1358,Z1358⟩,⟨Z2236,Z5855,Z2236,Z2236⟩,⟨(R u124 (R Z3100 u122 122) 124),(R (R Z6674 u46 46) u110 110),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4406 u120 120),Z7466,(R u79 Z742 79)⟩,⟨Z1594,(R (R Z5366 u90 90) u103 103),Z1594,Z1594⟩,⟨Z2459,Z6106,Z2459,Z2459⟩,⟨Z3375,(R (R Z6852 u46 46) u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3635,Z7076,(R u4 Z155 4)⟩,⟨(R u4 Z990 4),Z4592,Z7641,(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z5586,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R Z6345 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3801,Z7213,(R u68 Z361 68)⟩,⟨Z1177,(R Z5088 u86 86),Z7776,Z1177⟩,⟨(R u57 Z2102 57),(R Z5676 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),(R (R Z6518 u46 46) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4261 u32 32) u90 90) u96 96),Z7386,(R u68 Z587 68)⟩,⟨Z1389,(R Z5247 u103 103),Z1389,Z1389⟩,⟨(R Z2268 u60 60),Z5965,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6719,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z758,(R (R Z4435 u32 32) u96 96),Z7493,Z758⟩,⟨(R u65 Z1703 65),(R Z5396 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,(R Z6166 u64 64),Z2500,Z2500⟩,⟨Z3422,Z6904,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,Z6964,(R u1 Z11 1)⟩,⟨Z859,(R (R (R Z4455 u32 32) u96 96) u120 120),(R (R Z7535 u46 46) u110 110),Z859⟩,⟨Z1763,(R (R Z5438 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2585,(R (R Z6218 u46 46) u110 110),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z180 1),Z3707,Z7118,(R u1 Z180 1)⟩,⟨(R u117 Z1062 117),(R Z4636 u120 120),(R (R Z7674 u46 46) u110 110),(R u117 Z1062 117)⟩,⟨(R Z1971 u110 110),(R (R Z5608 u32 32) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2751 117),Z6390,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,Z7251,(R u65 Z424 65)⟩,⟨Z1235,(R (R Z5127 u86 86) u103 103),(R (R Z7813 u46 46) u110 110),Z1235⟩,⟨Z2177,(R (R Z5743 u103 103) u120 120),Z2177,Z2177⟩,⟨Z2999,Z6602,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4317 u32 32) u96 96),Z7421,(R u79 Z639 79)⟩,⟨Z1473,Z5296,Z1473,Z1473⟩,⟨(R Z2344 u110 110),Z6021,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3246,Z6782,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7010,(R u65 Z29 65)⟩,⟨Z938,(R Z4498 u120 120),Z7572,Z938⟩,⟨(R u4 Z1822 4),Z5493,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z6270,Z2639,Z2639⟩⟩,⟨⟨Z244,Z3737,Z7156,Z244⟩,⟨Z1101,Z4672,Z7710,Z1101⟩,⟨Z2030,(R (R Z5626 u32 32) u96 96),Z2030,Z2030⟩,⟨(R (R Z2805 u86 86) u120 120),Z6442,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z493,Z3885,Z7281,Z493⟩,⟨Z1302,(R (R Z5179 u86 86) u120 120),(R (R (R Z7839 u46 46) u64 64) u110 110),Z1302⟩,⟨Z2217,(R Z5807 u120 120),Z2217,Z2217⟩,⟨(R u121 Z3041 121),(R Z6649 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4364,Z7442,(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1536 78),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2428,Z6057,Z2428,Z2428⟩,⟨Z3325,Z6823,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,Z7047,(R u4 (R u1 Z90 1) 4)⟩,⟨Z968,(R Z4551 u103 103),(R (R Z7619 u46 46) u110 110),Z968⟩,⟨(R u68 Z1860 68),(R Z5535 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2691 u60 60),Z6318,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z330 u103 103),Z3783,Z7194,(R Z330 u103 103)⟩,⟨Z1160,(R Z5058 u86 86),Z7749,Z1160⟩,⟨Z2071,(R (R Z5646 u32 32) u96 96),Z2071,Z2071⟩,⟨Z2865,Z6486,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z555 4),(R Z4160 u86 86),Z7337,(R u4 Z555 4)⟩,⟨Z1370,Z5228,Z1370,Z1370⟩,⟨Z2240,Z5878,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6686 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4423 u32 32) u96 96),(R Z7473 u64 64),(R u79 Z746 79)⟩,⟨(R u79 Z1598 79),(R (R Z5372 u90 90) u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6122,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3382,Z6861,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3644,Z7083,(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),Z4600,Z7646,(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),(R (R Z5590 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6350,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3808,(R (R Z7223 u46 46) u110 110),(R u68 Z371 68)⟩,⟨Z1181,(R Z5101 u86 86),(R (R Z7783 u46 46) u110 110),Z1181⟩,⟨(R u121 Z2119 121),Z5697,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2929 57),Z6526,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z599,(R Z4266 u90 90),(R (R (R Z7394 u46 46) u64 64) u110 110),Z599⟩,⟨Z1393,(R Z5261 u103 103),Z1393,Z1393⟩,⟨(R u124 Z2276 124),Z5974,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3205 u110 110) u122 122),Z6736,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4439 u32 32) u96 96),Z7503,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1723,(R Z5402 u90 90),Z1723,Z1723⟩,⟨(R Z2504 u110 110),Z6174,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3428,(R Z6916 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,Z6972,(R u1 Z15 1)⟩,⟨Z885,(R (R Z4464 u32 32) u96 96),Z7546,Z885⟩,⟨Z1782,(R Z5443 u103 103),Z1782,Z1782⟩,⟨(R Z2607 u122 122),(R Z6230 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z202 65),Z3713,Z7126,(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),Z4651,(R (R Z7678 u46 46) u110 110),(R u117 Z1069 117)⟩,⟨(R Z1975 u110 110),(R (R Z5612 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2755 53),Z6405,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3873,Z7255,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5137 u86 86),(R Z7822 u64 64),(R u57 Z1248 57)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5749 u103 103) u120 120),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3013 57),(R (R Z6614 u46 46) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4322,Z7426,(R u78 Z680 78)⟩,⟨Z1479,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1479,Z1479⟩,⟨Z2401,Z6030,Z2401,Z2401⟩,⟨Z3259,(R (R Z6789 u46 46) u110 110),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3551,(R (R Z7018 u46 46) u110 110),(R u65 Z33 65)⟩,⟨Z944,(R Z4518 u103 103),Z7578,Z944⟩,⟨(R u4 Z1831 4),(R (R Z5511 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,Z6285,Z2660,Z2660⟩⟩,⟨⟨(R Z254 u14 14),Z3750,(R Z7162 u64 64),(R Z254 u14 14)⟩,⟨Z1134,Z4690,(R (R Z7719 u46 46) u110 110),Z1134⟩,⟨Z2036,(R (R Z5631 u32 32) u96 96),Z2036,Z2036⟩,⟨(R u53 Z2809 53),Z6450,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4124 u86 86),(R (R (R Z7289 u46 46) u64 64) u110 110),(R Z518 u15 15)⟩,⟨Z1311,(R (R Z5189 u86 86) u120 120),(R (R (R Z7845 u46 46) u64 64) u110 110),Z1311⟩,⟨Z2222,Z5822,Z2222,Z2222⟩,⟨(R u124 Z3086 124),(R (R Z6657 u46 46) u110 110),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4371 u32 32) u96 96),Z7451,(R u79 Z734 79)⟩,⟨Z1566,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1566,Z1566⟩,⟨(R u79 Z2434 79),Z6078,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3351,Z6831,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,Z7062,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),Z4558,(R Z7626 u64 64),(R u4 Z976 4)⟩,⟨Z1871,Z5549,Z1871,Z1871⟩,⟨(R u124 Z2701 124),Z6329,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3789,Z7200,(R u4 Z340 4)⟩,⟨Z1164,(R Z5072 u86 86),Z7757,Z1164⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5654 u103 103),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z2881 u64 64),Z6501,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4201 u32 32) u96 96),Z7345,(R u4 Z563 4)⟩,⟨Z1375,(R (R Z5238 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2247,Z5906,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6693 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4427 u32 32) u96 96) u103 103),(R Z7478 u64 64),(R u79 Z750 79)⟩,⟨(R u1 Z1663 1),(R Z5382 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6142,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3388,(R (R Z6878 u46 46) u110 110),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3671,(R (R Z7091 u46 46) u110 110),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R Z4608 u120 120),(R Z7651 u64 64),(R u68 Z1013 68)⟩,⟨Z1937,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6362,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3827,Z7230,(R u68 Z378 68)⟩,⟨Z1192,(R Z5114 u86 86),(R Z7790 u64 64),Z1192⟩,⟨(R u121 Z2126 121),(R (R Z5721 u103 103) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),Z6550,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4280 u90 90),Z7400,(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1418 u60 60),(R Z5267 u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2284 124),Z5982,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3211,Z6746,Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z4443 u32 32) u96 96),Z7510,(R u79 (R u78 Z786 78) 79)⟩,⟨Z1735,(R Z5410 u90 90),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6182,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,Z6935,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z6981 u64 64),(R u65 Z21 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4468 u32 32) u96 96),Z7554,(R (R Z911 u86 86) u90 90)⟩,⟨Z1794,(R (R Z5460 u103 103) u120 120),Z1794,Z1794⟩,⟨(R Z2611 u122 122),Z6238,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z212 65),Z3722,(R (R Z7133 u46 46) u110 110),(R u65 Z212 65)⟩,⟨Z1081,(R Z4657 u120 120),Z7688,Z1081⟩,⟨Z1985,(R (R Z5617 u32 32) u96 96),Z1985,Z1985⟩,⟨(R u53 Z2759 53),Z6422,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z456,Z3877,Z7266,Z456⟩,⟨(R u121 Z1279 121),(R (R Z5146 u86 86) u103 103),(R Z7831 u64 64),(R u121 Z1279 121)⟩,⟨Z2195,Z5759,Z2195,Z2195⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6626 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4338,Z7431,(R u78 Z686 78)⟩,⟨Z1497,(R Z5322 u90 90),Z1497,Z1497⟩,⟨Z2406,Z6038,Z2406,Z2406⟩,⟨Z3293,Z6798,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3570,(R Z7026 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z952,(R Z4526 u103 103),Z7588,Z952⟩,⟨(R u4 Z1837 4),(R (R Z5515 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,Z6294,Z2666,Z2666⟩⟩,⟨⟨Z281,Z3761,(R (R (R Z7169 u46 46) u64 64) u110 110),Z281⟩,⟨Z1143,Z4706,(R (R Z7727 u46 46) u110 110),Z1143⟩,⟨Z2042,(R (R Z5636 u32 32) u96 96),Z2042,Z2042⟩,⟨(R u53 Z2819 53),Z6469,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4137 u32 32) u86 86) u96 96),Z7295,(R u79 Z532 79)⟩,⟨Z1346,(R (R Z5204 u90 90) u120 120),(R (R (R Z7851 u46 46) u64 64) u110 110),Z1346⟩,⟨Z2230,(R Z5843 u120 120),Z2230,Z2230⟩,⟨(R u124 Z3096 124),Z6666,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z738 79),Z4382,Z7459,(R u79 Z738 79)⟩,⟨Z1590,(R (R Z5352 u90 90) u103 103),Z1590,Z1590⟩,⟨(R u79 Z2443 79),(R (R Z6086 u46 46) u110 110),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3357,Z6839,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3613,Z7071,(R u4 Z146 4)⟩,⟨(R u4 Z984 4),Z4582,Z7633,(R u4 Z984 4)⟩,⟨(R u53 Z1881 53),(R Z5568 u120 120),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2721 53),Z6337,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3795,Z7205,(R u4 Z347 4)⟩,⟨Z1172,(R (R Z5079 u86 86) u90 90),(R (R Z7763 u46 46) u110 110),Z1172⟩,⟨(R u57 Z2086 57),(R (R Z5659 u103 103) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),Z6510,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4220,Z7377,(R u68 Z580 68)⟩,⟨Z1379,(R (R Z5242 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2264,(R Z5950 u64 64),Z2264,Z2264⟩,⟨Z3158,(R Z6706 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4431 u32 32) u96 96),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u79 Z754 79)⟩,⟨(R u65 Z1692 65),(R Z5389 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,(R (R Z6153 u46 46) u110 110),Z2490,Z2490⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3680,Z7107,(R u68 Z169 68)⟩,⟨Z1023,Z4620,Z7660,Z1023⟩,⟨(R Z1948 u46 46),(R (R (R Z5599 u32 32) u96 96) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2742 117),Z6373,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3831,(R Z7237 u64 64),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R (R (R Z5118 u32 32) u86 86) u96 96),Z7797,(R Z1207 u32 32)⟩,⟨Z2145,(R Z5730 u103 103),Z2145,Z2145⟩,⟨(R u121 Z2944 121),Z6573,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4288 u90 90),(R (R Z7407 u46 46) u110 110),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u124 Z1430 124),(R Z5281 u120 120),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2316 u46 46),Z6001,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3233 u64 64),Z6756,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4447 u32 32) u96 96),Z7516,(R u1 Z817 1)⟩,⟨Z1744,Z5424,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6194,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,Z6944,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3486,(R (R Z6955 u46 46) u110 110),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z4452 u32 32) u96 96),(R (R Z7527 u46 46) u110 110),(R u65 Z849 65)⟩,⟨Z1760,(R (R Z5435 u32 32) u96 96),Z1760,Z1760⟩,⟨Z2581,Z6213,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z174 68),Z3691,(R (R Z7114 u46 46) u110 110),(R u68 Z174 68)⟩,⟨(R u53 Z1038 53),Z4630,Z7667,(R u53 Z1038 53)⟩,⟨Z1962,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1962,Z1962⟩,⟨(R u117 Z2748 117),Z6382,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3839,Z7246,(R u65 Z418 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R (R Z5123 u32 32) u86 86) u96 96) u120 120),Z7806,(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2164,(R Z5736 u103 103),Z2164,Z2164⟩,⟨(R u57 Z2954 57),(R (R Z6588 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4299 u90 90) u120 120),Z7417,(R u78 Z635 78)⟩,⟨Z1470,Z5291,Z1470,Z1470⟩,⟨Z2332,(R (R Z6013 u46 46) u110 110),Z2332,Z2332⟩,⟨Z3243,Z6779,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3539,Z6995,(R u65 Z26 65)⟩,⟨Z917,Z4482,(R (R (R Z7563 u46 46) u64 64) u110 110),Z917⟩,⟨(R Z1816 u103 103),Z5488,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2633,Z6250,Z2633,Z2633⟩⟩,⟨⟨Z225,Z3732,Z7146,Z225⟩,⟨Z1093,Z4668,(R (R Z7701 u46 46) u110 110),Z1093⟩,⟨Z2000,(R (R Z5623 u32 32) u96 96),Z2000,Z2000⟩,⟨(R u117 Z2784 117),(R (R Z6433 u46 46) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3882,(R Z7277 u64 64),(R u78 Z473 78)⟩,⟨Z1296,(R (R Z5174 u86 86) u120 120),(R Z7836 u64 64),Z1296⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,⟨(R u121 Z3038 121),(R (R Z6638 u46 46) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4346,Z7438,(R (R u78 Z700 78) u110 110)⟩,⟨Z1507,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1507,Z1507⟩,⟨Z2415,Z6049,Z2415,Z2415⟩,⟨Z3319,Z6820,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,Z7038,(R u68 (R u65 Z65 65) 68)⟩,⟨Z964,(R (R Z4540 u103 103) u120 120),Z7606,Z964⟩,⟨(R u68 Z1854 68),(R Z5521 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,Z6305,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z309 79),Z3778,Z7190,(R u79 Z309 79)⟩,⟨Z1156,(R Z4719 u120 120),(R (R Z7744 u46 46) u110 110),Z1156⟩,⟨Z2052,(R (R Z5642 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u117 Z2845 117),(R (R Z6477 u46 46) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4150 u86 86),Z7314,(R u4 Z548 4)⟩,⟨Z1367,Z5215,Z1367,Z1367⟩,⟨Z2237,(R Z5865 u120 120),Z2237,Z2237⟩,⟨(R u124 (R Z3101 u122 122) 124),Z6678,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4419,Z7468,(R u79 Z743 79)⟩,⟨(R u79 Z1595 79),(R (R Z5368 u90 90) u103 103),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2461,Z6110,Z2461,Z2461⟩,⟨Z3376,Z6854,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,(R (R Z7078 u46 46) u110 110),(R u4 Z156 4)⟩,⟨(R u68 Z999 68),Z4594,(R Z7642 u64 64),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),(R Z6346 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3803,Z7215,(R u68 Z365 68)⟩,⟨Z1178,(R (R (R Z5089 u32 32) u86 86) u96 96),(R (R Z7778 u46 46) u110 110),Z1178⟩,⟨(R u121 Z2112 121),Z5687,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2922 57),Z6521,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4262 u32 32) u90 90) u96 96),(R Z7387 u64 64),(R u68 Z589 68)⟩,⟨Z1390,Z5251,Z1390,Z1390⟩,⟨Z2269,Z5969,Z2269,Z2269⟩,⟨(R Z3183 u46 46),Z6725,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4436 u32 32) u96 96),Z7495,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1706,(R Z5398 u90 90),Z1706,Z1706⟩,⟨(R Z2501 u110 110),Z6169,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3424,Z6905,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z6965,(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z4456 u32 32) u96 96) u120 120),Z7540,Z864⟩,⟨Z1764,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1764,Z1764⟩,⟨Z2598,Z6222,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z181 1),Z3708,Z7120,(R u1 Z181 1)⟩,⟨(R u117 Z1064 117),Z4642,Z7675,(R u117 Z1064 117)⟩,⟨(R Z1972 u110 110),(R (R Z5609 u32 32) u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2752 117),Z6393,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3861,Z7252,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5131 u86 86),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u57 Z1239 57)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5745 u103 103),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3010 57),Z6606,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4318 u32 32) u96 96),(R Z7422 u64 64),(R u79 Z640 79)⟩,⟨Z1474,Z5297,Z1474,Z1474⟩,⟨(R Z2345 u110 110),Z6022,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3247,Z6785,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R (R Z7012 u46 46) u110 110),(R u65 Z30 65)⟩,⟨Z940,Z4508,(R (R Z7574 u46 46) u110 110),Z940⟩,⟨(R u4 Z1825 4),Z5494,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,Z6273,Z2645,Z2645⟩⟩,⟨⟨(R Z249 u14 14),Z3738,(R (R Z7159 u46 46) u110 110),(R Z249 u14 14)⟩,⟨Z1129,Z4676,Z7712,Z1129⟩,⟨Z2032,(R (R Z5627 u32 32) u96 96),Z2032,Z2032⟩,⟨Z2806,(R Z6446 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z514 u15 15),Z3886,(R Z7282 u64 64),(R Z514 u15 15)⟩,⟨Z1305,(R (R Z5183 u86 86) u120 120),(R Z7841 u64 64),Z1305⟩,⟨Z2219,(R Z5812 u120 120),Z2219,Z2219⟩,⟨(R u124 Z3083 124),(R Z6650 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4367,(R Z7443 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z5344 u32 32) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2430,Z6058,Z2430,Z2430⟩,⟨Z3331,(R (R Z6825 u46 46) u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3593,(R (R Z7049 u46 46) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z969,(R Z4552 u103 103),Z7620,Z969⟩,⟨(R u68 Z1862 68),(R Z5536 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2692 u60 60),Z6321,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z334,Z3784,Z7196,Z334⟩,⟨Z1161,(R Z5059 u86 86),Z7751,Z1161⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5648 u32 32) u96 96) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2875,(R Z6490 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4174 u86 86) u120 120),(R (R Z7339 u46 46) u110 110),(R u4 Z557 4)⟩,⟨Z1372,(R (R Z5235 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2241,Z5894,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6689 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4424 u32 32) u96 96),(R (R Z7475 u46 46) u110 110),(R u79 Z747 79)⟩,⟨(R u79 Z1599 79),(R Z5376 u90 90),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6126,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3384,(R (R Z6870 u46 46) u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,Z7084,(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),Z4602,(R (R Z7648 u46 46) u110 110),(R u68 Z1008 68)⟩,⟨(R Z1919 u103 103),(R (R Z5591 u32 32) u96 96),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2735 53),Z6353,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3809,(R Z7226 u64 64),(R u68 Z372 68)⟩,⟨Z1182,(R (R (R Z5102 u32 32) u86 86) u96 96),Z7784,Z1182⟩,⟨(R u121 Z2121 121),(R Z5704 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),(R Z6532 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z618,(R (R Z4272 u90 90) u103 103),(R Z7397 u64 64),Z618⟩,⟨Z1394,(R Z5263 u103 103),Z1394,Z1394⟩,⟨(R u124 Z2278 124),Z5977,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3206 u122 122),Z6740,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4440 u32 32) u96 96),Z7504,(R (R Z783 u15 15) u32 32)⟩,⟨Z1724,(R (R Z5404 u90 90) u120 120),Z1724,Z1724⟩,⟨Z2505,Z6177,Z2505,Z2505⟩,⟨Z3430,(R (R Z6928 u46 46) u110 110),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,Z6976,(R u1 Z16 1)⟩,⟨Z887,(R (R Z4465 u32 32) u96 96),Z7550,Z887⟩,⟨Z1787,Z5447,Z1787,Z1787⟩,⟨(R Z2608 u122 122),(R Z6232 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3718,(R Z7127 u64 64),(R u65 Z206 65)⟩,⟨(R Z1070 u86 86),Z4652,(R (R Z7682 u46 46) u110 110),(R Z1070 u86 86)⟩,⟨(R Z1976 u110 110),(R (R (R Z5613 u32 32) u96 96) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2756 53),Z6406,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z436,Z3874,Z7259,Z436⟩,⟨(R u121 Z1274 121),(R (R Z5141 u86 86) u103 103),(R (R Z7827 u46 46) u110 110),(R u121 Z1274 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5755,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3014 57),Z6617,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4328 u103 103),Z7427,(R u78 Z681 78)⟩,⟨Z1487,(R (R Z5316 u90 90) u103 103),Z1487,Z1487⟩,⟨Z2402,Z6033,Z2402,Z2402⟩,⟨Z3260,Z6791,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7021 u64 64),(R u65 Z34 65)⟩,⟨Z945,(R Z4520 u103 103),Z7582,Z945⟩,⟨(R u4 Z1833 4),(R (R Z5512 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,Z6286,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z263 78),Z3756,Z7164,(R u78 Z263 78)⟩,⟨Z1135,Z4692,Z7720,Z1135⟩,⟨Z2038,(R (R Z5632 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u53 Z2810 53),Z6457,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4130 u86 86),(R Z7291 u64 64),(R u79 Z525 79)⟩,⟨Z1313,(R Z5193 u90 90),(R Z7847 u64 64),Z1313⟩,⟨Z2224,Z5823,Z2224,Z2224⟩,⟨(R u124 Z3087 124),(R (R Z6658 u46 46) u110 110),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4372 u32 32) u96 96),(R Z7452 u64 64),(R u79 Z735 79)⟩,⟨Z1568,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),Z1568,Z1568⟩,⟨(R u79 Z2437 79),Z6081,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3352,Z6833,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3606,Z7068,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),Z4566,(R (R Z7627 u46 46) u110 110),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),(R Z5555 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2706 124),Z6330,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3791,(R Z7201 u64 64),(R u4 Z341 4)⟩,⟨Z1165,(R (R (R (R Z5075 u32 32) u86 86) u90 90) u96 96),(R Z7758 u64 64),Z1165⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5656 u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2883 u64 64),Z6505,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4202 u32 32) u96 96),Z7364,(R u4 Z564 4)⟩,⟨Z1376,(R (R Z5239 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2249,Z5918,Z2249,Z2249⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6694 u46 46) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4428 u32 32) u96 96) u103 103),(R (R Z7479 u46 46) u110 110),(R u79 Z751 79)⟩,⟨(R u1 Z1677 1),(R Z5383 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2485,Z6145,Z2485,Z2485⟩,⟨Z3390,(R (R Z6879 u46 46) u110 110),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3674,Z7093,(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),Z4614,Z7654,(R u68 Z1015 68)⟩,⟨(R Z1945 u46 46),(R (R Z5596 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2739 117),Z6365,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3828,Z7232,(R u68 Z379 68)⟩,⟨Z1195,(R (R (R Z5115 u32 32) u86 86) u96 96),(R (R Z7791 u46 46) u110 110),Z1195⟩,⟨(R u121 Z2128 121),(R Z5723 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),(R (R Z6553 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4284 u90 90),Z7401,(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5275,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u124 Z2287 124),Z5985,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3228,(R Z6747 u64 64),Z3228,Z3228⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z4444 u32 32) u96 96),(R Z7511 u64 64),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1736,(R (R Z5414 u90 90) u120 120),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6185,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3447,Z6936,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z6986,(R u65 Z22 65)⟩,⟨(R Z913 u86 86),(R Z4470 u103 103),Z7555,(R Z913 u86 86)⟩,⟨Z1805,(R Z5477 u120 120),Z1805,Z1805⟩,⟨Z2613,Z6241,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3725,Z7135,(R u65 Z213 65)⟩,⟨Z1082,(R Z4658 u120 120),Z7689,Z1082⟩,⟨Z1986,(R (R Z5618 u32 32) u96 96),Z1986,Z1986⟩,⟨(R u53 Z2760 53),Z6425,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3878,(R (R Z7268 u46 46) u110 110),(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5147 u86 86) u103 103),(R Z7832 u64 64),(R u121 Z1280 121)⟩,⟨Z2196,(R Z5785 u120 120),Z2196,Z2196⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6630,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4340,Z7432,(R u78 Z689 78)⟩,⟨Z1498,(R (R Z5323 u90 90) u120 120),Z1498,Z1498⟩,⟨Z2407,Z6041,Z2407,Z2407⟩,⟨(R u124 Z3296 124),Z6800,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3574,(R (R Z7031 u46 46) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z954,(R Z4530 u103 103),Z7591,Z954⟩,⟨(R u4 Z1838 4),(R (R Z5516 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,Z6297,Z2667,Z2667⟩⟩,⟨⟨(R Z302 u15 15),Z3762,Z7176,(R Z302 u15 15)⟩,⟨Z1146,Z4707,(R (R Z7728 u46 46) u110 110),Z1146⟩,⟨Z2044,(R (R Z5637 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u53 Z2820 53),Z6470,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z535,(R (R (R Z4138 u32 32) u86 86) u96 96),Z7301,Z535⟩,⟨Z1347,(R (R Z5209 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,⟨(R u124 Z3097 124),(R Z6669 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 Z739 79),Z4392,Z7461,(R u79 Z739 79)⟩,⟨(R u79 Z1591 79),(R Z5355 u90 90),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u79 Z2446 79),Z6094,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3359,Z6842,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,Z7072,(R u4 Z152 4)⟩,⟨(R u4 Z986 4),Z4584,Z7635,(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z5570,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z6338,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3797,Z7208,(R u4 Z351 4)⟩,⟨Z1174,(R (R Z5080 u86 86) u90 90),(R (R Z7764 u46 46) u110 110),Z1174⟩,⟨(R u57 Z2089 57),(R Z5662 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),Z6513,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4251,(R (R Z7379 u46 46) u110 110),(R u68 Z581 68)⟩,⟨Z1381,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1381,Z1381⟩,⟨(R Z2265 u60 60),Z5953,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6709 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4432 u32 32) u96 96),(R Z7487 u64 64),(R u79 Z755 79)⟩,⟨(R u65 Z1694 65),(R Z5390 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2497,(R (R Z6154 u46 46) u110 110),Z2497,Z2497⟩,⟨Z3417,(R (R Z6897 u46 46) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3682,Z7108,(R u68 Z170 68)⟩,⟨(R u53 Z1027 53),Z4622,Z7661,(R u53 Z1027 53)⟩,⟨(R Z1949 u46 46),(R (R (R Z5600 u32 32) u96 96) u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2743 117),Z6374,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3832,Z7238,(R u1 Z392 1)⟩,⟨(R Z1208 u32 32),(R (R (R Z5119 u32 32) u86 86) u96 96),Z7801,(R Z1208 u32 32)⟩,⟨Z2151,(R Z5731 u103 103),Z2151,Z2151⟩,⟨(R (R u121 Z2945 121) u122 122),Z6577,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4290 u90 90),Z7409,(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5283,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2318 u46 46),Z6002,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3234 u64 64),Z6758,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z833,(R (R Z4448 u32 32) u96 96),(R (R Z7518 u46 46) u110 110),Z833⟩,⟨Z1746,(R (R Z5431 u32 32) u96 96),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6201,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R Z6945 u64 64),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z6957,(R u1 Z8 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4453 u32 32) u96 96) u120 120),Z7529,(R u65 Z851 65)⟩,⟨Z1761,(R (R Z5436 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2582,Z6214,Z2582,Z2582⟩⟩,⟨⟨Z175,Z3692,Z7116,Z175⟩,⟨(R u53 Z1041 53),Z4632,(R (R Z7669 u46 46) u110 110),(R u53 Z1041 53)⟩,⟨Z1963,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1963,Z1963⟩,⟨(R u117 Z2749 117),(R (R Z6385 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3840,(R Z7247 u64 64),(R u65 Z421 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5125 u32 32) u86 86) u96 96),Z7810,(R (R Z1233 u96 96) u120 120)⟩,⟨Z2166,(R Z5737 u103 103),Z2166,Z2166⟩,⟨(R u57 Z2955 57),Z6594,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4309 u90 90),(R (R Z7419 u46 46) u110 110),(R u79 Z637 79)⟩,⟨Z1471,Z5293,Z1471,Z1471⟩,⟨Z2334,(R (R Z6014 u46 46) u110 110),Z2334,Z2334⟩,⟨Z3244,Z6780,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R (R Z7005 u46 46) u110 110),(R u65 Z27 65)⟩,⟨Z928,Z4486,Z7567,Z928⟩,⟨(R Z1817 u103 103),(R Z5490 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2634,Z6257,Z2634,Z2634⟩⟩,⟨⟨Z228,Z3733,(R (R Z7148 u46 46) u110 110),Z228⟩,⟨Z1098,Z4670,Z7706,Z1098⟩,⟨Z2001,(R (R Z5624 u32 32) u96 96),Z2001,Z2001⟩,⟨(R u117 Z2785 117),(R (R Z6434 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z479 78),Z3883,(R (R Z7279 u46 46) u110 110),(R u78 Z479 78)⟩,⟨Z1299,(R Z5176 u86 86),(R (R Z7837 u46 46) u110 110),Z1299⟩,⟨Z2215,Z5801,Z2215,Z2215⟩,⟨(R u121 Z3039 121),Z6642,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4350,Z7439,(R (R u78 Z701 78) u110 110)⟩,⟨Z1509,(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),Z1509,Z1509⟩,⟨Z2418,Z6050,Z2418,Z2418⟩,⟨Z3321,Z6821,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3586,Z7041,Z88⟩,⟨Z966,(R Z4548 u103 103),(R (R Z7608 u46 46) u110 110),Z966⟩,⟨(R u68 Z1857 68),Z5525,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2679,Z6306,Z2679,Z2679⟩⟩,⟨⟨(R u79 Z315 79),Z3780,Z7191,(R u79 Z315 79)⟩,⟨Z1157,(R Z4720 u120 120),Z7746,Z1157⟩,⟨Z2055,(R (R (R Z5643 u32 32) u96 96) u120 120),Z2055,Z2055⟩,⟨(R u117 Z2847 117),(R (R Z6478 u46 46) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4154 u86 86),Z7334,(R u4 Z551 4)⟩,⟨Z1368,Z5220,Z1368,Z1368⟩,⟨Z2238,(R Z5871 u120 120),Z2238,Z2238⟩,⟨(R u124 (R Z3102 u122 122) 124),Z6681,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4421 u32 32) u96 96),(R (R Z7470 u46 46) u110 110),(R u79 Z744 79)⟩,⟨(R u79 Z1596 79),(R (R (R Z5369 u90 90) u103 103) u120 120),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2463,Z6114,Z2463,Z2463⟩,⟨Z3378,Z6857,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3641,Z7080,(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),Z4596,Z7643,(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),(R (R Z5588 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),(R Z6348 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3805,Z7220,(R u68 Z366 68)⟩,⟨Z1179,(R Z5090 u86 86),(R Z7781 u64 64),Z1179⟩,⟨(R u121 Z2115 121),Z5692,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2926 57),Z6522,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4263 u32 32) u90 90) u96 96),(R (R Z7392 u46 46) u110 110),(R u68 Z590 68)⟩,⟨Z1391,(R Z5259 u103 103),Z1391,Z1391⟩,⟨(R u124 Z2271 124),Z5970,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6733,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4437 u32 32) u96 96),Z7501,(R (R Z780 u14 14) u15 15)⟩,⟨Z1712,(R (R Z5399 u90 90) u120 120),Z1712,Z1712⟩,⟨(R Z2502 u110 110),Z6170,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3425,Z6910,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3495,(R (R Z6967 u46 46) u110 110),(R u1 Z13 1)⟩,⟨Z877,(R (R Z4461 u32 32) u96 96),Z7544,Z877⟩,⟨Z1765,(R (R Z5441 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2602,Z6225,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z182 1),Z3710,Z7122,(R u1 Z182 1)⟩,⟨(R u117 Z1065 117),Z4644,Z7676,(R u117 Z1065 117)⟩,⟨Z1973,(R (R Z5610 u32 32) u96 96),Z1973,Z1973⟩,⟨Z2753,Z6394,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R (R Z7253 u46 46) u110 110),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5134 u86 86) u120 120),(R (R Z7819 u46 46) u110 110),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5746 u103 103),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3011 57),Z6609,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4319 u32 32) u96 96),Z7423,(R u79 Z641 79)⟩,⟨Z1475,(R Z5303 u120 120),Z1475,Z1475⟩,⟨(R Z2346 u110 110),(R Z6025 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3257,Z6786,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,Z7014,(R u65 Z31 65)⟩,⟨Z941,Z4510,Z7576,Z941⟩,⟨(R u4 Z1827 4),(R (R Z5509 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,(R (R Z6277 u46 46) u110 110),Z2649,Z2649⟩⟩,⟨⟨(R Z250 u14 14),Z3739,Z7160,(R Z250 u14 14)⟩,⟨Z1130,(R Z4678 u120 120),(R (R Z7714 u46 46) u110 110),Z1130⟩,⟨Z2033,(R (R (R Z5628 u32 32) u96 96) u120 120),Z2033,Z2033⟩,⟨(R u53 Z2807 53),(R Z6448 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z3922 u32 32) u96 96),(R (R Z7287 u46 46) u110 110),(R Z515 u15 15)⟩,⟨Z1308,(R Z5186 u86 86),(R Z7842 u64 64),Z1308⟩,⟨Z2220,(R Z5813 u120 120),Z2220,Z2220⟩,⟨(R u124 Z3084 124),Z6653,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4369 u32 32) u96 96),Z7447,(R u79 Z732 79)⟩,⟨Z1553,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1553,Z1553⟩,⟨(R u79 Z2431 79),Z6074,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3337,Z6827,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3594,(R Z7052 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,Z4554,Z7621,Z970⟩,⟨(R u68 Z1863 68),(R (R Z5538 u103 103) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2694 124),Z6322,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3786,Z7197,(R u4 Z335 4)⟩,⟨Z1162,(R (R (R Z5060 u32 32) u86 86) u96 96),(R (R Z7755 u46 46) u110 110),Z1162⟩,⟨(R Z2078 u103 103),(R (R (R Z5649 u32 32) u96 96) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2878,(R Z6492 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4175 u86 86) u120 120),Z7341,(R u4 Z560 4)⟩,⟨Z1373,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1373,Z1373⟩,⟨Z2242,Z5898,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6690 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4425 u32 32) u96 96) u103 103),Z7476,(R u79 Z748 79)⟩,⟨(R Z1601 u96 96),(R (R Z5378 u90 90) u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6130,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3385,Z6872,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3649,Z7087,(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),Z4604,Z7649,(R u68 Z1010 68)⟩,⟨Z1924,(R (R Z5592 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z6357,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3823,Z7227,(R u68 Z373 68)⟩,⟨Z1186,(R (R Z5104 u86 86) u103 103),Z7785,Z1186⟩,⟨(R u121 Z2123 121),(R (R Z5713 u103 103) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z6542,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z619,(R Z4274 u90 90),Z7398,Z619⟩,⟨Z1396,(R (R Z5264 u103 103) u120 120),Z1396,Z1396⟩,⟨(R u124 Z2280 124),Z5978,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R Z3207 u110 110) u122 122),Z6742,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4441 u32 32) u96 96),Z7506,(R (R Z784 u14 14) u32 32)⟩,⟨Z1729,(R Z5407 u90 90),Z1729,Z1729⟩,⟨(R Z2506 u110 110),Z6178,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3441,Z6933,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R (R Z6978 u46 46) u110 110),(R u1 Z18 1)⟩,⟨Z888,(R (R Z4466 u32 32) u96 96),(R Z7551 u64 64),Z888⟩,⟨Z1788,Z5449,Z1788,Z1788⟩,⟨Z2609,Z6233,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z207 65),Z3719,Z7128,(R u65 Z207 65)⟩,⟨Z1078,Z4655,(R (R Z7683 u46 46) u110 110),Z1078⟩,⟨Z1982,(R (R Z5615 u32 32) u96 96),Z1982,Z1982⟩,⟨(R u53 Z2757 53),Z6413,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z440,Z3875,(R (R Z7261 u46 46) u110 110),Z440⟩,⟨(R u121 Z1276 121),(R (R Z5142 u86 86) u103 103),(R (R Z7828 u46 46) u110 110),(R u121 Z1276 121)⟩,⟨Z2189,Z5756,Z2189,Z2189⟩,⟨(R u57 Z3015 57),Z6621,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4330,Z7428,(R u78 Z683 78)⟩,⟨Z1495,(R Z5318 u90 90),Z1495,Z1495⟩,⟨Z2403,Z6034,Z2403,Z2403⟩,⟨Z3263,Z6794,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3566,(R (R Z7023 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z948,(R Z4522 u103 103),Z7586,Z948⟩,⟨(R u4 Z1834 4),(R (R Z5513 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,(R Z6289 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z269 78),Z3758,(R (R Z7167 u46 46) u110 110),(R u78 Z269 78)⟩,⟨Z1137,(R Z4696 u120 120),Z7721,Z1137⟩,⟨Z2039,(R (R Z5633 u32 32) u96 96),Z2039,Z2039⟩,⟨(R u53 Z2817 53),Z6465,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4132 u86 86),(R Z7292 u64 64),(R u79 Z526 79)⟩,⟨Z1314,(R (R (R Z5195 u32 32) u90 90) u96 96),(R (R Z7849 u46 46) u110 110),Z1314⟩,⟨Z2225,(R Z5834 u120 120),Z2225,Z2225⟩,⟨(R u124 Z3088 124),Z6661,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 Z736 79),Z4374,Z7455,(R u79 Z736 79)⟩,⟨Z1571,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1571,Z1571⟩,⟨Z2439,Z6082,Z2439,Z2439⟩,⟨Z3353,(R (R Z6835 u46 46) u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3609,Z7069,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),Z4567,(R (R (R Z7629 u46 46) u64 64) u110 110),(R u4 Z980 4)⟩,⟨(R u53 Z1877 53),Z5557,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u124 Z2707 124),(R (R Z6333 u46 46) u110 110),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3793,Z7203,(R u4 Z345 4)⟩,⟨Z1167,(R (R Z5076 u86 86) u90 90),(R (R Z7759 u46 46) u110 110),Z1167⟩,⟨(R Z2082 u120 120),(R Z5657 u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2914 57),Z6506,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4203 u32 32) u96 96),Z7368,(R u4 Z566 4)⟩,⟨Z1377,(R (R Z5240 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2255,Z5934,Z2255,Z2255⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4429 u32 32) u96 96),(R (R Z7483 u46 46) u110 110),(R u79 Z752 79)⟩,⟨Z1680,(R (R Z5386 u90 90) u120 120),Z1680,Z1680⟩,⟨Z2486,Z6146,Z2486,Z2486⟩,⟨Z3412,(R (R (R Z6880 u46 46) u64 64) u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3675,Z7095,(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),Z4616,(R (R Z7656 u46 46) u110 110),(R u68 Z1016 68)⟩,⟨(R Z1946 u46 46),(R (R Z5597 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2740 117),Z6366,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z384,Z3829,(R (R Z7234 u46 46) u110 110),Z384⟩,⟨Z1198,(R (R (R (R Z5116 u32 32) u86 86) u96 96) u103 103),(R (R Z7792 u46 46) u110 110),Z1198⟩,⟨Z2131,(R Z5724 u103 103),Z2131,Z2131⟩,⟨(R u121 Z2942 121),(R (R Z6554 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4286 u90 90),Z7403,(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5277,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2290,Z5993,Z2290,Z2290⟩,⟨Z3229,Z6749,Z3229,Z3229⟩⟩,⟨⟨Z811,(R (R Z4445 u32 32) u96 96),Z7512,Z811⟩,⟨Z1738,(R Z5417 u90 90),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6189,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3469,Z6940,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R (R Z6988 u46 46) u110 110),(R u65 Z23 65)⟩,⟨(R Z914 u90 90),Z4474,(R Z7556 u64 64),(R Z914 u90 90)⟩,⟨(R Z1813 u103 103),Z5481,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2622,Z6242,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z214 65),Z3726,Z7139,(R u65 Z214 65)⟩,⟨Z1087,(R Z4659 u120 120),Z7691,Z1087⟩,⟨Z1990,(R (R Z5619 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z6426,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3879,Z7270,(R Z462 u14 14)⟩,⟨(R Z1282 u90 90),(R (R Z5161 u86 86) u120 120),(R (R Z7833 u46 46) u110 110),(R Z1282 u90 90)⟩,⟨Z2198,(R Z5792 u120 120),Z2198,Z2198⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6633,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4341,(R Z7433 u64 64),(R u78 Z690 78)⟩,⟨Z1499,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1499,Z1499⟩,⟨Z2409,Z6042,Z2409,Z2409⟩,⟨(R u124 Z3302 124),Z6804,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3575,(R (R Z7032 u46 46) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R Z4534 u103 103),Z7599,Z956⟩,⟨(R u68 Z1848 68),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2669,Z6298,Z2669,Z2669⟩⟩,⟨⟨(R Z303 u15 15),Z3763,Z7182,(R Z303 u15 15)⟩,⟨Z1151,(R Z4714 u120 120),(R (R (R Z7729 u46 46) u64 64) u110 110),Z1151⟩,⟨Z2046,(R (R Z5638 u32 32) u96 96),Z2046,Z2046⟩,⟨(R u53 Z2821 53),Z6471,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4139 u32 32) u86 86) u96 96),(R (R Z7303 u46 46) u110 110),(R u79 Z538 79)⟩,⟨Z1348,(R Z5211 u103 103),Z1348,Z1348⟩,⟨Z2233,(R Z5848 u120 120),Z2233,Z2233⟩,⟨(R u124 Z3098 124),(R Z6670 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z740 79),Z4394,Z7462,(R u79 Z740 79)⟩,⟨Z1592,(R (R Z5359 u90 90) u120 120),Z1592,Z1592⟩,⟨(R Z2448 u103 103),(R Z6098 u64 64),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3372,Z6846,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3629,Z7074,(R u4 Z153 4)⟩,⟨(R u4 Z987 4),Z4586,Z7637,(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z5571,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2724 53),Z6341,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3799,Z7209,(R u4 Z352 4)⟩,⟨Z1175,(R (R Z5083 u86 86) u90 90),(R (R (R Z7765 u46 46) u64 64) u110 110),Z1175⟩,⟨(R u57 Z2095 57),Z5666,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2919 57),Z6514,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4254 u90 90),(R (R Z7384 u46 46) u110 110),(R u68 Z583 68)⟩,⟨Z1384,(R (R Z5245 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2266 u60 60),Z5954,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3180 u64 64),(R Z6710 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4433 u32 32) u96 96),(R Z7488 u64 64),(R u79 Z756 79)⟩,⟨(R u65 Z1698 65),(R (R Z5393 u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z6158,Z2498,Z2498⟩,⟨Z3418,Z6899,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3683,Z7109,(R u68 Z171 68)⟩,⟨(R u53 Z1030 53),Z4624,(R (R Z7663 u46 46) u110 110),(R u53 Z1030 53)⟩,⟨(R Z1950 u46 46),(R (R (R Z5601 u32 32) u96 96) u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2744 117),Z6377,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3833,Z7240,(R u1 Z396 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R (R Z5120 u32 32) u86 86) u96 96),(R Z7802 u64 64),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2157 u46 46),(R Z5732 u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2951 57),Z6578,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4291 u90 90),Z7411,(R u79 (R u78 Z629 78) 79)⟩,⟨Z1447,Z5285,Z1447,Z1447⟩,⟨(R Z2319 u46 46),Z6006,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3235 u64 64),(R (R Z6760 u46 46) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4449 u32 32) u96 96),Z7520,(R u65 Z840 65)⟩,⟨Z1749,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1749,Z1749⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6205,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3473,Z6948,Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z6961,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4454 u32 32) u96 96) u120 120),Z7533,(R u65 Z854 65)⟩,⟨Z1762,(R (R Z5437 u32 32) u96 96),Z1762,Z1762⟩,⟨Z2583,(R (R Z6217 u46 46) u110 110),Z2583,Z2583⟩⟩,⟨⟨(R u1 Z176 1),Z3696,(R Z7117 u64 64),(R u1 Z176 1)⟩,⟨(R u53 Z1043 53),(R Z4634 u120 120),Z7671,(R u53 Z1043 53)⟩,⟨Z1969,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1969,Z1969⟩,⟨(R u117 Z2750 117),(R (R Z6386 u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,Z7250,(R u65 Z422 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z5126 u32 32) u86 86) u96 96),(R (R Z7812 u46 46) u110 110),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2171,(R Z5741 u103 103),Z2171,Z2171⟩,⟨(R u57 Z2956 57),Z6601,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4311 u90 90),Z7420,(R u79 Z638 79)⟩,⟨Z1472,(R Z5294 u120 120),Z1472,Z1472⟩,⟨(R Z2342 u110 110),Z6018,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3245,Z6781,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R Z7008 u64 64),(R u65 Z28 65)⟩,⟨Z935,Z4490,Z7568,Z935⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨Z2635,Z6266,Z2635,Z2635⟩⟩,⟨⟨Z238,Z3735,Z7150,Z238⟩,⟨Z1100,Z4671,(R (R Z7708 u46 46) u110 110),Z1100⟩,⟨Z2003,(R (R Z5625 u32 32) u96 96),Z2003,Z2003⟩,⟨(R u117 Z2787 117),Z6441,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z490 u90 90),Z3884,Z7280,(R Z490 u90 90)⟩,⟨Z1300,(R Z5177 u86 86),(R (R Z7838 u46 46) u110 110),Z1300⟩,⟨Z2216,Z5802,Z2216,Z2216⟩,⟨(R u121 Z3040 121),Z6646,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4354 u120 120),(R (R Z7440 u46 46) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1518,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1518,Z1518⟩,⟨(R Z2426 u15 15),Z6054,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3323,Z6822,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3589,Z7042,(R u4 (R u1 Z89 1) 4)⟩,⟨Z967,(R Z4550 u103 103),(R Z7617 u64 64),Z967⟩,⟨(R u68 Z1859 68),(R Z5528 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2690 u60 60),Z6317,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u79 Z321 79),Z3782,Z7192,(R u79 Z321 79)⟩,⟨Z1158,Z4731,Z7748,Z1158⟩,⟨Z2067,(R (R Z5645 u32 32) u96 96),Z2067,Z2067⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6480 u46 46) u110 110),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4156 u86 86),Z7335,(R u4 Z554 4)⟩,⟨Z1369,(R (R Z5222 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2239,Z5874,Z2239,Z2239⟩,⟨(R u124 (R Z3104 u122 122) 124),Z6682,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4422 u32 32) u96 96),Z7472,(R u79 Z745 79)⟩,⟨Z1597,(R (R Z5371 u90 90) u103 103),Z1597,Z1597⟩,⟨Z2472,Z6118,Z2472,Z2472⟩,⟨Z3380,(R (R Z6859 u46 46) u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,(R Z7081 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),Z4598,Z7644,(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),(R (R Z5589 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),Z6349,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3806,Z7221,(R u68 Z367 68)⟩,⟨Z1180,(R Z5095 u86 86),Z7782,Z1180⟩,⟨(R u121 Z2117 121),Z5696,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2927 57),Z6525,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4264 u32 32) u90 90) u96 96),(R (R Z7393 u46 46) u110 110),(R u68 Z592 68)⟩,⟨Z1392,(R Z5260 u103 103),Z1392,Z1392⟩,⟨(R u124 Z2274 124),Z5973,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3199,Z6734,Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4438 u32 32) u96 96),Z7502,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1720,(R Z5401 u90 90),Z1720,Z1720⟩,⟨(R Z2503 u110 110),Z6173,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3427,(R (R Z6913 u46 46) u110 110),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R Z6970 u64 64),(R u1 Z14 1)⟩,⟨Z882,(R (R Z4462 u32 32) u96 96),(R Z7545 u64 64),Z882⟩,⟨Z1770,(R (R Z5442 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2605,Z6226,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z186 1),Z3712,(R (R Z7124 u46 46) u110 110),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),Z4646,(R Z7677 u64 64),(R u117 Z1067 117)⟩,⟨(R Z1974 u110 110),(R (R Z5611 u32 32) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2754 53),Z6402,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3868,Z7254,(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z5136 u86 86),Z7821,(R u57 Z1244 57)⟩,⟨(R Z2186 u122 122),(R (R Z5748 u103 103) u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3012 57),(R (R Z6613 u46 46) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4320 u32 32) u96 96),Z7424,(R u78 Z679 78)⟩,⟨Z1476,Z5305,Z1476,Z1476⟩,⟨Z2347,(R Z6028 u64 64),Z2347,Z2347⟩,⟨Z3258,Z6787,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,Z7016,(R u65 Z32 65)⟩,⟨Z942,(R Z4514 u103 103),(R Z7577 u64 64),Z942⟩,⟨(R u4 Z1828 4),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,(R (R Z6278 u46 46) u110 110),Z2658,Z2658⟩⟩,⟨⟨Z251,Z3741,Z7161,Z251⟩,⟨Z1132,Z4688,Z7718,Z1132⟩,⟨Z2035,(R (R Z5630 u32 32) u96 96),Z2035,Z2035⟩,⟨(R u53 Z2808 53),Z6449,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z517,(R Z3958 u120 120),(R (R Z7288 u46 46) u110 110),Z517⟩,⟨Z1310,(R (R Z5188 u86 86) u120 120),(R (R Z7843 u46 46) u110 110),Z1310⟩,⟨Z2221,(R Z5819 u120 120),Z2221,Z2221⟩,⟨(R u124 Z3085 124),Z6654,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4370 u32 32) u96 96),(R (R Z7449 u46 46) u110 110),(R u79 Z733 79)⟩,⟨Z1564,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1564,Z1564⟩,⟨Z2433,Z6077,Z2433,Z2433⟩,⟨Z3341,(R Z6828 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,Z7056,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),Z4556,(R Z7622 u64 64),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),(R Z5540 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2700 124),Z6326,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3787,(R (R Z7198 u46 46) u110 110),(R u4 Z339 4)⟩,⟨Z1163,(R (R Z5069 u86 86) u120 120),Z7756,Z1163⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5652 u32 32) u96 96),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z2880 u64 64),Z6494,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4182 u86 86),(R Z7342 u64 64),(R u4 Z561 4)⟩,⟨Z1374,(R (R Z5237 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2243,Z5902,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6692 u46 46) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4426 u32 32) u96 96) u103 103),Z7477,(R u79 Z749 79)⟩,⟨Z1659,(R Z5381 u90 90),Z1659,Z1659⟩,⟨(R Z2479 u64 64),Z6138,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3386,(R Z6873 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3651,Z7089,(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R Z4606 u120 120),Z7650,(R u68 Z1012 68)⟩,⟨Z1931,(R (R Z5593 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u117 Z2737 117),Z6358,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3826,Z7228,(R u68 Z377 68)⟩,⟨Z1189,(R (R Z5111 u86 86) u120 120),(R Z7786 u64 64),Z1189⟩,⟨(R u121 Z2125 121),(R Z5717 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z6546,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4278 u90 90),Z7399,(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1415 u32 32),(R Z5266 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u124 Z2282 124),Z5981,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3209 u110 110) u122 122),(R (R Z6744 u46 46) u110 110),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z4442 u32 32) u96 96),(R (R Z7508 u46 46) u110 110),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1734,(R (R Z5408 u90 90) u120 120),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6181,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,Z6934,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z6980,(R u65 Z20 65)⟩,⟨Z894,(R (R Z4467 u32 32) u96 96),(R (R Z7553 u46 46) u110 110),Z894⟩,⟨Z1789,Z5452,Z1789,Z1789⟩,⟨(R Z2610 u122 122),Z6237,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z208 65),Z3721,Z7131,(R u65 Z208 65)⟩,⟨Z1079,Z4656,(R (R (R Z7684 u46 46) u64 64) u110 110),Z1079⟩,⟨Z1984,(R (R Z5616 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u53 Z2758 53),Z6421,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z450,Z3876,(R Z7264 u64 64),Z450⟩,⟨(R u121 Z1277 121),(R (R (R Z5144 u86 86) u103 103) u120 120),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u121 Z1277 121)⟩,⟨Z2194,(R Z5757 u120 120),Z2194,Z2194⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6622,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4334,(R (R Z7430 u46 46) u110 110),(R u78 Z684 78)⟩,⟨Z1496,(R Z5319 u90 90),Z1496,Z1496⟩,⟨Z2404,Z6037,Z2404,Z2404⟩,⟨(R u124 Z3291 124),Z6797,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3568,Z7025,(R u4 (R u1 Z37 1) 4)⟩,⟨Z950,(R Z4524 u103 103),(R Z7587 u64 64),Z950⟩,⟨(R u4 Z1836 4),(R (R Z5514 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z6293,Z2665,Z2665⟩⟩,⟨⟨(R Z277 u86 86),Z3759,(R (R Z7168 u46 46) u110 110),(R Z277 u86 86)⟩,⟨Z1141,Z4704,(R Z7722 u64 64),Z1141⟩,⟨Z2040,(R (R (R Z5634 u32 32) u96 96) u120 120),Z2040,Z2040⟩,⟨(R u53 Z2818 53),Z6466,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4136 u86 86),Z7293,(R u79 Z531 79)⟩,⟨Z1341,(R (R Z5197 u90 90) u103 103),(R (R (R Z7850 u46 46) u64 64) u110 110),Z1341⟩,⟨Z2226,(R Z5839 u120 120),Z2226,Z2226⟩,⟨(R u124 Z3095 124),Z6662,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4380 u103 103),(R (R Z7457 u46 46) u110 110),(R u79 Z737 79)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R Z5351 u32 32) u90 90) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u79 Z2440 79),(R (R Z6085 u46 46) u110 110),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3355,Z6837,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3611,Z7070,(R u4 Z144 4)⟩,⟨(R u4 Z982 4),Z4570,(R Z7631 u64 64),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z5564,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2715 u120 120),(R (R Z6334 u46 46) u110 110),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3794,Z7204,(R u4 Z346 4)⟩,⟨Z1169,(R (R (R Z5077 u86 86) u90 90) u103 103),Z7760,Z1169⟩,⟨Z2083,(R Z5658 u103 103),Z2083,Z2083⟩,⟨(R u57 Z2916 57),Z6509,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4204 u32 32) u96 96),Z7371,(R u68 Z574 68)⟩,⟨Z1378,(R (R Z5241 u32 32) u96 96),Z1378,Z1378⟩,⟨(R Z2263 u60 60),(R (R Z5938 u46 46) u110 110),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4430 u32 32) u96 96),(R (R Z7484 u46 46) u110 110),(R u79 Z753 79)⟩,⟨(R u65 Z1689 65),(R Z5388 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6150,Z2489,Z2489⟩,⟨Z3413,Z6886,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3677,Z7097,(R u68 Z168 68)⟩,⟨Z1018,Z4618,(R Z7659 u64 64),Z1018⟩,⟨Z1947,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1947,Z1947⟩,⟨(R u117 Z2741 117),Z6370,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3830,Z7236,Z387⟩,⟨(R Z1203 u32 32),(R (R (R Z5117 u32 32) u86 86) u96 96),(R (R (R Z7793 u46 46) u64 64) u110 110),(R Z1203 u32 32)⟩,⟨Z2136,(R (R Z5728 u103 103) u120 120),Z2136,Z2136⟩,⟨(R u121 Z2943 121),Z6562,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4287 u90 90),Z7405,(R u79 (R u78 Z626 78) 79)⟩,⟨(R u124 Z1429 124),Z5278,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2295,Z5997,Z2295,Z2295⟩,⟨(R Z3232 u64 64),Z6752,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4446 u32 32) u96 96),Z7514,(R u1 Z814 1)⟩,⟨Z1743,(R (R Z5418 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6190,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,(R (R Z6942 u46 46) u110 110),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,Z6990,(R u65 Z24 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4478,(R (R Z7561 u46 46) u110 110),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1814 u103 103),Z5483,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2623,Z6245,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3727,(R (R Z7141 u46 46) u110 110),(R u65 Z218 65)⟩,⟨Z1088,(R Z4660 u120 120),Z7695,Z1088⟩,⟨Z1995,(R (R Z5620 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u53 Z2762 53),Z6429,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3880,Z7272,(R Z465 u14 14)⟩,⟨Z1291,(R Z5164 u86 86),Z7834,Z1291⟩,⟨Z2207,Z5795,Z2207,Z2207⟩,⟨(R u121 Z3036 121),Z6634,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4342,Z7434,(R u78 Z692 78)⟩,⟨Z1500,(R (R Z5329 u90 90) u103 103),Z1500,Z1500⟩,⟨Z2412,Z6045,Z2412,Z2412⟩,⟨(R (R Z3314 u96 96) u120 120),Z6812,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3581,(R (R (R Z7033 u46 46) u64 64) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨Z958,(R Z4536 u103 103),(R (R Z7601 u46 46) u110 110),Z958⟩,⟨(R u68 Z1851 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,Z6301,Z2670,Z2670⟩⟩,⟨⟨Z304,Z3775,Z7188,Z304⟩,⟨Z1152,(R Z4716 u120 120),Z7735,Z1152⟩,⟨Z2047,(R (R (R Z5639 u32 32) u96 96) u120 120),Z2047,Z2047⟩,⟨(R u53 Z2822 53),Z6473,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z543,(R (R (R Z4140 u32 32) u86 86) u96 96),Z7305,Z543⟩,⟨Z1349,Z5213,Z1349,Z1349⟩,⟨Z2235,(R Z5849 u120 120),Z2235,Z2235⟩,⟨(R u124 (R Z3099 u122 122) 124),(R (R Z6673 u46 46) u110 110),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u79 Z741 79),Z4396,(R (R Z7464 u46 46) u110 110),(R u79 Z741 79)⟩,⟨(R u79 Z1593 79),(R Z5362 u90 90),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2454,(R Z6100 u64 64),Z2454,Z2454⟩,⟨Z3373,Z6850,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3632,Z7075,(R u4 Z154 4)⟩,⟨(R u4 Z989 4),Z4590,(R (R Z7639 u46 46) u110 110),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),(R Z5583 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2725 53),Z6342,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3800,(R (R Z7211 u46 46) u110 110),(R u4 Z353 4)⟩,⟨Z1176,(R (R (R Z5084 u86 86) u90 90) u120 120),Z7770,Z1176⟩,⟨(R u57 Z2100 57),Z5675,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),(R (R Z6517 u46 46) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4256 u90 90),Z7385,(R u68 Z586 68)⟩,⟨Z1388,(R (R Z5246 u32 32) u96 96),Z1388,Z1388⟩,⟨(R Z2267 u60 60),Z5961,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6716,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4434 u32 32) u96 96),Z7491,(R u79 Z757 79)⟩,⟨(R u65 Z1700 65),(R Z5395 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2499,Z6162,Z2499,Z2499⟩,⟨Z3420,Z6902,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3684,Z7110,(R u68 Z172 68)⟩,⟨(R u53 Z1032 53),Z4626,Z7665,(R u53 Z1032 53)⟩,⟨Z1951,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1951,Z1951⟩,⟨(R u117 Z2745 117),Z6378,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3835,Z7242,(R u1 Z398 1)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z5121 u32 32) u86 86) u96 96),Z7803,(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R Z2159 u46 46),(R Z5733 u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2952 57),Z6581,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4296 u90 90),Z7412,(R u78 Z631 78)⟩,⟨Z1450,Z5287,Z1450,Z1450⟩,⟨(R Z2320 u46 46),Z6009,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3237,Z6762,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4450 u32 32) u96 96),Z7522,(R u65 Z843 65)⟩,⟨Z1750,(R (R Z5433 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2560,Z6206,Z2560,Z2560⟩,⟨Z3475,Z6951,Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37800 ok37800)
